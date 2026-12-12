/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasBits

/-! Three exact order restrictions, with repeated labels and signed entries. -/
namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 1000000


def frame (R S : Finset ℕ) (P : ℕ→ℕ→Prop) : Prop :=
  ∃ a b c d e : ℕ → ℕ, ∀ r∈R, ∀ m∈S,
    P r m ↔ a r < m ∧ d m ≤ b r ∧ e m ≤ c r

theorem bounded.frame {R S : Finset ℕ} {F : MatrixR} {B : ℝ}
    (h : bounded R S F B) {k : ℕ} (hr : R.card < 2^k) (hs : S.card < 2^k)
    {P : ℕ→ℕ→Prop} (hp : frame R S P) :
    bounded R S (mask F P) ((k:ℝ)^3*B) := by
  obtain ⟨a,b,c,d,e,he⟩ := hp
  have h₁ := h.lt hs a id
  have h₂ := h₁.gt hr (fun r => b r+1) d
  have h₃ := h₂.gt hr (fun r => c r+1) e
  rw [show (k:ℝ)^3*B=(k:ℝ)*(k*(k*B)) by ring]
  apply h₃.congr
  intro r hrr m hmm
  have ht := he r hrr m hmm
  unfold mask
  simp only [id_eq,Nat.lt_succ_iff]
  split_ifs <;> tauto

theorem bounded.restrict {R S X Y : Finset ℕ} {F : MatrixR} {B : ℝ}
    (h : bounded R S F B) (hx : X ⊆ R) (hy : Y ⊆ S) : bounded X Y F B := by
  intro a b ha hb
  let u (r : ℕ) := if r∈X then a r else 0
  let v (s : ℕ) := if s∈Y then b s else 0
  have hu (r : ℕ) (_ : r∈R) : |u r|≤1 := by
    unfold u; split
    · exact ha r ‹_›
    · norm_num
  have hv (s : ℕ) (_ : s∈S) : |v s|≤1 := by
    unfold v; split
    · exact hb s ‹_›
    · norm_num
  have heq : test X Y F a b = test R S F u v := by
    apply Eq.trans _ (sum_subset hx (f:=fun r => ∑ s∈S,u r*v s*F r s)
      (fun r _ hr => by simp [u,hr]))
    apply sum_congr rfl
    intro r hr
    apply Eq.trans _ (sum_subset hy (f:=fun s => u r*v s*F r s)
      (fun s _ hs => by simp [v,hs]))
    apply sum_congr rfl
    intro s hs
    simp [u,v,hr,hs]
  rw [heq]
  exact h u v hu hv

lemma zero {R S : Finset ℕ} {F : MatrixR} {B : ℝ} (hb : 0≤B)
    (hz : ∀ r∈R,∀ m∈S,F r m = 0) : bounded R S F B := by
  intro a b ha hc
  have he : test R S F a b = 0 :=
    sum_eq_zero fun r hr => sum_eq_zero fun m hm => by rw [hz r hr m hm,mul_zero]
  rwa [he,abs_zero]

#print axioms bounded.frame
#print axioms bounded.restrict
end ChenTensor
