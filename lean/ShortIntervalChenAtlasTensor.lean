/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Bounds for a matrix tested against two independently chosen vectors.
Keeping just entries with equal labels costs nothing: insert one sign
flip at a time and average the two bilinear forms. -/
namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 900000

abbrev MatrixR := ℕ → ℕ → ℝ

noncomputable def test (R S : Finset ℕ) (F : MatrixR) (a b : ℕ→ℝ) : ℝ :=
  ∑ r∈R,∑ s∈S, a r * b s * F r s

def bounded (R S : Finset ℕ) (F : MatrixR) (B : ℝ) : Prop :=
  ∀ a b : ℕ→ℝ, (∀ r∈R, |a r| ≤ 1) → (∀ s∈S, |b s| ≤ 1) →
    |test R S F a b| ≤ B

noncomputable def mask (F : MatrixR) (P : ℕ→ℕ→Prop) : MatrixR :=
  fun r s => if P r s then F r s else 0

variable {R S : Finset ℕ} {F G : MatrixR} {B C : ℝ}

lemma bounded.congr (h : bounded R S F B) (he : ∀ r∈R, ∀ s∈S, G r s=F r s) :
    bounded R S G B := by
  intro a b ha hb
  have ht : test R S G a b = test R S F a b := by
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro s hs
    rw [he r hr s hs]
  rw [ht]
  exact h a b ha hb

lemma bounded.add (h : bounded R S F B) (g : bounded R S G C) :
    bounded R S (fun r s => F r s + G r s) (B+C) := by
  intro a b ha hb
  have ht : test R S (fun r s => F r s + G r s) a b = test R S F a b + test R S G a b := by
    simp only [test,mul_add,sum_add_distrib]
  rw [ht]
  exact (abs_add_le _ _).trans (add_le_add (h a b ha hb) (g a b ha hb))

lemma bounded.mult (h : bounded R S F B) (u v : ℕ→ℝ)
    (hu : ∀ r∈R, |u r|≤1) (hv : ∀ s∈S, |v s|≤1) :
    bounded R S (fun r s => u r * v s * F r s) B := by
  intro a b ha hb
  let A (r : ℕ) := a r * u r
  let D (s : ℕ) := b s * v s
  have ht : test R S (fun r s => u r * v s * F r s) a b = test R S F A D := by
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    dsimp [A,D]
    ring
  rw [ht]
  apply h
  · intro r hr
    dsimp [A]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu r hr)).trans (ha r hr)
  · intro s hs
    dsimp [D]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv s hs)).trans (hb s hs)

lemma bounded.rect (h : bounded R S F B) (P Q : ℕ→Prop) :
    bounded R S (mask F (fun r s => P r ∧ Q s)) B := by
  let u (r : ℕ) : ℝ := if P r then 1 else 0
  let v (s : ℕ) : ℝ := if Q s then 1 else 0
  have hu (r : ℕ) (_ : r∈R) : |u r|≤1 := by unfold u; split <;> norm_num
  have hv (s : ℕ) (_ : s∈S) : |v s|≤1 := by unfold v; split <;> norm_num
  apply (h.mult u v hu hv).congr
  intro r _ s _
  unfold mask u v
  by_cases hp : P r <;> by_cases hq : Q s <;> simp [hp,hq]

lemma bounded.match_one (h : bounded R S F B) (P Q : ℕ→Prop) :
    bounded R S (mask F (fun r s => P r ↔ Q s)) B := by
  let u (r : ℕ) : ℝ := if P r then 1 else -1
  let v (s : ℕ) : ℝ := if Q s then 1 else -1
  have hu (r : ℕ) (_ : r∈R) : |u r|≤1 := by unfold u; split <;> norm_num
  have hv (s : ℕ) (_ : s∈S) : |v s|≤1 := by unfold v; split <;> norm_num
  have hg := h.add (h.mult u v hu hv)
  intro a b ha hb
  let G := mask F (fun r s => P r ↔ Q s)
  have he : test R S (fun r s => F r s + u r * v s * F r s) a b =
      2*test R S G a b := by
    unfold test
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    unfold G mask u v
    by_cases hp : P r <;> by_cases hq : Q s <;> simp [hp,hq] <;> ring
  have ht := hg a b ha hb
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  change |test R S G a b|≤B
  linarith only [ht]

lemma bounded.equal (h : bounded R S F B) (x y : ℕ→ℕ) :
    bounded R S (mask F (fun r s => x r=y s)) B := by
  have step (T : Finset ℕ) :
      bounded R S (mask F (fun r s => ∀ t∈T, x r=t ↔ y s=t)) B := by
    induction T using Finset.induction_on with
    | empty => exact h.congr (by intros; simp [mask])
    | @insert t T _ ih =>
      apply (ih.match_one (fun r => x r=t) (fun s => y s=t)).congr
      intro r _ s _
      simp only [mask,forall_mem_insert]
      split_ifs <;> tauto
  apply (step (R.image x)).congr
  intro r hr s _
  have he : (∀ t∈R.image x, x r=t ↔ y s=t) ↔ x r=y s :=
    ⟨fun ht => ((ht _ (mem_image_of_mem x hr)).mp rfl).symm,fun ht t _ => by rw [ht]⟩
  unfold mask
  split_ifs <;> tauto

#print axioms bounded.equal
end ChenTensor
