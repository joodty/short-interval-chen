/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasPeel

namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 1000000


variable {R S : Finset ℕ} {F : MatrixR} {w : ℕ→ℝ} {B : ℝ} {k : ℕ}

theorem rectCost.frame {P : ℕ→ℕ→Prop} (h : rectCost R S P F w B)
    (hw : ∀ i, 0≤w i) (hb : 0≤B) (hk : R.card < 2^k) (hl : S.card < 2^k)
    (hf : ChenTensor.frame R S P) :
    total R S (mask F P) ≤ (k:ℝ)^3*B*fee w R S := by
  obtain ⟨a,b,c,d,e,he⟩ := hf
  have hs : rectCost R S (fun r m => e m<c r+1 ∧ d m<b r+1 ∧ a r< m) F w B := by
    intro X hx Y hy ht
    apply h _ hx _ hy
    intro r hr m hm
    obtain ⟨he',hd',ha⟩ := ht r hr m hm
    exact (he r (hx hr) m (hy hm)).mpr ⟨ha,Nat.le_of_lt_succ hd',Nat.le_of_lt_succ he'⟩
  have h₁ := peel_gt (fun r => c r+1) e hs hw hb hk
  have h₂ := peel_gt (fun r => b r+1) d h₁ hw (by positivity) hk
  have h₃ := staircase_lt a id h₂ hw (by positivity) hl
  rw [show (k:ℝ)^3*B=(k:ℝ)*(k*(k*B)) by ring]
  apply le_trans _ h₃
  apply le_of_eq
  apply total_congr
  intro r hr m hm
  have hh := he r hr m hm
  simp only [mask,id_eq,Nat.lt_succ_iff]
  split_ifs <;> tauto

theorem rectCost.two {P : ℕ→ℕ→Prop} (h : rectCost R S P F w B)
    (hw : ∀ i, 0≤w i) (hb : 0≤B) (hk : R.card < 2^k) (hl : S.card < 2^k)
    (p : ℕ→Prop) [DecidablePred p]
    (hf : ChenTensor.frame (R.filter p) S P) (hg : ChenTensor.frame (R.filter (fun r => ¬p r)) S P) :
    total R S (mask F P) ≤ 2*(k:ℝ)^3*B*fee w R S := by
  have go {X : Finset ℕ} (hx : X⊆R) (ht : ChenTensor.frame X S P) :
      total X S (mask F P) ≤ (k:ℝ)^3*B*fee w R S := by
    apply ((h.sub hx (Subset.refl S)).frame hw hb ((card_le_card hx).trans_lt hk) hl ht).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (mass_mono hw hx) le_rfl) (by positivity)
  rw [←splitRow R S p]
  exact (add_le_add (go (filter_subset _ _) hf) (go (filter_subset _ _) hg)).trans_eq (by ring)

#print axioms rectCost.frame
#print axioms rectCost.two
end ChenTensor
