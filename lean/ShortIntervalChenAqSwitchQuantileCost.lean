/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchBoxes

/-! The price is proportional to the product of the two masses.
Rectangles with either coordinate too light are absorbed separately. -/
namespace ChenAqQuantile
open Finset ChenTensor
open scoped Classical
set_option maxHeartbeats 1300000
noncomputable section

variable {w : ℕ → ℝ} {R S : Finset ℕ} {M B C : ℝ} {l t : ℕ → Label}
variable {P : ℕ → ℕ → Prop} {F : MatrixR}

def required (w : ℕ → ℝ) (R S : Finset ℕ) (M : ℝ) (l t : ℕ → Label)
    (F : MatrixR) (B : ℝ) :=
  ∀ i∈keys w S M,
    1/M ≤ mass w (lines w R S M l t i) →
    1/(M*(keys w S M).card) ≤ mass w (cols w S M l i) →
    total (lines w R S M l t i) (cols w S M l i) F ≤
      B*(mass w (lines w R S M l t i)*mass w (cols w S M l i))

lemma boundary_price (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (hc : 0 ≤ C)
    (hp : ∀ r∈R, ∀ m∈S, P r m ↔ below3 (l m) (t r))
    (hF : ∀ r∈R, ∀ m∈S, P r m → F r m ≤ C*w r*w m) :
    total R S (mask F P) ≤ total R S (mask F (keep w S M l t)) + 3*C/M * mass w R := by
  unfold total mass
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have ha := mul_nonneg hc (hw r)
  have hb := mul_le_mul_of_nonneg_left (boundary (S:=S) hw hM l (t r)) ha
  rw [show 3*C/M*w r=C*w r*(3/M) by ring]
  apply le_trans _ (add_le_add le_rfl hb)
  rw [mass,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have hs : keep w S M l t r m → P r m :=
    fun h => (hp r hr m hm).mpr (recover3 hw hM h)
  have hf := hF r hr m hm
  unfold mask
  change (if P r m then F r m else 0) ≤
    (if keep w S M l t r m then F r m else 0) +
      C*w r*(if below3 (l m) (t r) ∧ ¬keep w S M l t r m then w m else 0)
  rw [←hp r hr m hm]
  by_cases hi : P r m
  · by_cases hj : keep w S M l t r m
    · simp [hi,hj]
    · simpa [hi,hj] using hf hi
  · simp [hi,mt hs hi]

lemma total_trivial (w : ℕ → ℝ) (C : ℝ) (hF : ∀ r∈R, ∀ m∈S, F r m ≤ C*w r*w m) :
    total R S F ≤ C*(mass w R*mass w S) := by
  rw [←product_mass,total,total,mul_sum]
  apply sum_le_sum
  intro r hr
  rw [mul_sum]
  exact sum_le_sum fun m hm => (hF r hr m hm).trans_eq (mul_assoc ..)

lemma single_price (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hp : ∀ r∈R, ∀ m∈S, P r m ↔ below3 (l m) (t r))
    (hF : ∀ r∈R, ∀ m∈S, P r m → F r m ≤ C*w r*w m)
    (test : required w R S M l t F B) (i : Label) (hi : i∈keys w S M) :
    let X := lines w R S M l t i
    let Y := cols w S M l i
    total X Y F ≤ B*(mass w X*mass w Y) + C/M*mass w Y +
      C/(M*(keys w S M).card)*mass w R := by
  intro X Y
  have hX : X ⊆ R := filter_subset _ _
  have hY : Y ⊆ S := filter_subset _ _
  have hs : within X Y P := complete hw hM hp
  have ht : total X Y F ≤ C*(mass w X*mass w Y) :=
    total_trivial w C (fun r hr m hm => hF r (hX hr) m (hY hm) (hs r hr m hm))
  have hx := mass_nonneg hw X
  have hy := mass_nonneg hw Y
  have hr := mass_nonneg hw R
  have h₁ : 0 ≤ B*(mass w X*mass w Y) := by positivity
  have h₂ : 0 ≤ C/M*mass w Y := by positivity
  have h₃ : 0 ≤ C/(M*(keys w S M).card)*mass w R := by positivity
  by_cases ha : 1/M ≤ mass w X
  · by_cases hd : 1/(M*(keys w S M).card) ≤ mass w Y
    · exact (test i hi ha hd).trans ((le_add_of_nonneg_right h₂).trans
        (le_add_of_nonneg_right h₃))
    · apply le_trans _ (le_add_of_nonneg_left (add_nonneg h₁ h₂))
      exact ht.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul (mass_mono hw hX) (le_of_not_ge hd) hy hr) hc).trans_eq (by ring))
  · apply le_trans _ ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃))
    exact ht.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_of_not_ge ha) hy) hc).trans_eq (by ring))

theorem estimate (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hp : ∀ r∈R, ∀ m∈S, P r m ↔ below3 (l m) (t r))
    (hF : ∀ r∈R, ∀ m∈S, P r m → F r m ≤ C*w r*w m)
    (test : required w R S M l t F B) :
    total R S (mask F P) ≤ B * total R S (mask (paired w) P) +
      C/M * (4*mass w R + mass w S) := by
  have ht := sum_le_sum (single_price hw hM hc hb hp hF test)
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,regroup hw hM] at ht
  have he : ∑ i∈keys w S M, mass w (cols w S M l i) = mass w S := col_sum hw hM l w
  rw [he] at ht
  apply (boundary_price hw hM hc hp hF).trans
  apply le_trans (add_le_add ht le_rfl)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (product_le hw hM hp) hb) le_rfl)
  have hpos : 0 < ((keys w S M).card:ℝ) := Nat.cast_pos.mpr (number_pos ..)
  apply le_of_eq
  field_simp
  ring

#print axioms boundary_price
#print axioms single_price
#print axioms estimate
end
end ChenAqQuantile
