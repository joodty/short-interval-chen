/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Weighted rectangle estimate. The second Cauchy inequality is only
applied to column pairs whose supports have a common row. -/
namespace ChenNovaRect
open Finset
open scoped Classical
set_option maxHeartbeats 600000

noncomputable def matSum (I J : Finset ℕ) (a b : ℕ→ℝ) (M : ℕ→ℕ→ℝ) :=
  ∑ i∈I, a i*(∑ j∈J,M i j*b j)

noncomputable def gram (I : Finset ℕ) (M : ℕ→ℕ→ℝ) (j k : ℕ) :=
  ∑ i∈I,(i:ℝ)*M i j*M i k

noncomputable def trace4 (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) :=
  ∑ p∈J ×ˢ J,(p.1:ℝ)*p.2*(gram I M p.1 p.2)^2

lemma first (I J : Finset ℕ) (a b : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (hi : ∀ i∈I,0 < i) :
    (matSum I J a b M)^2 ≤ (∑ i∈I,(a i)^2/i)*
      (∑ p∈J ×ˢ J,b p.1*b p.2*gram I M p.1 p.2) := by
  have he : (∑ p∈J ×ˢ J,b p.1*b p.2*gram I M p.1 p.2) =
      ∑ i∈I,(i:ℝ)*(∑ j∈J,M i j*b j)^2 := by
    simp only [gram,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_product,sq,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [he]
  unfold matSum
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; positivity
  · intro i _; positivity
  intro i h
  have hp : 0<(i:ℝ) := by exact_mod_cast hi i h
  rw [mul_pow]
  exact le_of_eq (by field_simp)

theorem fourth (I J : Finset ℕ) (a b : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (S : Finset (ℕ×ℕ))
    (hi : ∀ i∈I,0 < i) (hj : ∀ j∈J,0 < j) (hs : S⊆J ×ˢ J)
    (hm : ∀ i∈I,∀ j∈J,∀ k∈J,M i j≠0 → M i k≠0 → (j,k)∈S) :
    (matSum I J a b M)^4 ≤
    (∑ i∈I,(a i)^2/i)^2*(∑ p∈S,(b p.1*b p.2)^2/((p.1:ℝ)*p.2))*trace4 I J M := by
  have hz : (∑ p∈J ×ˢ J,b p.1*b p.2*gram I M p.1 p.2) =
      ∑ p∈S,b p.1*b p.2*gram I M p.1 p.2 := by
    symm
    apply sum_subset hs
    rintro ⟨j,k⟩ hp hnot
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i h
    obtain ⟨hj,hk⟩ := mem_product.mp hp
    by_cases hij : M i j=0
    · simp [hij]
    have hik : M i k=0 := Classical.byContradiction (fun hk' => hnot (hm i h j hj k hk hij hk'))
    simp [hik]
  have hh := first I J a b M hi
  rw [hz] at hh
  let F := fun p : ℕ×ℕ => (b p.1*b p.2)^2/((p.1:ℝ)*p.2)
  let G := fun p : ℕ×ℕ => (p.1:ℝ)*p.2*(gram I M p.1 p.2)^2
  have hc : (∑ p∈S,b p.1*b p.2*gram I M p.1 p.2)^2 ≤ (∑ p∈S,F p)*(∑ p∈S,G p) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro p _;unfold F;positivity
    · intro p _;unfold G;positivity
    intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp (hs hp)
    have hw : 0<(p.1:ℝ)*p.2 := mul_pos (by exact_mod_cast hj _ h1) (by exact_mod_cast hj _ h2)
    dsimp only [F,G]
    rw [mul_pow,←mul_assoc _ ((p.1:ℝ)*p.2) _,div_mul_cancel₀ _ hw.ne']
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,mul_assoc]
  apply (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply hc.trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by unfold G;positivity)) (sum_nonneg fun _ _ => by unfold F;positivity)

#print axioms fourth
end ChenNovaRect
