/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenAster.Ratio

open Finset
open scoped ComplexConjugate
variable {ι α : Type*}

/-- Expanding after grouping by the label keeps the full sum over i
inside each correlation. -/
theorem expansion (I : Finset ι) (X : Finset α) (S : ℕ) (θ : α → ℕ)
    (F : ι → α → ℂ) (hθ : ∀ x ∈ X, θ x < S) :
    ((∑ t ∈ I ×ˢ range S, ‖∑ x ∈ X with θ x = t.2, F t.1 x‖^2 : ℝ) : ℂ) =
      ∑ z ∈ (X ×ˢ X).filter (fun z => θ z.1 = θ z.2),
        ∑ i ∈ I, F i z.1 * conj (F i z.2) := by
  let W := (X ×ˢ X).filter (fun z => θ z.1 = θ z.2)
  have hm : ∀ z ∈ W, θ z.1 ∈ range S := by
    intro z hz
    exact mem_range.mpr (hθ _ (mem_product.mp (mem_filter.mp hz).1).1)
  rw [sum_product]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    sum_mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro s _
  have he : (X.filter (fun x => θ x = s)) ×ˢ (X.filter (fun x => θ x = s)) =
      W.filter (fun z => θ z.1 = s) := by
    ext ⟨x,y⟩
    simp only [W, mem_product, mem_filter]
    exact ⟨fun ⟨⟨hx,hxs⟩,⟨hy,hys⟩⟩ => ⟨⟨⟨hx,hy⟩,hxs.trans hys.symm⟩,hxs⟩,
      fun ⟨⟨⟨hx,hy⟩,hxy⟩,hxs⟩ => ⟨⟨hx,hxs⟩,⟨hy,hxy.symm.trans hxs⟩⟩⟩
  rw [← sum_product', he]

/-- Cauchy on the index-label pairs, followed by the triangle inequality
only after summing every equal-label correlation over the index. -/
theorem square (I : Finset ι) (X : Finset α) (S : ℕ) (θ : α → ℕ)
    (a : ι → ℕ → ℂ) (F : ι → α → ℂ) (hθ : ∀ x ∈ X, θ x < S)
    (A : ℝ) (ha : ∀ i ∈ I, ∀ s ∈ range S, ‖a i s‖ ≤ A) :
    ‖∑ i ∈ I, ∑ x ∈ X, a i (θ x) * F i x‖^2 ≤
      ((I.card:ℝ)*S*A^2) * ∑ z ∈ (X ×ˢ X).filter (fun z => θ z.1 = θ z.2),
        ‖∑ i ∈ I, F i z.1 * conj (F i z.2)‖ := by
  let T := I ×ˢ range S
  let b (t : ι × ℕ) := a t.1 t.2
  let G (t : ι × ℕ) := ∑ x ∈ X with θ x = t.2, F t.1 x
  have hm : ∀ x ∈ X, θ x ∈ range S := fun x hx => mem_range.mpr (hθ x hx)
  have hsum : (∑ i ∈ I, ∑ x ∈ X, a i (θ x) * F i x) = ∑ t ∈ T, b t * G t := by
    unfold T
    rw [sum_product]
    apply sum_congr rfl
    intro i _
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_congr rfl
    intro s _
    dsimp only [b,G]
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have hb : (∑ t ∈ T, ‖b t‖^2) ≤ (I.card:ℝ)*S*A^2 := by
    calc
      _ ≤ ∑ _t ∈ T, A^2 := by
        apply sum_le_sum
        intro t ht
        obtain ⟨hi,hs⟩ := mem_product.mp ht
        exact pow_le_pow_left₀ (norm_nonneg _) (ha _ hi _ hs) 2
      _ = _ := by simp only [T, sum_const, nsmul_eq_mul, card_product, card_range, Nat.cast_mul]
  have hg := congrArg (fun z : ℂ => ‖z‖) (expansion I X S θ F hθ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _)] at hg
  rw [hsum]
  calc
    _ ≤ (∑ t ∈ T, ‖b t * G t‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ t ∈ T, ‖b t‖^2) * (∑ t ∈ T, ‖G t‖^2) := by
      simp only [norm_mul]
      exact sum_mul_sq_le_sq_mul_sq T (fun t => ‖b t‖) (fun t => ‖G t‖)
    _ ≤ _ := mul_le_mul hb (hg.le.trans (norm_sum_le _ _))
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

#print axioms expansion
#print axioms square
end ChenAster.Ratio
