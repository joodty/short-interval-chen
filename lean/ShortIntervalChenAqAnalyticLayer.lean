/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Unweight first the rows and then the columns by retaining the
nonnegative contributions after the respective inner sums. -/
namespace ChenAqUnit
open Finset
open scoped Classical
set_option maxHeartbeats 530000

lemma positive_part {X : Finset ℕ} {K : ℕ} (w : ℕ→ℕ) (g : ℕ→ℝ)
    (hx : ∀ r∈X, w r ≤ K) :
    ∃ U⊆X, (∑ r∈X, (w r:ℝ)*g r) ≤ (K:ℝ)*(∑ r∈U,g r) := by
  refine ⟨X.filter (fun r => 0 ≤ g r),filter_subset _ _,?_⟩
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro r hr
  split
  · rename_i hg
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hx r hr)) hg
  · rename_i hg
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.mp hg).le

theorem unweight {X Y : Finset ℕ} {K : ℕ} (w : ℕ→ℕ) (f : ℕ→ℕ→ℝ)
    (hk : 0<K) (hx : ∀ r∈X, w r ≤ K) (hy : ∀ s∈Y,w s ≤ K) :
    ∃ U⊆X, ∃ V⊆Y, (∑ r∈X,∑ s∈Y,(w r:ℝ)*(w s:ℝ)*f r s) ≤
      (K:ℝ)^2*(∑ r∈U,∑ s∈V,f r s) := by
  obtain ⟨U,hU,hu⟩ := positive_part w (fun r => ∑ s∈Y,(w s:ℝ)*f r s) hx
  obtain ⟨V,hV,hv⟩ := positive_part w (fun s => ∑ r∈U,f r s) hy
  refine ⟨U,hU,V,hV,?_⟩
  have he (r : ℕ) : (∑ s∈Y, (w r:ℝ)*(w s:ℝ)*f r s) =
      (w r:ℝ)*(∑ s∈Y,(w s:ℝ)*f r s) := by rw [mul_sum];simp only [mul_assoc]
  simp_rw [he]
  apply hu.trans
  rw [sum_comm (s:=U),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_pos.mpr hk).le
  simp_rw [←mul_sum]
  rw [sum_comm (s:=U)]
  exact hv

#print axioms unweight
end ChenAqUnit
