/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Partial fractions and two opposite logarithmic increments bound a whole
row in the switching integral. Only the first index needs quadrature. -/
namespace ChenNovaWideGrid
open Finset Real
set_option maxHeartbeats 900000

noncomputable def ticket (i j : ℕ) : ℝ :=
  if 41520≤ j then 120000/(2*(i:ℝ)*j*((120000-i-j-2:ℕ):ℝ)) else 0

lemma ticket_nonneg (i j : ℕ) : 0≤ticket i j := by
  unfold ticket
  split <;> positivity

noncomputable def scale (i : ℕ) : ℝ :=
  120000*40000/(2*(i:ℝ)*((120000-i:ℕ)+1)*(40000-3))

noncomputable def F (i j : ℕ) : ℝ :=
  Real.log (max 41519 j:ℕ) - Real.log (((120000-i:ℕ):ℝ)-(max 41519 j:ℕ))

lemma log_step {t : ℝ} (h : 1<t) :
    1/t ≤ Real.log t-Real.log (t-1) := by
  have ht : 0<t := by linarith
  have h1 : 0<t-1 := by linarith
  have hq := Real.log_le_sub_one_of_pos (div_pos h1 ht)
  rw [Real.log_div h1.ne' ht.ne',sub_div,div_self ht.ne'] at hq
  linarith

lemma kernel_step (i j : ℕ) (hi : 12000≤ i) (hi' : i≤40000) (hj : 41520≤ j)
    (hij : j≤(120000-i)/2) :
    ticket i j ≤ scale i * (1/(j:ℝ)+1/(((120000-i:ℕ):ℝ)+1-j)) := by
  let s : ℝ := (120000-i:ℕ)
  let a : ℝ := (120000-i-j-2:ℕ)
  have hi0 : (0:ℝ)< i := by exact_mod_cast (show 0< i by omega)
  have hj0 : (0:ℝ)< j := by exact_mod_cast (show 0< j by omega)
  have he : s+1-j=a+3 := by
    have h : (120000-i:ℕ)=(120000-i-j-2:ℕ)+2+j := by omega
    dsimp only [s,a]
    conv_lhs => rw [h]
    push_cast
    ring
  have ha : 39998≤ a := by dsimp only [a]; exact_mod_cast (show 39998≤120000-i-j-2 by omega)
  have ha' : 0<a := by linarith
  have hs : 0< s+1-j := by linarith
  have hs' : 0< s+1 := by linarith
  have hx : 1/(j:ℝ)+1/(s+1-j)=(s+1)/((j:ℝ)*(s+1-j)) := by field_simp;ring
  rw [ticket,ite_eq_left hj]
  change 120000/(2*(i:ℝ)*j*a) ≤ 120000*40000/(2*(i:ℝ)*(s+1)*(40000-3))*
    (1/(j:ℝ)+1/(s+1-j))
  rw [hx]
  field_simp
  linarith

lemma increment (i j : ℕ) (hi : 12000≤ i) (hi' : i≤40000) (hj0 : 1≤ j)
    (hij : j≤(120000-i)/2) : ticket i j ≤ scale i * (F i j - F i (j-1)) := by
  by_cases hj : 41520≤ j
  · have h1 : (1:ℝ)< j := by exact_mod_cast (show 1< j by omega)
    have h2 : (1:ℝ)<((120000-i:ℕ):ℝ)+1-j := by
      have h : (j:ℝ)<((120000-i:ℕ):ℝ) := by exact_mod_cast (show j<120000-i by omega)
      linarith
    apply (kernel_step i j hi hi' hj hij).trans
    apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
    unfold F
    rw [max_eq_right (show 41519≤ j by omega),max_eq_right (show 41519≤ j-1 by omega),
      Nat.cast_sub hj0,Nat.cast_one]
    have hl := log_step h2
    rw [show ((120000-i:ℕ):ℝ)+1-j-1=((120000-i:ℕ):ℝ)-j by ring,
      show ((120000-i:ℕ):ℝ)+1-j=((120000-i:ℕ):ℝ)-(j-1) by ring] at hl
    rw [show ((120000-i:ℕ):ℝ)+1-j=((120000-i:ℕ):ℝ)-(j-1) by ring]
    linarith only [log_step h1,hl]
  · simp only [ticket,ite_eq_right hj,F,max_eq_left (show j≤41519 by omega),
      max_eq_left (show j-1≤41519 by omega),sub_self,mul_zero,le_refl]

theorem row_ticket_zero (i : ℕ) (hi : 36960 < i) :
    (∑ k∈range ((120000-i)/2+1-i),ticket i (i+k)) = 0 := by
  apply sum_eq_zero
  intro k hk
  have h := mem_range.mp hk
  unfold ticket
  exact ite_eq_right (by omega : ¬41520 ≤ i+k)

theorem row_integral (i : ℕ) (hi : 12000≤ i) (hi' : i≤40000) :
    (∑ k∈range ((120000-i)/2+1-i),ticket i (i+k)) ≤
      scale i * (if i≤36960 then Real.log ((((120000-i:ℕ):ℝ)-41519)/41519) else 0) := by
  by_cases h : 36960 < i
  · rw [row_ticket_zero i h,ite_eq_right (not_le.mpr h),mul_zero]
  have hu := le_of_not_gt h
  rw [ite_eq_left hu]
  let n := (120000-i)/2+1-i
  let f := fun k => F i (i+k-1)
  have hscale : 0≤ scale i := by unfold scale; positivity
  have hs : ∀ k∈range n, ticket i (i+k) ≤ scale i*(f (k+1)-f k) := by
    intro k hk
    have hu : k < (120000-i)/2+1-i := mem_range.mp hk
    dsimp [f]
    exact increment i _ hi hi' (by omega) (by omega)
  apply (sum_le_sum hs).trans
  rw [←mul_sum,sum_range_sub]
  apply mul_le_mul_of_nonneg_left _ hscale
  have h0 : f 0 = -Real.log ((((120000-i:ℕ):ℝ)-41519)/41519) := by
    have h : 41519<((120000-i:ℕ):ℝ) := by exact_mod_cast (show 41519<120000-i by omega)
    unfold f F
    rw [max_eq_left (show i+0-1≤41519 by omega),Real.log_div (by linarith) (by norm_num)]
    push_cast
    ring
  have hn : f n ≤ 0 := by
    unfold f F
    apply sub_nonpos.mpr
    apply Real.log_le_log
    · exact_mod_cast (show 0< max 41519 (i+n-1) by omega)
    · apply le_sub_iff_add_le.mpr
      exact_mod_cast (show max 41519 (i+n-1)+max 41519 (i+n-1)≤120000-i by dsimp [n]; omega)
  linarith only [h0,hn]

#print axioms row_integral
end ChenNovaWideGrid
