/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Rational estimates for the elementary part of the one-mark
obstruction. No floating-point approximation or quadrature is used. -/
namespace ChenAqBarrier
open Real
set_option maxHeartbeats 900000
noncomputable section

def a : ℝ := 93/1000
def b : ℝ := 567/2000
def c : ℝ := 42/100
def left : ℝ := 907/2000
def right : ℝ := 1247/2000
def width : ℝ := 17/100
def ratio (D : ℝ) := ((D-a)*(D-b))/(a*b)

lemma a_pos : 0 < a := by norm_num [a]
lemma a_lt_b : a < b := by norm_num [a,b]
lemma b_lt_c : b < c := by norm_num [b,c]
lemma b_pos : 0 < b := a_pos.trans a_lt_b
lemma c_pos : 0 < c := b_pos.trans b_lt_c
lemma lr : left ≤ right := by norm_num [left,right]

lemma ratio_pos {D : ℝ} (h : b < D) : 0 < ratio D :=
  div_pos (mul_pos (sub_pos.mpr (a_lt_b.trans h)) (sub_pos.mpr h)) (mul_pos a_pos b_pos)

lemma log_top : Real.log (ratio c) ≤ (2*c/a)*(583/10000) := by
  have hp := ratio_pos b_lt_c
  have hl := Real.log_le_sub_one_of_pos
    (show 0 < (ratio c)^4 / (2:ℝ)^3 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl
  have ht := Real.log_two_lt_d9
  norm_num [ratio,a,b,c] at hl ⊢
  linarith only [hl,ht]

lemma area :
    1464/10000 ≤ (a+width)*Real.log ((a+width)/a) +
      (b+width)*Real.log ((b+width)/b) - 2*width := by
  have hw : 0 < width := by norm_num [width]
  have ha := a_pos
  have hb := b_pos
  have hx := Real.log_le_sub_one_of_pos
    (show 0 < (2:ℝ)^3/(((a+width)/a)^2) by positivity)
  have hy := Real.log_le_sub_one_of_pos
    (show 0 < (2:ℝ)^2/(((b+width)/b)^3) by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hx hy
  have ht := Real.log_two_gt_d9
  norm_num [a,b,width] at hx hy ⊢
  linarith only [hx,hy,ht]

lemma ratio_le {D : ℝ} (hl : b < D) (hu : D ≤ c) :
    ratio D / ratio c ≤ D/c := by
  rw [div_le_div_iff₀ (ratio_pos b_lt_c) c_pos]
  unfold ratio
  rw [div_mul_eq_mul_div,mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (mul_pos a_pos b_pos).le
  calc
    _ = (D-a)*((D-b)*c) := by ring
    _ ≤ (c-a)*(D*(c-b)) := by
      apply mul_le_mul (sub_le_sub_right hu _) _
        (mul_nonneg (sub_nonneg.mpr hl.le) c_pos.le) (sub_nonneg.mpr (a_lt_b.trans b_lt_c).le)
      nlinarith only [mul_le_mul_of_nonneg_left hu b_pos.le]
    _ = D*((c-a)*(c-b)) := by ring

lemma budget {D : ℝ} (hl : b < D) (hu : D ≤ c) :
    a/(2*D)*Real.log (ratio D) ≤ 583/10000 := by
  have ha := a_pos
  have hd := b_pos.trans hl
  have hc := c_pos
  have ht := Real.log_le_sub_one_of_pos (div_pos (ratio_pos hl) (ratio_pos b_lt_c))
  rw [Real.log_div (ratio_pos hl).ne' (ratio_pos b_lt_c).ne'] at ht
  have ht' : Real.log (ratio D) ≤ D/c * ((2*c/a)*(583/10000)) := by
    have hle : D/c ≤ 1 := (div_le_one hc).mpr hu
    have hbound : (2*c/a)*(583/10000) ≤ 1 := by norm_num [a,c]
    nlinarith only [ht,ratio_le hl hu,log_top,mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hbound)]
  calc
    _ ≤ a/(2*D)*(D/c * ((2*c/a)*(583/10000))) :=
      mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _ := by field_simp

#print axioms area
#print axioms budget
end
end ChenAqBarrier
