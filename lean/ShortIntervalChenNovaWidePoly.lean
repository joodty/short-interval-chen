/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaWideTable

namespace ChenNovaWideGrid
open Finset Real
set_option maxHeartbeats 1000000

lemma series {x : ℝ} (hx : 0≤x) (hu : x≤1/3) :
    Real.log ((1+x)/(1-x)) ≤ 2*(x+x^3/3+x^5/5+x^7/7+9/8*x^9) := by
  have h := Real.log_div_le_sum_range_add hx (by linarith) 4
  norm_num [Finset.sum_range_succ] at h
  have hq : x^9/(1-x^2) ≤ 9/8*x^9 := by
    have hu' : x^2≤1/9 := by nlinarith
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_nonneg (show 0≤x^9 by positivity) (sub_nonneg.mpr hu')]
  linarith only [hq,h]

lemma poly_bound (p q : ℕ) (hq : 0<q) (hp : 3*p ≤ q) :
    Real.log (((q:ℝ)+p)/(q-p:ℝ)) ≤ 2*(poly p q:ℝ)/(840*(q:ℝ)^9) := by
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hp' : (3:ℝ)*p ≤ q := by exact_mod_cast hp
  have h := series (by positivity : 0≤(p:ℝ)/q) (by rw [div_le_iff₀ hq']; linarith)
  have hqp : 0<(q:ℝ)-p := by linarith
  have hx : 0<1-(p:ℝ)/q := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hq']
    linarith
  rw [show ((q:ℝ)+p)/(q-p:ℝ) = (1+(p:ℝ)/q)/(1-(p:ℝ)/q) by field_simp]
  apply h.trans_eq
  unfold poly
  push_cast
  field_simp
  ring

lemma log_cap (i : ℕ) (hl : 12000≤ i) (hu : i≤40000) :
    (if i≤36960 then Real.log ((((120000-i:ℕ):ℝ)-41519)/41519) else 0) ≤
      2*(poly (if i≤36960 then 36962-i else 0) (120000-i):ℝ)/(840*((120000-i:ℕ):ℝ)^9) := by
  by_cases ho : 36960 < i
  · rw [ite_eq_right (not_le.mpr ho)]
    positivity
  have h := le_of_not_gt ho
  rw [ite_eq_left h,ite_eq_left h]
  have he : (((120000-i:ℕ):ℝ)-41519)/41519 =
      (((120000-i:ℕ):ℝ)+(36962-i:ℕ))/(((120000-i:ℕ):ℝ)-(36962-i:ℕ)) := by
    rw [Nat.cast_sub (show i≤120000 by omega),Nat.cast_sub (show i≤36962 by omega)]
    push_cast
    rw [show 120000-(i:ℝ)-(36962-i)=83038 by ring]
    ring
  rw [he]
  exact poly_bound _ _ (by omega) (by omega)

lemma ceiling (i : ℕ) (hi : 12000≤ i) (hu : i≤40000) :
    (num i:ℝ) ≤ (row i:ℝ)*(den i:ℝ) := by
  have hd : 0<den i := by
    unfold den
    have : 0<120000-i := by omega
    have : 0< i := by omega
    positivity
  have hh := Nat.lt_mul_div_succ (num i+den i-1) hd
  rw [Nat.mul_add,Nat.mul_one] at hh
  have hc := Nat.mul_comm (den i) (row i)
  unfold row at hc ⊢
  exact_mod_cast (show num i ≤ (num i+den i-1)/den i*den i by omega)

#print axioms log_cap
end ChenNovaWideGrid
