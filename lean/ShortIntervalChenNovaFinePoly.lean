/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaFineHarmonic

/-!
On the enlarged interval the argument of the odd logarithmic series can
slightly exceed 1/3. The bound 2/5 gives a remainder coefficient of 6/5.
-/
namespace ChenNovaFineGrid
open Finset Real
set_option maxHeartbeats 1300000

lemma series {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2/5) :
    Real.log ((1+x)/(1-x)) ≤ 2*(x+x^3/3+x^5/5+x^7/7+x^9/9+6/5*x^11) := by
  have h := Real.log_div_le_sum_range_add hx (by linarith) 5
  norm_num [Finset.sum_range_succ] at h
  have hq : x^11/(1-x^2) ≤ 6/5*x^11 := by
    have hu' : x^2 ≤ 1/6 := by nlinarith
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_nonneg (show 0≤ x^11 by positivity) (sub_nonneg.mpr hu')]
  linarith only [hq,h]

lemma poly_bound (p q : ℕ) (hq : 0 < q) (hp : 5*p ≤ 2*q) :
    Real.log (((q:ℝ)+p)/(q-p:ℝ)) ≤ 2*(poly p q:ℝ)/(315*(q:ℝ)^11) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp' : (5:ℝ)*p ≤ 2*q := by exact_mod_cast hp
  have h := series (by positivity : 0 ≤ (p:ℝ)/q) (by rw [div_le_iff₀ hq']; linarith)
  have hqp : 0 < (q:ℝ)-p := by linarith
  have hx : 0 < 1-(p:ℝ)/q := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hq']
    linarith
  rw [show ((q:ℝ)+p)/(q-p:ℝ) = (1+(p:ℝ)/q)/(1-(p:ℝ)/q) by field_simp]
  apply h.trans_eq
  unfold poly
  push_cast
  field_simp
  ring

lemma log_cap (i : ℕ) (hl : 11400 ≤ i) (hu : i ≤ 40000) :
    Real.log ((((120000-i:ℕ):ℝ)-base i)/base i) ≤
      2*(poly (120000-i-2*base i) (120000-i):ℝ)/(315*((120000-i:ℕ):ℝ)^11) := by
  have hb := base_bounds i hu
  have hb' : (0:ℝ) < base i := by exact_mod_cast (show 0 < base i by omega)
  have he : (((120000-i:ℕ):ℝ)-base i)/base i =
      (((120000-i:ℕ):ℝ)+(120000-i-2*base i:ℕ))/(((120000-i:ℕ):ℝ)-(120000-i-2*base i:ℕ)) := by
    rw [Nat.cast_sub (show 2*base i ≤ 120000-i by omega)]
    push_cast
    rw [show ((120000-i:ℕ):ℝ)-(((120000-i:ℕ):ℝ)-2*base i) = 2*base i by ring]
    field_simp
    ring
  rw [he]
  exact poly_bound _ _ (by omega) (by omega)

lemma ceiling (i : ℕ) (hi : 11400 ≤ i) (hu : i ≤ 40000) :
    (num i:ℝ) ≤ (row i:ℝ)*(den i:ℝ) := by
  have hd : 0 < den i := by
    unfold den
    have : 0 < 120000-i := by omega
    have : 0 < i := by omega
    positivity
  have hh := Nat.lt_mul_div_succ (num i+den i-1) hd
  rw [Nat.mul_add,Nat.mul_one] at hh
  have hc := Nat.mul_comm (den i) (row i)
  unfold row at hc ⊢
  exact_mod_cast (show num i ≤ (num i+den i-1)/den i*den i by omega)

theorem sum_row (i : ℕ) (hi : 11400 ≤ i) (hu : i ≤ 40000) :
    (∑ k∈range ((120000-i)/2+1-i),ticket i (i+k)) ≤ (row i:ℝ)/10^12 := by
  have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hs : 0 < ((120000-i:ℕ):ℝ) := by exact_mod_cast (show 0 < 120000-i by omega)
  have hb := ceiling i hi hu
  unfold num den at hb
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub (show 3 ≤ 40000 by omega)] at hb
  apply (row_integral i hi hu).trans
  apply (mul_le_mul_of_nonneg_left (log_cap i hi hu) (by unfold scale; positivity)).trans
  unfold scale
  field_simp
  linarith only [hb]

#print axioms log_cap
#print axioms sum_row
end ChenNovaFineGrid
