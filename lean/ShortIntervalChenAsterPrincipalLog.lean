/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Elementary integrals and logarithmic certificates for the direct
sieve with level 0.477 and endpoints 19/200 and 181/600. -/
namespace ChenAster.Principal
open Finset Real MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

def D : ℝ := 477/1000
def a : ℝ := 19/200
def b : ℝ := 181/600
def c : ℝ := D-3*a

theorem lower_log : (1391543/1000000:ℝ) ≤ Real.log (D/a-1) := by
  have h := Real.sum_range_le_log_div (x:=(287/477:ℝ)) (by norm_num) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at h
  norm_num [D,a]
  linarith only [h]

theorem upper_log :
    2*(Real.log (b/a*((D-a)/(D-b)))/D) ≤ (810976/100000:ℝ) := by
  have h := Real.log_div_le_sum_range_add (x:=(14787/19784:ℝ)) (by norm_num) (by norm_num) 32
  norm_num [Finset.sum_range_succ] at h
  norm_num [D,a,b]
  linarith only [h]

lemma range_pos (t : ℝ) (ht : t∈Set.uIcc a b) : 0<t ∧ 0<D-t := by
  rw [Set.uIcc_of_le (by norm_num [a,b] : a ≤ b)] at ht
  exact ⟨(by norm_num [a] : 0<a).trans_le ht.1,
    sub_pos.mpr (ht.2.trans_lt (by norm_num [b,D]))⟩

lemma base_int :
    IntervalIntegrable (fun t : ℝ => 1/(t*(D-t))) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    (fun t ht => (mul_pos (range_pos t ht).1 (range_pos t ht).2).ne')

/-- The charge with the inner correction removed. -/
theorem base_bound :
    2*(∫ t in a..b,1/(t*(D-t))) ≤ (810976/100000:ℝ) := by
  have ha : 0<a := by norm_num [a]
  have ha' : 0<D-a := by norm_num [D,a]
  have hb : 0<b := by norm_num [b]
  have hb' : 0<D-b := by norm_num [D,b]
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (fun t ht => (range_pos t ht).1.ne'))
  have hj : IntervalIntegrable (fun t : ℝ => (D-t)⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable ((continuousOn_const.sub continuousOn_id).inv₀
      (fun t ht => (range_pos t ht).2.ne'))
  have he : (∫ t in a..b,1/(t*(D-t))) = ∫ t in a..b, (t⁻¹+(D-t)⁻¹)/D := by
    apply intervalIntegral.integral_congr
    intro t ht
    obtain ⟨h1,h2⟩ := range_pos t ht
    have hd : 0<D := by norm_num [D]
    field_simp
    ring
  rw [he,intervalIntegral.integral_div,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹),integral_inv_of_pos ha hb,
    integral_inv_of_pos hb' ha',←Real.log_mul (by positivity) (by positivity)]
  exact upper_log

#print axioms lower_log
#print axioms upper_log
#print axioms base_bound
end
end ChenAster.Principal
