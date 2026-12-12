/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipAnyRows

/-! Abel summation in the physical product. Thresholds in n = p b,
rather than thresholds in b alone, keep both endpoints common to
all factors and moduli. -/
namespace ChenAqRecip
open Finset ChenNovaVaughan ChenAqUnit
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1400000
noncomputable section

def mob (p : ℕ) := (μ p:ℝ)
def mobLog (p : ℕ) := mob p * Real.log p

lemma physical_log {n R : ℕ} (hn : n≤R) :
    Real.log n = ∑ t∈range R, if t<n then increment t else 0 := by
  have he : (range R).filter (fun t => t<n) = range n := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [←sum_filter,he,increment_total]

lemma suffix_factor (L R t : ℕ) {p : ℕ} (hp : 0<p) :
    (Ioc (L/p) (R/p)).filter (fun b => t<p*b) = Ioc (max L t/p) (R/p) := by
  ext b
  rw [mem_filter,row_iff L R hp,row_iff (max L t) R hp,mem_Ioc,mem_Ioc,max_lt_iff]
  tauto

lemma abel_factor (N q L R : ℕ) {p : ℕ} (hp : 0<p) :
    (∑ b∈Ioc (L/p) (R/p), row N q (p*b) * (μ p:ℝ) * Real.log b) =
    (∑ t∈range R, increment t * (mob p * ∑ b∈Ioc (max L t/p) (R/p), row N q (p*b))) -
      mobLog p * ∑ b∈Ioc (L/p) (R/p), row N q (p*b) := by
  have h (b : ℕ) (hb : b∈Ioc (L/p) (R/p)) :
      row N q (p*b) * (μ p:ℝ) * Real.log b =
      (∑ t∈range R, if t<p*b then increment t * (mob p * row N q (p*b)) else 0) -
        mobLog p * row N q (p*b) := by
    have hb0 := (Nat.zero_le _).trans_lt (mem_Ioc.mp hb).1
    have hi := ((row_iff L R hp).mp hb)
    rw [←sum_filter,←sum_mul,sum_filter,←physical_log (mem_Ioc.mp hi).2,
      Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    unfold mobLog mob
    ring
  rw [sum_congr rfl h,sum_sub_distrib,sum_comm,←mul_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [←sum_filter,suffix_factor L R t hp,←mul_sum,←mul_sum]

theorem log_box_abel (N q L R : ℕ) {U : ℕ} (hu : U≤R) :
    box L R 0 (min U R) 0 (fun p => (μ p:ℝ)) (fun b => Real.log b) (row N q) =
    (∑ t∈range R, increment t * batch N q (max L t) R (Ioc 0 U) mob) -
      batch N q L R (Ioc 0 U) mobLog := by
  simp only [ChenNovaVaughan.box,Nat.zero_max,min_eq_left hu]
  rw [sum_congr rfl (fun p hp => abel_factor N q L R (mem_Ioc.mp hp).1),
    sum_sub_distrib,sum_comm]
  simp only [batch,mul_sum]

#print axioms log_box_abel
end
end ChenAqRecip
