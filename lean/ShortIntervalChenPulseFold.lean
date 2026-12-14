/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseHecke

/-! Exact finite version of the unramified Hecke product formula. -/
namespace ChenPulse.Spectral
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def supported (M : ℕ) (x : ℕ→ℂ) := ∀ i,M < i → x i=0

lemma multiples {M s : ℕ} (hs : 0<s) {x : ℕ→ℂ} (hx : supported M x) (z : ℕ→ℂ) :
    (∑ i∈box M,if s∣i then x i*z (i/s) else 0) = ∑ i∈box M,x (s*i)*z i := by
  let P := (box M).filter (fun i => s*i≤M)
  have he : (∑ i∈P,x (s*i)*z i) = ∑ i∈box M,x (s*i)*z i := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have ht : M<s*i := lt_of_not_ge fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
    rw [hx _ ht,zero_mul]
  rw [←he,←sum_filter]
  symm
  apply sum_bij (fun i _ => s*i)
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs (mem_Icc.mp h1).1,h2⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hs h
  · intro n hn
    obtain ⟨hn,hnd⟩ := mem_filter.mp hn
    obtain ⟨hn0,hn1⟩ := mem_Icc.mp hn
    have hne := Nat.mul_div_cancel' hnd
    exact ⟨n/s,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hnd) hs,
      (Nat.div_le_self _ _).trans hn1⟩,hne.le.trans hn1⟩,hne⟩
  · intro i _
    rw [Nat.mul_div_cancel_left _ hs]

lemma pair {M R s : ℕ} (hs : 0<s) {x y : ℕ→ℂ} (hx : supported M x)
    (hy : supported R y) (z : ℕ→ℂ) :
    (∑ i∈box M,∑ j∈box R,x i*y j*(if s∣i ∧ s∣j then z ((i/s)*(j/s)) else 0)) =
      ∑ i∈box M,∑ j∈box R,x (s*i)*y (s*j)*z (i*j) := by
  have he := multiples hs hx (fun i => ∑ j∈box R,y (s*j)*z (i*j))
  simp only [mul_sum,←mul_assoc] at he
  rw [←he]
  apply sum_congr rfl
  intro i _
  by_cases h : s∣i
  · have ht := congrArg (x i * ·) (multiples hs hy (fun j => z (i/s*j)))
    simp only [h,true_and,ite_true,mul_sum,←mul_assoc,mul_ite,mul_zero] at ht ⊢
    exact ht
  · simp [h]

lemma factors {M R D : ℕ} {x y : ℕ→ℂ} (hx : supported M x) (hy : supported R y)
    (z : ℕ→ℂ) (h : ∀ i∈box M,∀ j∈box R,x i≠0 → y j≠0 →
      z i*z j = ∑ s∈box D,if s∣i ∧ s∣j then z ((i/s)*(j/s)) else 0) :
    (∑ i∈box M,x i*z i)*(∑ j∈box R,y j*z j) =
      ∑ k∈box (M*R),coeff M R D x y k*z k := by
  have hr : (∑ k∈box (M*R),coeff M R D x y k*z k) =
      ∑ k∈box (M*R),∑ p∈fibre M R k,productSum D x y p*z (p.1*p.2) := by
    refine sum_congr rfl fun k _ => ?_
    rw [coeff,sum_mul]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [hr,collect M R,sum_mul]
  simp only [productSum,sum_mul,mul_sum]
  calc
    _ = ∑ i∈box M,∑ j∈box R,∑ s∈box D,
         x i*y j*(if s∣i ∧ s∣j then z ((i/s)*(j/s)) else 0) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      by_cases h1 : x i=0
      · simp [h1]
      by_cases h2 : y j=0
      · simp [h2]
      rw [←mul_sum,←h i hi j hj h1 h2]
      ring
    _ = _ := by
      have ht := sum_congr rfl
        (fun s (hs : s∈box D) => pair (mem_Icc.mp hs).1 hx hy z)
      conv_rhs at ht =>
        rw [sum_comm]
        enter [2,i]
        rw [sum_comm]
      conv_lhs at ht =>
        rw [sum_comm]
        enter [2,i]
        rw [sum_comm]
      exact ht

#print axioms factors
end
end ChenPulse.Spectral
