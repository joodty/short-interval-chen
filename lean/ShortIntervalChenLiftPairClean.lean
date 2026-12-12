/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Remove equal indices and large common divisors from an ordered
pair sum. The surviving pairs retain their original signs. -/
namespace ChenLift.Masked
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

def clean (J S : Finset ℕ) (G : ℝ) (w : ℕ→ℕ→ℝ) :=
  ∑ j∈J, ∑ d∈S, w j d * (∑ k∈J, ∑ e∈S,
    if j≠k ∧ (d.gcd e:ℝ)<G then w k e else 0)

variable {J S : Finset ℕ} {G M P D : ℝ}

lemma common_charge (w : ℕ→ℕ→ℝ) {d : ℕ} (hd : 0<d) (hp : 0≤P)
    (ht : (d.divisors.card:ℝ)≤D)
    (hc : ∀ t∈d.divisors, G≤(t:ℝ) →
      (∑ k∈J, ∑ e∈S.filter (fun e=>t∣e), |w k e|) ≤ P) :
    (∑ k∈J, ∑ e∈S, if G≤(d.gcd e:ℝ) then |w k e| else 0) ≤ D*P := by
  let T := d.divisors.filter (fun t : ℕ => G≤(t:ℝ))
  have hT : (T.card:ℝ)≤D := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ht
  calc
    _ ≤ ∑ k∈J, ∑ e∈S, ∑ t∈T, if t∣e then |w k e| else 0 := by
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro e _
      have hn (t : ℕ) (_ : t∈T) : 0≤(if t∣e then |w k e| else 0) := by
        split <;> positivity
      split
      next h =>
        have hg : d.gcd e∈T := mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d e,hd.ne'⟩,h⟩
        have ha := single_le_sum hn hg
        rwa [ite_eq_left (Nat.gcd_dvd_right d e)] at ha
      next => exact sum_nonneg hn
    _ = ∑ t∈T, ∑ k∈J, ∑ e∈S.filter (fun e=>t∣e), |w k e| := by
      rw [sum_comm (s:=T)]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _t∈T,P := sum_le_sum fun t ht => hc t (mem_filter.mp ht).1 (mem_filter.mp ht).2
    _ ≤ D*P := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hT hp

lemma removed_charge (w : ℕ→ℕ→ℝ) {j d : ℕ} (hj : j∈J)
    (hM : (∑ e∈S, |w j e|) ≤ M)
    (hP : (∑ k∈J, ∑ e∈S, if G≤(d.gcd e:ℝ) then |w k e| else 0) ≤ D*P) :
    |(∑ k∈J,∑ e∈S,w k e) - (∑ k∈J,∑ e∈S,
        if j≠k ∧ (d.gcd e:ℝ)<G then w k e else 0)| ≤ M+D*P := by
  have hdiag : (∑ k∈J, ∑ e∈S, if j=k then |w k e| else 0) ≤ M := by
    rw [sum_comm]
    simpa only [sum_ite_eq,ite_eq_left hj] using hM
  simp_rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (add_le_add hdiag hP)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply (abs_sum_le_sum_abs _ _).trans
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases he : j=k
  · simp only [he,ne_eq,not_true_eq_false,false_and,ite_false,ite_true,sub_zero]
    exact le_add_of_nonneg_right (by split <;> positivity)
  by_cases hg : (d.gcd e:ℝ)<G
  · simp [he,hg,not_le.mpr hg]
  · simp [he,hg,le_of_not_gt hg]

theorem clean_bound (w : ℕ→ℕ→ℝ) (hg : 0<G) (hm : 0≤M) (hp : 0≤P) (hd : 0≤D)
    (hs : ∀ d∈S,0<d) (ht : ∀ d∈S,(d.divisors.card:ℝ)≤D)
    (hj : ∀ j∈J,(∑ d∈S,|w j d|) ≤ M)
    (hc : ∀ d∈S,∀ t∈d.divisors,G≤(t:ℝ) →
      (∑ k∈J,∑ e∈S.filter (fun e=>t∣e),|w k e|) ≤ P) :
    (∑ j∈J,∑ d∈S,w j d)^2 ≤ clean J S G w + J.card*M*(M+D*P) := by
  have htotal : (∑ j∈J,∑ d∈S,|w j d|) ≤ J.card*M := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hj)
  have hnn : 0≤M+D*P := add_nonneg hm (mul_nonneg hd hp)
  refine le_trans ?_ (add_le_add (le_refl (clean J S G w))
    (mul_le_mul_of_nonneg_right htotal hnn))
  rw [sq,clean,sum_mul,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro j hj'
  rw [sum_mul,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro d hd'
  have he := removed_charge w hj' (hj j hj')
    (common_charge w (hs d hd') hp (ht d hd') (hc d hd'))
  rw [add_comm,←sub_le_iff_le_add,←mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

#print axioms clean_bound
end
end ChenLift.Masked
