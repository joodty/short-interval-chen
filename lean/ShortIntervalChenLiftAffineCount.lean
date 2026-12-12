/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitCounting

/-! A solvable affine congruence gives one residue class modulo
e/gcd(e,h), with discrepancy at most one on any finite prefix. -/
namespace ChenLift
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

lemma plus_one_sum (T : ℕ) (F : ℕ→ℝ) :
    (∑ j∈range T,F (j+1)) = ∑ j∈Ioc 0 T,F j := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ,sum_Ioc_succ_top (Nat.zero_le _),ih]

lemma affine_unit_count {e h : ℕ} (he : 0<e) (hc : h.Coprime e) (A T : ℕ) :
    |(∑ j∈range T,if e∣A+h*j then (1:ℝ) else 0) - (T:ℝ)/e| ≤ 1 := by
  obtain ⟨w,hw⟩ := ChenAqUnit.Crt.position he hc A 0
  let v := w+e-1
  have ht (j : ℕ) : e∣A+h*j ↔ e∣(j+1)+v := by
    rw [←Nat.modEq_zero_iff_dvd,hw,show j+1+v=j+w+e by unfold v;omega]
    exact Nat.dvd_add_iff_left (dvd_refl e)
  simp_rw [ht]
  rw [plus_one_sum T (fun j => if e∣j+v then (1:ℝ) else 0),←sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
  simpa only [Nat.sub_zero] using ChenNovaTypeI.count_err 0 T v e he (Nat.zero_le T)

lemma affine_count {e h : ℕ} (he : 0<e) (A T : ℕ) :
    |(∑ j∈range T, if e∣A+h*j then (1:ℝ) else 0) -
      (T:ℝ)*(if e.gcd h∣A then (e.gcd h:ℝ)/e else 0)| ≤ 1 := by
  let g := e.gcd h
  have hg : 0<g := Nat.gcd_pos_of_pos_left h he
  have ge : g∣e := Nat.gcd_dvd_left _ _
  have gh : g∣h := Nat.gcd_dvd_right _ _
  by_cases ha : g∣A
  · have hq : 0<e/g := Nat.div_pos (Nat.le_of_dvd he ge) hg
    have hc : (h/g).Coprime (e/g) := (Nat.coprime_div_gcd_div_gcd hg).symm
    have ht (j : ℕ) : e∣A+h*j ↔ e/g∣A/g+(h/g)*j := by
      symm
      rw [←Nat.mul_dvd_mul_iff_left hg,Nat.mul_div_cancel' ge,mul_add,
        Nat.mul_div_cancel' ha,←mul_assoc,Nat.mul_div_cancel' gh]
    have hr : (T:ℝ)*((g:ℝ)/e) = (T:ℝ)/(e/g:ℕ) := by
      have hv : (g:ℝ)*(e/g:ℕ) = e := by exact_mod_cast Nat.mul_div_cancel' ge
      rw [←hv]
      field_simp
    rw [ite_eq_left ha,hr]
    simp_rw [ht]
    exact affine_unit_count hq hc (A/g) T
  · have ht (j : ℕ) : ¬e∣A+h*j := fun hv =>
      ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left gh j)).mpr (ge.trans hv))
    rw [ite_eq_right ha,mul_zero,sub_zero]
    simp [ht]

#print axioms affine_count
end
end ChenLift
