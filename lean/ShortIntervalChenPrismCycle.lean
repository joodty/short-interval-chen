/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenPrism
open Finset
open scoped Classical
set_option maxHeartbeats 1300000

noncomputable def cycles (f : ℕ → ℕ → ℝ) (J : Finset ℕ) (z W : ℕ) : ℝ :=
  ∑ j ∈ J, ∑ k ∈ J, ∑ r ∈ range (W+1), ∑ s ∈ range (W+1),
    if r ≠ s ∧ j ≠ k ∧ (z+r)*j ≠ (z+s)*k ∧ (z+r)*k ≠ (z+s)*j then
      f (z+r) j * f (z+r) k * (f (z+s) j * f (z+s) k)
    else 0

private lemma one_charge (J : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hu : ∀ a b, P a → P b → a = b) {C : ℝ} (hc : 0 ≤ C) :
    (∑ k ∈ J, if P k then C else 0) ≤ C := by
  have h : (J.filter P).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => hu a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hc (by exact_mod_cast h)

private noncomputable def costCycle (z : ℕ) (C : ℝ) (j k r s : ℕ) :=
  (if r = s then C else 0) + (if j = k then C else 0) +
    (if (z+r)*j = (z+s)*k then C else 0) + (if (z+r)*k = (z+s)*j then C else 0)

private lemma costCycle_row (J : Finset ℕ) {z : ℕ} (hz : 0 < z) {C : ℝ} (hc : 0 ≤ C)
    (j r s : ℕ) :
    (∑ k ∈ J, costCycle z C j k r s) ≤ (J.card:ℝ)*(if r = s then C else 0) + 3*C := by
  have h₁ := one_charge J (fun k=>j=k) (fun _ _ ha hb=>ha.symm.trans hb) hc
  have h₂ := one_charge J (fun k=>(z+r)*j=(z+s)*k)
    (fun _ _ ha hb=>Nat.mul_left_cancel (by omega : 0 < z+s) (ha.symm.trans hb)) hc
  have h₃ := one_charge J (fun k=>(z+r)*k=(z+s)*j)
    (fun _ _ ha hb=>Nat.mul_left_cancel (by omega : 0 < z+r) (ha.trans hb.symm)) hc
  simp only [costCycle,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [h₁,h₂,h₃]

private lemma costCycle_sum (J : Finset ℕ) {z W : ℕ} (hz : 0 < z) {C : ℝ} (hc : 0 ≤ C) :
    (∑ j ∈ J, ∑ k ∈ J, ∑ r ∈ range (W+1), ∑ s ∈ range (W+1), costCycle z C j k r s)
      ≤ ((J.card:ℝ)^2*((W:ℝ)+1)+3*J.card*((W:ℝ)+1)^2)*C := by
  let R := range (W+1)
  have hr (r : ℕ) (h : r ∈ R) :
      (∑ s ∈ R, ((J.card:ℝ)*(if r = s then C else 0) + 3*C)) = J.card*C + R.card*(3*C) := by
    rw [sum_add_distrib,←mul_sum,sum_ite_eq,ite_eq_left h,sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ _ ∈ J, ∑ r ∈ R, ∑ s ∈ R, ((J.card:ℝ)*(if r = s then C else 0) + 3*C) := by
      apply sum_le_sum
      intro j _
      rw [sum_comm]
      apply sum_le_sum
      intro r _
      rw [sum_comm]
      exact sum_le_sum fun s _=>costCycle_row J hz hc j r s
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,sum_congr rfl hr,sum_const,nsmul_eq_mul]
      unfold R
      rw [card_range]
      push_cast
      ring

private lemma cycle_payment (j k r s z : ℕ) {F C : ℝ} (hc : 0 ≤ C) (hf : F ≤ C) :
    F ≤ (if r ≠ s ∧ j ≠ k ∧ (z+r)*j ≠ (z+s)*k ∧ (z+r)*k ≠ (z+s)*j then F else 0)
      + costCycle z C j k r s := by
  unfold costCycle
  by_cases a : r = s <;> by_cases b : j = k <;>
    by_cases c : (z+r)*j = (z+s)*k <;> by_cases d : (z+r)*k = (z+s)*j <;>
    split_ifs <;> first | linarith only [hc,hf] | grind

theorem cycle_bound (f : ℕ → ℕ → ℝ) (J : Finset ℕ) {z W : ℕ} {M : ℝ}
    (hz : 0 < z) (hm : 0 ≤ M)
    (hf : ∀ r ∈ range (W+1), ∀ j ∈ J, |f (z+r) j| ≤ M) :
    (∑ j ∈ J, ∑ k ∈ J, (∑ r ∈ range (W+1), f (z+r) j*f (z+r) k)^2) ≤
      cycles f J z W + ((J.card:ℝ)^2*((W:ℝ)+1)+3*J.card*((W:ℝ)+1)^2)*M^4 := by
  have expand (j k : ℕ) :
      (∑ r ∈ range (W+1), f (z+r) j*f (z+r) k)^2 =
      ∑ r ∈ range (W+1), ∑ s ∈ range (W+1),
        f (z+r) j*f (z+r) k*(f (z+s) j*f (z+s) k) := by
    rw [sq,sum_mul]
    simp only [mul_sum]
  have hc := pow_nonneg hm 4
  apply le_trans _ (add_le_add (le_refl _) (costCycle_sum (W:=W) J hz hc))
  simp only [expand,cycles,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro k hk
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro s hs
  apply cycle_payment j k r s z hc
  apply (le_abs_self _).trans
  simp only [abs_mul]
  rw [show M^4 = M*M*(M*M) by ring]
  have hjr := hf r hr j hj
  have hkr := hf r hr k hk
  have hjs := hf s hs j hj
  have hks := hf s hs k hk
  gcongr

#print axioms cycle_bound
end ChenPrism
