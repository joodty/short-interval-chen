/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenLiftSplitMass

/-! The error is small even before identifying different representations
of the same product. The sets P d need not be intervals. -/
namespace ChenLift
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

lemma one_power {N W d b : ℕ} {S : Finset ℕ} (hd : 0<d) (hb : 0<b)
    (hh : ∀ p∈S, p*d≤N) :
    (∑ p∈S, if b∣p ∧ W<d*(p/b) ∧ ¬(p/b).Prime then vonMangoldt (p/b) else 0) ≤
      properLoad N (d*b) := by
  let T := S.filter (fun p=> b∣p ∧ W<d*(p/b) ∧ ¬(p/b).Prime)
  have hi : Set.InjOn (fun p : ℕ => p/b) ↑T := by
    intro p hp t ht hpt
    have hv := Nat.div_mul_cancel (mem_filter.mp hp).2.1
    rw [show p/b=t/b from hpt,Nat.div_mul_cancel (mem_filter.mp ht).2.1] at hv
    exact hv.symm
  rw [←sum_filter,←sum_image (f:=fun j:ℕ=>vonMangoldt j) hi,properLoad]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨hs,hdiv,hw,hprime⟩ := mem_filter.mp hp
  have hj : 0 < p/b := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hw;omega)
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hj,(Nat.le_div_iff_mul_le (Nat.mul_pos hd hb)).mpr ?_⟩,hprime⟩
  rw [show p/b*(d*b)=p/b*b*d by ring,Nat.div_mul_cancel hdiv]
  exact hh p hs

theorem power_fiber {N W d : ℕ} {S : Finset ℕ} (hn : 2≤N) (hd : 0<d)
    (hh : ∀ p∈S, p*d≤N) :
    (∑ p∈S, powerError W d p) ≤ (4*Real.sqrt ((N:ℝ)*W)*Real.log N)*(d:ℝ)⁻¹ := by
  unfold powerError
  rw [sum_comm]
  refine le_trans ?_ (properLoad_fiber hn W d hd)
  exact sum_le_sum (fun _ hb=> one_power hd (mem_Ioc.mp hb).1 hh)

theorem power_mass {N W : ℕ} (hn : 2≤N) (P : ℕ→Finset ℕ)
    (hh : ∀ d∈Ioc 0 W, ∀ p∈P d, p*d≤N) :
    (∑ d∈Ioc 0 W, ∑ p∈P d, powerError W d p) ≤
      4*Real.sqrt ((N:ℝ)*W)*Real.log N*(1+Real.log W) := by
  have hl := Real.log_natCast_nonneg N
  apply (sum_le_sum (fun d hd => power_fiber (W:=W) hn (mem_Ioc.mp hd).1 (hh d hd))).trans
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ht : Ioc 0 W = Icc 1 W := by ext i; rw [mem_Ioc,mem_Icc]; omega
  rw [ht]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    using harmonic_le_one_add_log W

theorem power_window {N W L R : ℕ} (hn : 2≤N) (hr : R≤N) :
    (∑ d∈Ioc 0 W, ∑ p∈Ioc (L/d) (R/d), powerError W d p) ≤
      4*Real.sqrt ((N:ℝ)*W)*Real.log N*(1+Real.log W) := by
  apply power_mass hn (fun d=>Ioc (L/d) (R/d))
  intro d hd p hp
  exact ((Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).mp (mem_Ioc.mp hp).2).trans hr

#print axioms power_fiber
#print axioms power_mass
#print axioms power_window
end
end ChenLift
