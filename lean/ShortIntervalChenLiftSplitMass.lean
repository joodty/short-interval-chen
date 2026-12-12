/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenLiftSplitPower
import ShortIntervalChenAqSwitchRecipPrimeError

/-! A square-root budget for the high powers. Telescoping in the
short cofactor saves one logarithm compared with separate harmonic
bounds in both small factors. -/
namespace ChenLift
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def properLoad (N i : ℕ) : ℝ :=
  ∑ j∈(Ioc 0 (N/i)).filter (fun j => ¬j.Prime), vonMangoldt j

lemma root_step (N k : ℕ) :
    Real.sqrt (N/(k+1):ℕ) ≤
      2*Real.sqrt N * (Real.sqrt ((k+1:ℕ):ℝ) - Real.sqrt k) := by
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (k+1))
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
  have h₃ : (1:ℝ) ≤ 2 * (Real.sqrt ((k+1:ℕ):ℝ) - Real.sqrt k) * Real.sqrt ((k+1:ℕ):ℝ) := by
    have hs : ((k+1:ℕ):ℝ)=(k:ℝ)+1 := by push_cast; rfl
    nlinarith only [h₁,h₂,hs,sq_nonneg (Real.sqrt ((k+1:ℕ):ℝ) - Real.sqrt k)]
  have ht : ((N/(k+1):ℕ):ℝ)*((k+1:ℕ):ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (k+1)
  have hx := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_mul (by positivity)] at hx
  apply (mul_le_mul_iff_left₀ (show 0 < Real.sqrt ((k+1:ℕ):ℝ) by positivity)).mp
  exact hx.trans ((le_mul_of_one_le_right (Real.sqrt_nonneg _) h₃).trans_eq (by ring))

lemma root_strip (N W : ℕ) :
    (∑ i∈Ioc 0 W, Real.sqrt (N/i:ℕ)) ≤ 2*Real.sqrt N*Real.sqrt W := by
  induction W with
  | zero =>
    have h : Ioc (0:ℕ) 0 = ∅ := by
      ext i
      simp only [mem_Ioc,notMem_empty,iff_false]
      omega
    simp [h]
  | succ k ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le k)]
    exact (add_le_add ih (root_step N k)).trans_eq (by ring)

lemma properLoad_le {N : ℕ} (hn : 2≤N) (i : ℕ) :
    properLoad N i ≤ 2*Real.sqrt (N/i:ℕ)*Real.log N :=
  ChenAqRecip.powers hn (Nat.div_le_self _ _)

theorem properLoad_sum {N : ℕ} (hn : 2≤N) (W : ℕ) :
    (∑ i∈Ioc 0 W, properLoad N i) ≤
      4*Real.sqrt ((N:ℝ)*W)*Real.log N := by
  have hl := Real.log_natCast_nonneg N
  apply (sum_le_sum (fun i (_ : i∈Ioc 0 W) => properLoad_le hn i)).trans
  rw [←sum_mul,←mul_sum,Real.sqrt_mul (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (root_strip N W) (by norm_num : (0:ℝ)≤2)) hl).trans_eq (by ring)

lemma properLoad_fiber {N : ℕ} (hn : 2≤N) (W d : ℕ) (hd : 0<d) :
    (∑ b∈Ioc 0 (W/d), properLoad N (d*b)) ≤
      (4*Real.sqrt ((N:ℝ)*W)*Real.log N)*(d:ℝ)⁻¹ := by
  have hl := Real.log_natCast_nonneg N
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hs : Real.sqrt (N/d:ℕ)*Real.sqrt (W/d:ℕ) ≤ Real.sqrt ((N:ℝ)*W)*(d:ℝ)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ hd']
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have hN : ((N/d:ℕ):ℝ)*d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
    have hW : ((W/d:ℕ):ℝ)*d ≤ W := by exact_mod_cast Nat.div_mul_le_self W d
    exact (show ((N/d:ℕ):ℝ)*((W/d:ℕ):ℝ)*(d:ℝ)^2 =
      ((N/d:ℕ):ℝ)*d*(((W/d:ℕ):ℝ)*d) by ring).trans_le
      (mul_le_mul hN hW (by positivity) (by positivity))
  apply (sum_le_sum (fun b (_ : b∈Ioc 0 (W/d)) => properLoad_le hn (d*b))).trans
  simp only [←Nat.div_div_eq_div_mul]
  rw [←sum_mul,←mul_sum]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (root_strip (N/d) (W/d)) (by norm_num : (0:ℝ)≤2)) hl).trans ?_
  calc
    _ = 4*(Real.sqrt (N/d:ℕ)*Real.sqrt (W/d:ℕ))*Real.log N := by ring
    _ ≤ 4*(Real.sqrt ((N:ℝ)*W)*(d:ℝ)⁻¹)*Real.log N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hl
    _ = _ := by ring

#print axioms properLoad_sum
#print axioms properLoad_fiber
end
end ChenLift
