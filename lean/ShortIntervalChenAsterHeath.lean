/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaVaughan

/-! Finite fifth-order Heath-Brown identity in Dirichlet convolution.
The cutoff support bound applies to any order and any trailing factor. -/
namespace ChenAster.Heath
open Finset ArithmeticFunction ChenNovaVaughan
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section
set_option maxHeartbeats 1300000

def V (Z : ℕ) : ArithmeticFunction ℝ := short Z (μ : ArithmeticFunction ℝ)

def B (Z : ℕ) : ArithmeticFunction ℝ := 1 - (ζ : ArithmeticFunction ℝ) * V Z

lemma B_eq (Z : ℕ) : B Z = beta Z := by
  rw [B,V,beta,long,sub_mul,coe_moebius_mul_coe_zeta,mul_comm]

theorem power_zero (f : ArithmeticFunction ℝ) {Z k n : ℕ} (hn : n < (Z+1)^k) :
    (B Z ^ k * f) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega,ArithmeticFunction.map_zero]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [pow_succ',mul_assoc,ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro x hx
    by_cases h : x.1 ≤ Z
    · rw [B_eq,beta_zero h,zero_mul]
    have hs : x.2 < (Z+1)^k := by
      by_contra! hs
      apply hn.not_ge
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,mul_comm x.1]
      exact Nat.mul_le_mul hs (by omega)
    rw [ih hs,mul_zero]

theorem fifth_zero {Z n : ℕ} (hn : n < (Z+1)^5) :
    (B Z ^ 5 * vonMangoldt) n = 0 :=
  power_zero vonMangoldt hn

/-- Each term is a convolution of j copies of the truncated Möbius weight,
j-1 unrestricted zeta factors, and one logarithm. -/
def term (Z j : ℕ) : ArithmeticFunction ℝ :=
  V Z ^ j * (ζ : ArithmeticFunction ℝ) ^ (j-1) * ArithmeticFunction.log

lemma algebra (Z : ℕ) :
    vonMangoldt = (↑(5:ℕ) : ArithmeticFunction ℝ) * term Z 1 -
      (↑(10:ℕ) : ArithmeticFunction ℝ) * term Z 2 +
      (↑(10:ℕ) : ArithmeticFunction ℝ) * term Z 3 -
      (↑(5:ℕ) : ArithmeticFunction ℝ) * term Z 4 +
      term Z 5 + B Z ^ 5 * vonMangoldt := by
  unfold term B
  norm_num
  rw [←vonMangoldt_mul_zeta]
  ring

lemma coeff_apply (a : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    ((a : ArithmeticFunction ℝ) * f) n = (a:ℝ) * f n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ,add_mul,one_mul,_root_.add_apply,ih,Nat.cast_succ,add_mul,one_mul]

theorem fifth {Z n : ℕ} (hn : n < (Z+1)^5) :
    vonMangoldt n = 5 * term Z 1 n - 10 * term Z 2 n +
      10 * term Z 3 n - 5 * term Z 4 n + term Z 5 n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (algebra Z)
  change vonMangoldt n = ((↑(5:ℕ) : ArithmeticFunction ℝ) * term Z 1) n -
      ((↑(10:ℕ) : ArithmeticFunction ℝ) * term Z 2) n +
      ((↑(10:ℕ) : ArithmeticFunction ℝ) * term Z 3) n -
      ((↑(5:ℕ) : ArithmeticFunction ℝ) * term Z 4) n +
      term Z 5 n + (B Z ^ 5 * vonMangoldt) n at h
  simp only [coeff_apply,fifth_zero hn,add_zero] at h
  norm_num at h
  exact h

theorem fifth_sum {Z n : ℕ} (hn : n < (Z+1)^5) :
    vonMangoldt n = ∑ j∈Icc 1 5, (-1:ℝ)^(j-1) * ((5:ℕ).choose j:ℝ) *
      (V Z ^ j * (ζ : ArithmeticFunction ℝ) ^ (j-1) * ArithmeticFunction.log) n := by
  change vonMangoldt n = ∑ j∈Icc 1 5, (-1:ℝ)^(j-1) * ((5:ℕ).choose j:ℝ) * term Z j n
  rw [fifth hn,show Icc 1 (5:ℕ) = {1,2,3,4,5} by decide]
  norm_num [Nat.choose]
  ring

#print axioms power_zero
#print axioms fifth_zero
#print axioms algebra
#print axioms fifth
#print axioms fifth_sum
end
end ChenAster.Heath
