/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenAster.BothMoment
open Finset

variable {ι : Type*} {I : Finset ι} {p s : ι → ℝ}

/-- Interpolate the first two moments of p against the sixth moment of s.
Only p needs to have a sign. -/
theorem sixth (I : Finset ι) (p s : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i) :
    (∑ i ∈ I, p i*s i)^6 ≤
      (∑ i ∈ I, p i)^4 * (∑ i ∈ I, (p i)^2) * ∑ i ∈ I, (s i)^6 := by
  let P := ∑ i ∈ I, p i
  let R := ∑ i ∈ I, (p i)^2
  let S := ∑ i ∈ I, (s i)^6
  let B := ∑ i ∈ I, p i*(s i)^2
  let C := ∑ i ∈ I, p i*Real.sqrt (p i)
  let D := ∑ i ∈ I, Real.sqrt (p i)*(s i)^4
  have hP : 0 ≤ P := sum_nonneg hp
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hn (i) (hi : i ∈ I) := mul_nonneg (hp i hi) (sq_nonneg (s i))
  have hB : 0 ≤ B := sum_nonneg hn
  have ha : (∑ i ∈ I, p i*s i)^2 ≤ P*B := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hp hn
    intro i _
    exact le_of_eq (by ring)
  have hb : B^2 ≤ C*D := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i hi => mul_nonneg (hp i hi) (Real.sqrt_nonneg _)
    · intro i _; positivity
    · intro i hi
      rw [mul_assoc,← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (hp i hi)]
      exact le_of_eq (by ring)
  have hc : C^2 ≤ P*R := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hp (fun _ _ => sq_nonneg _)
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hp i hi),mul_comm]
  have hd : D^2 ≤ B*S := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul I hn
    · intro i _; positivity
    · intro i hi
      rw [mul_pow,Real.sq_sqrt (hp i hi)]
      exact le_of_eq (by ring)
  have h3 : B^3 ≤ P*R*S := by
    rcases hB.eq_or_lt with h | h
    · rw [← h, zero_pow (by decide : (3:ℕ) ≠ 0)]; positivity
    apply le_of_mul_le_mul_left _ h
    calc
      _ = (B^2)^2 := by ring
      _ ≤ (C*D)^2 := pow_le_pow_left₀ (sq_nonneg _) hb 2
      _ = C^2*D^2 := mul_pow _ _ _
      _ ≤ P*R*(B*S) := mul_le_mul hc hd (sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ = ((∑ i ∈ I, p i*s i)^2)^3 := by ring
    _ ≤ (P*B)^3 := pow_le_pow_left₀ (sq_nonneg _) ha 3
    _ = P^3*B^3 := mul_pow _ _ _
    _ ≤ P^3*(P*R*S) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = P^4*R*S := by ring

variable {M Q T X L : ℝ}

/-- A common loss in the three input estimates enters with power 4+1+1. -/
theorem with_loss (hM : 0 ≤ M) (hQ : 0 < Q) (hT : 0 ≤ T)
    (hX : 0 < X) (hL : 0 ≤ L) (hp : ∀ i ∈ I, 0 ≤ p i)
    (hmain : M*Q ≤ ∑ i ∈ I, p i*s i)
    (h1 : (∑ i ∈ I, p i) ≤ L*Q^2*T/Real.sqrt X)
    (h2 : (∑ i ∈ I, (p i)^2) ≤ L)
    (h6 : (∑ i ∈ I, (s i)^6) ≤ L*Q^2*T*M^3) :
    M^3*X^2 ≤ L^6*Q^4*T^5 := by
  rcases hM.eq_or_lt with hm | hm
  · rw [← hm, zero_pow (by decide : (3:ℕ) ≠ 0), zero_mul]; positivity
  have h := (pow_le_pow_left₀ (mul_nonneg hM hQ.le) hmain 6).trans (sixth I p s hp)
  have h1' := (le_div_iff₀ (Real.sqrt_pos.mpr hX)).mp h1
  have hP : 0 ≤ ∑ i ∈ I, p i := sum_nonneg hp
  have hx : (Real.sqrt X)^4 = X^2 := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt hX.le]
  apply le_of_mul_le_mul_left _ (show 0 < M^3*Q^6 by positivity)
  calc
    _ = (M*Q)^6 * X^2 := by ring
    _ ≤ ((∑ i ∈ I, p i)^4 * (∑ i ∈ I, (p i)^2) * ∑ i ∈ I, (s i)^6) * X^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ((∑ i ∈ I, p i)*Real.sqrt X)^4 * (∑ i ∈ I, (p i)^2) * ∑ i ∈ I, (s i)^6 := by
      rw [mul_pow _ (Real.sqrt X),hx]
      ring
    _ ≤ (L*Q^2*T)^4 * L * (L*Q^2*T*M^3) := by gcongr
    _ = _ := by ring

theorem combine (hM : 0 ≤ M) (hQ : 0 < Q) (hT : 0 ≤ T) (hX : 0 < X)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hmain : M*Q ≤ ∑ i ∈ I, p i*s i)
    (h1 : (∑ i ∈ I, p i) ≤ Q^2*T/Real.sqrt X)
    (h2 : (∑ i ∈ I, (p i)^2) ≤ 1)
    (h6 : (∑ i ∈ I, (s i)^6) ≤ Q^2*T*M^3) :
    M^3*X^2 ≤ Q^4*T^5 := by
  simpa only [one_pow,one_mul] using with_loss hM hQ hT hX zero_le_one hp hmain
    (by simpa only [one_mul] using h1) h2 (by simpa only [one_mul] using h6)

theorem margins {h d : ℝ} (hh : 817/1000 ≤ h) (_hu : h ≤ 1)
    (hl : h-501/1000 ≤ d) (hd : d ≤ (376/1000)*h/(817/1000)) :
    2*d+1-h ≤ 935/1000 ∧ 2*d ≤ h ∧ 316/1000 ≤ d ∧
      4*d+5*(1-h)-2 ≤ 419/1000 ∧ (419/1000:ℝ) < 3*(14/100) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms sixth
#print axioms with_loss
#print axioms combine
#print axioms margins
end ChenAster.BothMoment
