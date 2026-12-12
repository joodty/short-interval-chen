/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Dyadic shell counts and their contribution to a two-index remainder. -/
namespace ChenAqSaw

lemma width_log {N : ℕ} (h : 1 ≤ Real.log N) :
    ((Nat.log 2 N+1 : ℕ):ℝ) ≤ 3*Real.log N := by
  have hb := Real.natLog_le_logb N 2
  change ((Nat.log 2 N:ℕ):ℝ) ≤ Real.log N / Real.log 2 at hb
  have hl : (69/100:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have h₃ := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))
  push_cast
  linarith

theorem squared_error {N : ℕ} {X C : ℝ} (h : 1 ≤ Real.log N) (hx : 0 ≤ X) (hc : 0 ≤ C) :
    (4*Real.log N*X + (1+Real.log N)*((Nat.log 2 N+1:ℕ):ℝ)*(C*X*(Real.log N)^3) +
      ((Nat.log 2 N+1:ℕ):ℝ)^2*(C*X*(Real.log N)^3)) ≤ (4+15*C)*X*(Real.log N)^5 := by
  have hl := Real.log_natCast_nonneg N
  have hw := width_log h
  have h₂ : 1 + Real.log N ≤ 2*Real.log N := by linarith
  have h₃ : Real.log N ≤ (Real.log N)^5 := by
    simpa using pow_le_pow_right₀ h (show 1 ≤ 5 by decide)
  calc
    _ ≤ 4*(Real.log N)^5*X + (2*Real.log N)*(3*Real.log N)*(C*X*(Real.log N)^3) +
        (3*Real.log N)^2*(C*X*(Real.log N)^3) := by gcongr
    _ = _ := by ring

#print axioms width_log
#print axioms squared_error
end ChenAqSaw
