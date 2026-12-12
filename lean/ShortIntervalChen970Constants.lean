/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib
namespace Chen970Constants
open Finset Real
set_option maxHeartbeats 1500000

noncomputable def lowerCoefficient : ℝ := 4/(4849/10000:ℝ)*Real.log ((4849/10000:ℝ)/(9/80)-1)
noncomputable def markCoefficient : ℝ :=
    2/(3*(9/80:ℝ))*Real.log ((1474/10000:ℝ)/(9/80)) +
    2/(4849/10000:ℝ)*Real.log ((71/240:ℝ)*((4849/10000)-(1474/10000))/
      ((1474/10000)*((4849/10000)-(71/240))))

theorem lower_bound : (9874/1000:ℝ) ≤ lowerCoefficient := by
  have h := Real.sum_range_le_log_div (x:=(2599/4849:ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at h
  norm_num [lowerCoefficient]
  linarith only [h]

theorem mark_bound : markCoefficient ≤ (6865/1000:ℝ) := by
  have h₁ := Real.log_div_le_sum_range_add (x:=(349/2599:ℝ)) (by norm_num) (by norm_num) 10
  have h₂ := Real.log_div_le_sum_range_add (x:=(21592597/38313653:ℝ)) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at h₁ h₂
  norm_num [markCoefficient]
  linarith only [h₁,h₂]

theorem coefficient_margin : (3009/1000:ℝ) ≤ lowerCoefficient-markCoefficient := by linarith only [lower_bound,mark_bound]
end Chen970Constants
#print axioms Chen970Constants.coefficient_margin
