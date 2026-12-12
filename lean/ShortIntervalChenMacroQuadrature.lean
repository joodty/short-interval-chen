/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenMacroQuadrature
open Real Finset

/-- Integer ceiling in units of 10⁻¹² for a mesh cell of the ordered
three-factor weight with marking point 1/3. -/
def ticket (i j : ℕ) : ℕ :=
  let m := 600
  let w := m - ((m-3*(i+1)) + (m-3*(j+1)) + (m-3*(m-i-j)))
  let d := i*j*(m-i-j-2)
  (w*10^12+d-1)/d

def rowAux (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowAux i j + ticket i (i+j)

def row (i : ℕ) : ℕ := rowAux i ((600-i)/2+1-i)

def table : ℕ → ℕ
  | 0 => 0
  | i+1 => table i + row (74+i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem table_exact : table 127 = 507986864446 := by decide +kernel

/-- Lower bound on the analytic budget at the common distribution level
249/500. It is stated separately from the distribution hypotheses. -/
theorem log_budget :
    (518/1000:ℝ) < Real.log (2241/2000:ℝ) + (247/500:ℝ)*Real.log (2241/988:ℝ) := by
  have h1 := Real.sum_range_le_log_div (x := (241/4241:ℝ)) (by norm_num) (by norm_num) 4
  have h2 := Real.sum_range_le_log_div (x := (1253/3229:ℝ)) (by norm_num) (by norm_num) 6
  norm_num [sum_range_succ] at h1 h2
  linarith

theorem table_margin :
    (table 127:ℝ)/(10:ℝ)^12+1/100 <
      Real.log (2241/2000:ℝ) + (247/500:ℝ)*Real.log (2241/988:ℝ) := by
  rw [table_exact]
  exact lt_trans (by norm_num) log_budget

end ChenMacroQuadrature
#print axioms ChenMacroQuadrature.table_margin
