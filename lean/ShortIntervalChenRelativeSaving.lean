/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenRelativeSaving
open Filter Real
open scoped Topology

theorem absorb (s C ε : ℝ) (a k : ℕ) (hs : 0<s) (hC : 0<C) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℝ, 0≤H →
      C*(H/(N:ℝ)^s)*(Real.log N)^a ≤ ε*H/(Real.log N)^k := by
  have hlim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop ((a+k:ℕ):ℝ) hs).bound (show 0<ε/C by positivity))
  filter_upwards [hlim,eventually_ge_atTop (2:ℕ)] with N hlim hN H hH
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl := Real.log_pos (by exact_mod_cast (show 1<N by omega) : 1<(N:ℝ))
  have hh : (Real.log N)^(a+k) ≤ (ε/C)*(N:ℝ)^s := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg hn.le _)] using hlim
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hH
  have hpow := Real.rpow_pos_of_pos hn s
  apply (le_div_iff₀ (pow_pos hl k)).mpr
  rw [pow_add] at hh'
  field_simp at hh' ⊢
  linarith only [hh']

end ChenRelativeSaving
#print axioms ChenRelativeSaving.absorb
