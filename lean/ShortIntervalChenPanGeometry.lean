/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ShortIntervalChenPanGeometry
open Finset Filter Real
open scoped Topology

def productLo (N A H : ℕ) : ℕ := N-(A+H/2)-1
def productHi (N A H : ℕ) : ℕ := N-(A+H/4)-1

theorem product_endpoints {N A H : ℕ} (hN : 20 ≤ N) (hA : 2*A ≤ N) (hH : A+H ≤ N) :
    N ≤ 5*productLo N A H ∧ productLo N A H ≤ N ∧
    N ≤ 5*productHi N A H ∧ productHi N A H ≤ N := by
  unfold productLo productHi
  omega

theorem reflected_window_iff {N A H n : ℕ} (hH : A+H ≤ N) (hn : n ≤ N) :
    (A+H/4 < N-n ∧ N-n ≤ A+H/2) ↔
      (productLo N A H < n ∧ n ≤ productHi N A H) := by
  unfold productLo productHi
  omega

/-- Each of the two reflected endpoints is comparable to N in log scale. -/
theorem endpoint_log_bounds {N Y : ℕ} (hN : 25 ≤ N) (hlo : N ≤ 5*Y) (hhi : Y ≤ N) :
    0 < Real.log (Y:ℝ) ∧ Real.log (N:ℝ) ≤ 2*Real.log (Y:ℝ) := by
  have hY : 2 ≤ Y := by omega
  have hY0 : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<N by omega))
    (show (N:ℝ) ≤ (Y:ℝ)^2 by
      have : N ≤ Y*Y := by nlinarith
      exact_mod_cast (show N ≤ Y^2 by simpa [pow_two] using this))
  rw [Real.log_pow] at hlog
  exact ⟨Real.log_pos (by exact_mod_cast hY),by simpa using hlog⟩

set_option maxHeartbeats 600000 in
/-- Endpoint AP errors are o(H/log^k N) uniformly whenever the moving
window has H ≥ N/log^J N. -/
theorem endpoint_errors_absorb (J k : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A H : ℕ, 2*A ≤ N → A+H ≤ N →
      (N:ℝ) ≤ (H:ℝ)*(Real.log N)^J →
      C*((productLo N A H:ℝ)/(Real.log (productLo N A H))^(J+k+1) +
        (productHi N A H:ℝ)/(Real.log (productHi N A H))^(J+k+1)) ≤
        ε*(H:ℝ)/(Real.log N)^k := by
  let p := J+k+1
  let K : ℝ := (2:ℝ)^p
  have hK : 0<K := by dsimp [K]; positivity
  have hlarge := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 1 (2*C*K/ε))
  filter_upwards [hlarge,eventually_ge_atTop (25:ℕ)] with N hlarge hN
  intro A H hA hH hscale
  change max 1 (2*C*K/ε) ≤ Real.log (N:ℝ) at hlarge
  have hL1 : 1≤Real.log (N:ℝ) := (le_max_left _ _).trans hlarge
  have hL : 0<Real.log (N:ℝ) := by linarith
  have hbudget : 2*C*K ≤ ε*Real.log (N:ℝ) := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hlarge)
    nlinarith
  obtain ⟨hlo,hloN,hhi,hhiN⟩ := product_endpoints (by omega : 20≤N) hA hH
  have bound (Y : ℕ) (hy : N ≤ 5*Y) (hyN : Y ≤ N) :
      (Y:ℝ)/(Real.log Y)^p ≤ K*(N:ℝ)/(Real.log N)^p := by
    obtain ⟨hylog,hlg⟩ := endpoint_log_bounds hN hy hyN
    have hpow : (Real.log (N:ℝ))^p ≤ K*(Real.log (Y:ℝ))^p := by
      have hh := pow_le_pow_left₀ hL.le hlg p
      simpa [K,mul_pow] using hh
    apply (div_le_iff₀ (pow_pos hylog p)).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hL p)).2
    have hyR : (Y:ℝ) ≤ N := by exact_mod_cast hyN
    nlinarith [mul_nonneg (sub_nonneg.mpr hyR) (show 0≤K*(Real.log (Y:ℝ))^p by positivity),
      mul_nonneg (sub_nonneg.mpr hpow) (show 0≤(Y:ℝ) by positivity)]
  have htwo : (productLo N A H:ℝ)/(Real.log (productLo N A H))^p +
      (productHi N A H:ℝ)/(Real.log (productHi N A H))^p ≤
      2*K*(N:ℝ)/(Real.log N)^p := by
    have ha := bound _ hlo hloN
    have hb := bound _ hhi hhiN
    convert add_le_add ha hb using 1 <;> ring
  have hbig : 2*C*K*(N:ℝ) ≤ ε*(H:ℝ)*(Real.log N)^(J+1) := by
    have hh := mul_le_mul_of_nonneg_left hscale (show 0≤2*C*K by positivity)
    have hj := mul_le_mul_of_nonneg_right hbudget (show 0≤(H:ℝ)*(Real.log N)^J by positivity)
    rw [pow_succ]
    nlinarith only [hh,hj]
  have hresult : C*(2*K*(N:ℝ)/(Real.log N)^p) ≤ ε*(H:ℝ)/(Real.log N)^k := by
    have hLp : 0 < (Real.log N)^p := pow_pos hL _
    have hLk : 0 < (Real.log N)^k := pow_pos hL _
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hLp hLk).2
    have hLpow : (Real.log N)^p = (Real.log N)^(J+1)*(Real.log N)^k := by
      dsimp [p]; rw [←pow_add]; congr 1 <;> omega
    rw [hLpow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (pow_nonneg hL.le k)]
  exact (mul_le_mul_of_nonneg_left htwo hC.le).trans hresult

#print axioms ShortIntervalChenPanGeometry.endpoint_errors_absorb
end ShortIntervalChenPanGeometry
