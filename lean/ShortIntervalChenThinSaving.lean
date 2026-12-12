/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenThinCost

namespace ChenThinSaving
open Real

theorem scale {M L H Q T : ℝ} (hM : 0≤M) (hL : 0≤L) (hH : 0≤H)
    (hQ : 0<Q) (hT : 0<T) (htq : T≤Q) (hm : M*T^2≤H) (hl : L*T^2≤H)
    (hhigh : Q*Real.sqrt M*Real.sqrt L*T≤H) :
    (H/Q+2*Real.sqrt H*Real.sqrt M+2*Real.sqrt H*Real.sqrt L+
      4*Q*Real.sqrt M*Real.sqrt L)*T≤9*H := by
  have ha : H/Q*T≤H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hQ]
    exact mul_le_mul_of_nonneg_left htq hH
  have hb {U : ℝ} (hu : 0≤U) (hs : U*T^2≤H) : Real.sqrt H*Real.sqrt U*T≤H := by
    have ht : Real.sqrt U*T≤Real.sqrt H := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rwa [mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hH]
    have hh := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg H)
    simpa only [←mul_assoc,Real.mul_self_sqrt hH] using hh
  linarith only [ha,hb hM hm,hb hL hl,hhigh]

theorem power_scale {N M L H Q r d u h : ℝ} (hN : 1≤N) (hM : 0≤M) (hL : 0≤L)
    (hlo : N^r≤Q) (hhi : Q≤N^d) (hH : N^h≤H) (hML : M*L≤N)
    (hm : M≤N^u) (hl : L≤N^u) (hu : u+2*r≤h) (hd : d+1/2+r≤h) :
    (H/Q+2*Real.sqrt H*Real.sqrt M+2*Real.sqrt H*Real.sqrt L+
      4*Q*Real.sqrt M*Real.sqrt L)*N^r≤9*H := by
  have hn : 0<N := by linarith
  have hT := Real.rpow_pos_of_pos hn r
  have hQ := hT.trans_le hlo
  have hH0 := (Real.rpow_pos_of_pos hn h).trans_le hH
  have haux {U : ℝ} (hub : U≤N^u) : U*(N^r)^2≤H := by
    apply (mul_le_mul_of_nonneg_right hub (sq_nonneg _)).trans
    have hid : N^u*(N^r)^2=N^(u+2*r) := by
      rw [sq,←Real.rpow_add hn,←Real.rpow_add hn]
      congr 1
      ring
    rw [hid]
    exact (Real.rpow_le_rpow_of_exponent_le hN hu).trans hH
  apply scale hM hL hH0.le hQ hT hlo (haux hm) (haux hl)
  have hs : Real.sqrt M*Real.sqrt L≤N^(1/2:ℝ) := by
    rw [←Real.sqrt_mul hM,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hML
  have hp := mul_le_mul hhi hs (mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg L))
    (Real.rpow_nonneg hn.le _)
  have h' := mul_le_mul_of_nonneg_right hp hT.le
  rw [←Real.rpow_add hn,←Real.rpow_add hn] at h'
  simpa only [mul_assoc] using h'.trans ((Real.rpow_le_rpow_of_exponent_le hN hd).trans hH)

/-- Concrete frozen near-origin heights with a positive high-conductor margin. -/
theorem receipt_scale {N M L H Q : ℝ} (hN : 1≤N) (hM : 0≤M) (hL : 0≤L)
    (hlo : N^(1/1000:ℝ)≤Q) (hhi : Q≤N^(63/200:ℝ)) (hH : N^(817/1000:ℝ)≤H)
    (hML : M*L≤N) (hm : M≤N^(7/10:ℝ)) (hl : L≤N^(7/10:ℝ)) :
    (H/Q+2*Real.sqrt H*Real.sqrt M+2*Real.sqrt H*Real.sqrt L+
      4*Q*Real.sqrt M*Real.sqrt L)*N^(1/1000:ℝ)≤9*H :=
  power_scale hN hM hL hlo hhi hH hML hm hl (by norm_num) (by norm_num)

end ChenThinSaving
#print axioms ChenThinSaving.receipt_scale
