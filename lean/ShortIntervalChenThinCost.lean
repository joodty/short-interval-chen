/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenThinCost
open Real

lemma sqrt_add_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x+y^2)≤Real.sqrt x+y := by
  have h1 := Real.sq_sqrt (show 0≤x+y^2 by positivity)
  have h2 := Real.sq_sqrt hx
  have h3 := mul_nonneg (Real.sqrt_nonneg x) hy
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h1,h2,h3]

theorem cost {J W V M L H Q C : ℝ} (hJ : 0≤J) (hW : 0≤W) (hV : 0≤V)
    (hM : 0≤M) (hL : 0≤L) (hH : 0≤H) (hQ : 0<Q) (hC : 0≤C)
    (hJW : J*W≤C*M) (hJV : J*V≤C*L) (harea : J*W*V≤C*H) :
    J*Real.sqrt W*Real.sqrt V*Real.sqrt (W+(2*Q)^2)*Real.sqrt (V+(2*Q)^2)/Q ≤
    C*(H/Q+2*Real.sqrt H*Real.sqrt M+2*Real.sqrt H*Real.sqrt L+
      4*Q*Real.sqrt M*Real.sqrt L) := by
  let w := Real.sqrt W
  let v := Real.sqrt V
  have hw : w^2=W := Real.sq_sqrt hW
  have hv : v^2=V := Real.sq_sqrt hV
  have hw0 : 0≤w := Real.sqrt_nonneg _
  have hv0 : 0≤v := Real.sqrt_nonneg _
  have hrl := Real.sq_sqrt hL
  have hrm := Real.sq_sqrt hM
  have hrh := Real.sq_sqrt hH
  have hpair : J*w*v ≤ C*Real.sqrt M*Real.sqrt L := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp := mul_le_mul hJW hJV (mul_nonneg hJ hV) (mul_nonneg hC hM)
    rw [mul_pow,mul_pow,hw,hv,mul_pow,mul_pow,hrm,hrl]
    linarith only [hp]
  have hwv : J*W*v ≤ C*Real.sqrt H*Real.sqrt M := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp := mul_le_mul harea hJW (mul_nonneg hJ hW) (mul_nonneg hC hH)
    rw [mul_pow,mul_pow,hv,mul_pow,mul_pow,hrm,hrh]
    linarith only [hp]
  have hvw : J*V*w ≤ C*Real.sqrt H*Real.sqrt L := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp := mul_le_mul harea hJV (mul_nonneg hJ hV) (mul_nonneg hC hH)
    rw [mul_pow,mul_pow,hw,mul_pow,mul_pow,hrl,hrh]
    linarith only [hp]
  have h2Q : 0≤2*Q := by positivity
  have hprod := mul_le_mul (sqrt_add_le hW h2Q) (sqrt_add_le hV h2Q)
    (Real.sqrt_nonneg _) (add_nonneg hw0 h2Q)
  apply (div_le_iff₀ hQ).mpr
  have he : J*w*v*((w+2*Q)*(v+2*Q)) =
      J*W*V+2*Q*(J*W*v)+2*Q*(J*V*w)+4*Q^2*(J*w*v) := by rw [←hw,←hv]; ring
  have hlead := mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hJ hw0) hv0)
  change J*w*v*(_*_)≤J*w*v*((w+2*Q)*(v+2*Q)) at hlead
  rw [he] at hlead
  have h1 := mul_le_mul_of_nonneg_left hwv h2Q
  have h2 := mul_le_mul_of_nonneg_left hvw h2Q
  have h3 := mul_le_mul_of_nonneg_left hpair (show 0≤4*Q^2 by positivity)
  have hid : C*(H/Q+2*Real.sqrt H*Real.sqrt M+2*Real.sqrt H*Real.sqrt L+
      4*Q*Real.sqrt M*Real.sqrt L)*Q =
    C*H+2*Q*(C*Real.sqrt H*Real.sqrt M)+2*Q*(C*Real.sqrt H*Real.sqrt L)+
    4*Q^2*(C*Real.sqrt M*Real.sqrt L) := by field_simp
  rw [hid]
  change J*w*v*Real.sqrt (W+(2*Q)^2)*Real.sqrt (V+(2*Q)^2)≤_
  linarith only [hlead,harea,h1,h2,h3]

end ChenThinCost
#print axioms ChenThinCost.cost
