/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticRestrict

namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 650000

lemma position {q k : ℕ} (hq : 0 < q) (hk : k.Coprime q) (c u : ℕ) :
    ∃ w : ℕ, ∀ j : ℕ, Nat.ModEq q (c+k*j) u ↔ q∣j+w := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime k q).mpr hk
  let z := (k:ZMod q)⁻¹*((c:ZMod q)-u)
  refine ⟨z.val,?_⟩
  intro j
  unfold Nat.ModEq
  rw [←ZMod.natCast_eq_natCast_iff',←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,
    Nat.cast_add,ZMod.natCast_zmod_val,←sub_eq_zero]
  have he : (k:ZMod q)*(j+z) = (c:ZMod q)+k*j-u := by
    dsimp only [z]
    rw [mul_add,←mul_assoc,ZMod.mul_inv_of_unit _ hu]
    ring
  rw [←he]
  conv_lhs => rw [←mul_zero (k:ZMod q)]
  exact hu.mul_right_inj

lemma congruences {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (h : m.Coprime d)
    (hk : k.Coprime (m*d)) (c u B L : ℕ) :
    |(∑ j∈Ioc B (B+L), if Nat.ModEq m (c+k*j) u ∧ d∣c+k*j then (1:ℝ) else 0)
      - (L:ℝ)/(m*d)| ≤ 1 := by
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder h u 0
  obtain ⟨w,hw⟩ := position (Nat.mul_pos hm hd) hk c x
  have he (j : ℕ) : (Nat.ModEq m (c+k*j) u ∧ d∣c+k*j) ↔ m*d∣j+w := by
    rw [←hw,←Nat.modEq_and_modEq_iff_modEq_mul h,←Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => ⟨h.1.trans hx.symm,h.2.trans hy.symm⟩,fun h => ⟨h.1.trans hx,h.2.trans hy⟩⟩
  simp_rw [he]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simpa only [Nat.add_sub_cancel_left,Nat.cast_mul] using
    ChenNovaTypeI.count_err B (B+L) w (m*d) (Nat.mul_pos hm hd) (Nat.le_add_right _ _)

#print axioms congruences
end ChenAqUnit.Crt
