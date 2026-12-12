/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitCRT

namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 620000

variable {N m p t s i : ℕ}

noncomputable def root (hp : p.Coprime m) (hN : N.Coprime m) : (ZMod m)ˣ :=
  (ZMod.unitOfCoprime p hp)⁻¹ * ZMod.unitOfCoprime N hN

lemma solution [NeZero m] (hp : p.Coprime m) (hN : N.Coprime m) :
    Nat.ModEq m (p*repr (root hp hN)) N := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_mul,repr,ZMod.natCast_zmod_val]
  have h : ZMod.unitOfCoprime p hp * root hp hN = ZMod.unitOfCoprime N hN := by
    unfold root
    rw [←mul_assoc,mul_inv_cancel,one_mul]
  simpa only [Units.val_mul,ZMod.coe_unitOfCoprime] using congrArg Units.val h

lemma compatible [NeZero m] [NeZero s] (hp : p.Coprime m) (ht : t.Coprime s)
    (hN : N.Coprime m) (hN' : N.Coprime s) :
    Nat.ModEq (Nat.gcd m s) (repr (root hp hN)) (repr (root ht hN')) ↔
      Nat.ModEq (Nat.gcd m s) p t := by
  have h := ((solution hp hN).of_dvd (Nat.gcd_dvd_left m s)).trans
    ((solution ht hN').of_dvd (Nat.gcd_dvd_right m s)).symm
  have hu := (ZMod.val_coe_unit_coprime (root ht hN')).coprime_dvd_right
    (Nat.gcd_dvd_right m s)
  have hv := hp.coprime_dvd_right (Nat.gcd_dvd_left m s)
  constructor
  · intro he
    exact Nat.ModEq.cancel_right_of_coprime hu.symm ((he.mul_left p).symm.trans h)
  · intro he
    exact Nat.ModEq.cancel_left_of_coprime hv.symm (h.trans
      (he.mul_right (repr (root ht hN'))).symm)

lemma row_unit [NeZero m] {q : ℕ} [NeZero q] (hm : m∣q)
    (hp : p.Coprime m) (hN : N.Coprime m) (hi : i.Coprime q) (hle : p*i ≤ N) :
    row N m (p*i) =
      (indicator hm (root hp hN) (ZMod.unitOfCoprime i hi) - 1/(m.totient:ℝ)) := by
  have h₁ : Nat.ModEq q (repr (ZMod.unitOfCoprime i hi)) i := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    exact (ZMod.natCast_zmod_val _).trans (ZMod.coe_unitOfCoprime _ hi)
  have h₂ : m∣N-p*i ↔ ZMod.unitsMap hm (ZMod.unitOfCoprime i hi) = root hp hN := by
    rw [←Nat.modEq_iff_dvd' hle,mapped]
    constructor
    · intro h
      exact (h₁.of_dvd hm).trans (Nat.ModEq.cancel_left_of_coprime hp.symm
        (h.trans (solution hp hN).symm))
    · intro h
      exact (((h₁.of_dvd hm).symm.trans h).mul_left p).trans (solution hp hN)
  unfold row indicator
  rw [ite_eq_left (hp.mul_left (hi.coprime_dvd_right hm))]
  simp only [h₂]

#print axioms solution
#print axioms compatible
#print axioms row_unit
end ChenAqUnit.Crt
