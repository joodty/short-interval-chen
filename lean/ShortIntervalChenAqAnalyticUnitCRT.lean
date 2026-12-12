/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitFiber

/-! The unit fibers over two divisors of their least common multiple
meet in one unit exactly when their representatives agree on the gcd. -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 620000

noncomputable abbrev repr {m : ℕ} (a : (ZMod m)ˣ) : ℕ := (a.val).val

lemma mapped {m q : ℕ} [NeZero m] [NeZero q] (hm : m∣q) (a : (ZMod m)ˣ)
    (x : (ZMod q)ˣ) :
    ZMod.unitsMap hm x=a ↔ Nat.ModEq m (repr x) (repr a) := by
  have hx : ((repr x:ℕ):ZMod q) = x.val := ZMod.natCast_zmod_val _
  have ha : ((repr a:ℕ):ZMod m) = a.val := ZMod.natCast_zmod_val _
  rw [←Units.val_inj,ZMod.unitsMap_val]
  change (ZMod.cast x.val : ZMod m) = a.val ↔ Nat.ModEq m (repr x) (repr a)
  conv_lhs => rw [←hx,ZMod.cast_natCast hm,←ha]
  exact ZMod.natCast_eq_natCast_iff' _ _ _

lemma combined {m s : ℕ} [NeZero m] [NeZero s] [NeZero (Nat.lcm m s)]
    (a : (ZMod m)ˣ) (b : (ZMod s)ˣ)
    (h : Nat.ModEq (Nat.gcd m s) (repr a) (repr b)) :
    ∃ x : (ZMod (Nat.lcm m s))ˣ, ZMod.unitsMap (Nat.dvd_lcm_left m s) x=a ∧
      ZMod.unitsMap (Nat.dvd_lcm_right m s) x=b := by
  obtain ⟨k,ha,hb⟩ := Nat.chineseRemainder' h
  have h₁ : k.Coprime m := ha.gcd_eq.trans (ZMod.val_coe_unit_coprime a)
  have h₂ : k.Coprime s := hb.gcd_eq.trans (ZMod.val_coe_unit_coprime b)
  have h₃ : k.Coprime (Nat.lcm m s) := (h₁.mul_right h₂).coprime_dvd_right
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  let x := ZMod.unitOfCoprime _ h₃
  have hx : Nat.ModEq (Nat.lcm m s) (repr x) k := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    exact (ZMod.natCast_zmod_val x.val).trans (ZMod.coe_unitOfCoprime _ h₃)
  exact ⟨x,(mapped _ _ _).mpr ((hx.of_dvd (Nat.dvd_lcm_left m s)).trans ha),
    (mapped _ _ _).mpr ((hx.of_dvd (Nat.dvd_lcm_right m s)).trans hb)⟩

lemma alone {m s : ℕ} [NeZero m] [NeZero s] [NeZero (Nat.lcm m s)]
    (a : (ZMod m)ˣ) (b : (ZMod s)ˣ)
    (x y : (ZMod (Nat.lcm m s))ˣ)
    (hx : ZMod.unitsMap (Nat.dvd_lcm_left m s) x=a ∧ ZMod.unitsMap (Nat.dvd_lcm_right m s) x=b)
    (hy : ZMod.unitsMap (Nat.dvd_lcm_left m s) y=a ∧ ZMod.unitsMap (Nat.dvd_lcm_right m s) y=b) :
    x=y := by
  have he : Nat.ModEq (Nat.lcm m s) (repr x) (repr y) :=
    Nat.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨((mapped _ _ _).mp hx.1).trans ((mapped _ _ _).mp hy.1).symm,
       ((mapped _ _ _).mp hx.2).trans ((mapped _ _ _).mp hy.2).symm⟩
  apply Units.ext
  have ht := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr he
  simpa only [repr,ZMod.natCast_zmod_val] using ht

#print axioms combined
#print axioms alone
end ChenAqUnit.Crt
