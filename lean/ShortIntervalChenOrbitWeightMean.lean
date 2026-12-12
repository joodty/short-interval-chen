/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTSpectrum

/-! The unit-centered Fourier coefficient has exact zero mean over
the multiplicative input p, separately at each frequency. This uses
the permutation x ↦ x⁻¹ N of the unit group, including moduli that
are composite or equal to one. -/

namespace ChenOrbit
open Finset ChenOrbitAbel.CRT
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

variable {N r p q : ℕ} [NeZero r]

lemma spectrum_cast (N p : ℕ) (a : ZMod r) :
    spectrum N p a = if IsUnit (p:ZMod r) then
      coeff ((p:ZMod r)⁻¹*(N:ZMod r)) a else 0 := by
  simp only [ChenOrbitAbel.CRT.spectrum,ChenOrbitAbel.CRT.target,ZMod.natCast_zmod_val,ZMod.isUnit_iff_coprime]

theorem spectrum_mod (h : Nat.ModEq r p q) (a : ZMod r) :
    spectrum N p a = spectrum N q a := by
  have he : (p:ZMod r)=(q:ZMod r) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  rw [spectrum_cast,spectrum_cast,he]

lemma unit_permute (hn : N.Coprime r) (F : ZMod r → ℂ) :
    (∑ u : (ZMod r)ˣ,F (u.val⁻¹*(N:ZMod r))) = ∑ v : (ZMod r)ˣ,F v.val := by
  let f (u : (ZMod r)ˣ) := u⁻¹ * ZMod.unitOfCoprime N hn
  have hf (u : (ZMod r)ˣ) : f (f u) = u := by
    unfold f
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_comm u,inv_mul_cancel_left]
  refine sum_bij' (fun u _ => f u) (fun u _ => f u) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun u _ => hf u) (fun u _ => hf u) ?_
  intro u _
  simp only [f,Units.val_mul,ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]

lemma coeff_mean (a : ZMod r) :
    (∑ u : (ZMod r)ˣ,coeff u.val a) = 0 := by
  have hφ : (r.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  unfold coeff
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,
    mul_comm (r.totient:ℂ),mul_assoc,inv_mul_cancel₀ hφ,mul_one,sub_self]

theorem spectrum_mean (hn : N.Coprime r) (a : ZMod r) :
    (∑ p∈range r,spectrum N p a) = 0 := by
  let F (x : ZMod r) := coeff (x⁻¹*(N:ZMod r)) a
  calc
    _ = ∑ x : ZMod r, if IsUnit x then F x else 0 := by
      refine sum_bij' (fun p _ => (p:ZMod r)) (fun x _ => x.val)
        (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr (ZMod.val_lt x))
        (fun _ hp => ZMod.val_natCast_of_lt (mem_range.mp hp))
        (fun x _ => ZMod.natCast_zmod_val x) (fun p _ => spectrum_cast N p a)
    _ = ∑ u : (ZMod r)ˣ,F u.val := sum_units F
    _ = ∑ u : (ZMod r)ˣ,coeff u.val a := unit_permute hn (fun x => coeff x a)
    _ = 0 := coeff_mean a

#print axioms spectrum_mod
#print axioms spectrum_mean
end
end ChenOrbit
