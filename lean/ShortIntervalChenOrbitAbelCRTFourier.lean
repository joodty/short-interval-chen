/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRT

/-! Exact finite Fourier transform in one unit-centered row. Subtracting the
unit average removes frequency zero before multiplying the two spectra. -/
namespace ChenOrbitAbel.CRT
open Finset ChenAqUnit ChenAqUnit.Crt
open scoped Classical
set_option maxHeartbeats 650000
noncomputable section

variable {m : ℕ} [NeZero m]

def signal (u x : ZMod m) : ℂ :=
  (if x = u then 1 else 0) - (if IsUnit x then (m.totient:ℂ)⁻¹ else 0)

def coeff (u h : ZMod m) : ℂ :=
  ZMod.stdAddChar (-(u*h)) -
    (∑ x : (ZMod m)ˣ, ZMod.stdAddChar (-(x.val*h))) * (m.totient:ℂ)⁻¹

lemma sum_units (F : ZMod m → ℂ) :
    (∑ x : ZMod m, if IsUnit x then F x else 0) = ∑ x : (ZMod m)ˣ,F x.val := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun x _ => x.val)
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _,x.isUnit⟩
  · intro x _ y _ h
    exact Units.ext h
  · intro y hy
    obtain ⟨x,hx⟩ := (mem_filter.mp hy).2
    exact ⟨x,mem_univ _,hx⟩
  · intro x _
    rfl

lemma transform (u h : ZMod m) : ZMod.dft (signal u) h = coeff u h := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul,signal,mul_sub,sum_sub_distrib,mul_ite,mul_zero,mul_one,
    sum_ite_eq',mem_univ,ite_true]
  rw [sum_units (fun x : ZMod m => ZMod.stdAddChar (-(x*h))*(m.totient:ℂ)⁻¹),←sum_mul]
  rfl

lemma coeff_zero (u : ZMod m) : coeff u 0 = 0 := by
  have hφ : (m.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [coeff,mul_zero,neg_zero,AddChar.map_zero_eq_one,sum_const,card_univ,
    ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one,mul_inv_cancel₀ hφ,sub_self]

lemma char_norm (x : ZMod m) : ‖ZMod.stdAddChar x‖ = 1 :=
  (ZMod.stdAddChar : AddChar (ZMod m) ℂ).norm_apply x

lemma coeff_bound (u h : ZMod m) : ‖coeff u h‖ ≤ 2 := by
  have hφ : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  unfold coeff
  apply (norm_sub_le _ _).trans
  rw [char_norm,norm_mul,norm_inv,Complex.norm_natCast]
  have he : ‖∑ x : (ZMod m)ˣ,ZMod.stdAddChar (-(x.val*h))‖ ≤ (m.totient:ℝ) := by
    apply (norm_sum_le _ _).trans_eq
    simp only [char_norm,sum_const,card_univ,ZMod.card_units_eq_totient,
      nsmul_eq_mul,mul_one]
  exact (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (m.totient:ℝ)⁻¹))).trans_eq (by rw [mul_inv_cancel₀ hφ.ne'];norm_num)

lemma reconstruct (u x : ZMod m) :
    signal u x = (m:ℂ)⁻¹ * ∑ h∈(univ : Finset (ZMod m)).erase 0,
      ZMod.stdAddChar (h*x) * coeff u h := by
  have h := ZMod.invDFT_apply (ZMod.dft (signal u)) x
  rw [LinearEquiv.symm_apply_apply] at h
  simp only [smul_eq_mul,transform] at h
  rw [h,←add_sum_erase _ _ (mem_univ (0:ZMod m)),coeff_zero,mul_zero,zero_add]

#print axioms coeff_bound
#print axioms reconstruct
end
end ChenOrbitAbel.CRT
