/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenUnitParseval
open Finset Complex
open scoped Classical ComplexConjugate

noncomputable def coeff {q : ℕ} [NeZero q] (w : (ZMod q)ˣ→ℂ) (χ : DirichletCharacter ℂ q) :=
  ∑ a : (ZMod q)ˣ,w a*conj (χ (a:ZMod q))

lemma char_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    conj (χ (a:ZMod q))=χ ((a:ZMod q)⁻¹) := by
  rw [←Complex.inv_eq_conj (χ.unit_norm_eq_one a)]
  have hh : χ ((a:ZMod q)⁻¹)*χ (a:ZMod q)=1 := by
    rw [←map_mul,ZMod.inv_coe_unit,Units.inv_mul,map_one]
  exact ((eq_inv_of_mul_eq_one_left hh).symm)

theorem orthog {q : ℕ} [NeZero q] (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,conj (χ (a:ZMod q))*χ (b:ZMod q)) =
      if a=b then (q.totient:ℂ) else 0 := by
  simp_rw [char_conj]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit]
  simp only [Units.val_inj]

theorem synthesis {q : ℕ} [NeZero q] (w : (ZMod q)ˣ→ℂ) (b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,coeff w χ*χ (b:ZMod q))=(q.totient:ℂ)*w b := by
  simp only [coeff,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,orthog]
  rw [sum_eq_single b]
  · simp [mul_comm]
  · intro a _ h; simp [h]
  · simp

theorem energy {q : ℕ} [NeZero q] (w : (ZMod q)ˣ→ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖coeff w χ‖^2) = (q.totient:ℝ)*∑ a : (ZMod q)ˣ, ‖w a‖^2 := by
  have inner (χ : DirichletCharacter ℂ q) : conj (coeff w χ) =
      ∑ a : (ZMod q)ˣ,conj (w a)*χ (a:ZMod q) := by simp [coeff,map_sum,map_mul]
  have point (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*conj z := by
    rw [Complex.sq_norm,Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [point]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,∑ a : (ZMod q)ˣ,
        conj (w a)*(coeff w χ*χ (a:ZMod q)) := by
      apply sum_congr rfl
      intro χ _
      rw [inner,mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro a _
      rw [←mul_sum,synthesis]
      ring

theorem coefficient_L1 {q : ℕ} [NeZero q] (w : (ZMod q)ˣ→ℂ) (hw : ∀ a, ‖w a‖≤1) :
    (∑ χ : DirichletCharacter ℂ q,‖coeff w χ‖) ≤ (q.totient:ℝ)*Real.sqrt q.totient := by
  let T := (q.totient:ℝ)
  have hT : 0≤T := Nat.cast_nonneg _
  have h1 : (∑ a : (ZMod q)ˣ, ‖w a‖^2)≤T := by
    calc
      _ ≤ ∑ _a : (ZMod q)ˣ,(1:ℝ) := sum_le_sum fun a _ => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hw a) 2
      _ = _ := by simp [T,ZMod.card_units_eq_totient]
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    simpa only [Nat.card_eq_fintype_card] using DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (DirichletCharacter ℂ q)) (fun _ => (1:ℝ)) (fun χ => ‖coeff w χ‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hcard,energy] at hcs
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hT) hT
  have hsq := Real.sq_sqrt hT
  have hz : 0≤T*Real.sqrt T := by positivity
  change _ ≤ T*Real.sqrt T
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hz).mp
  rw [mul_pow,hsq]
  dsimp only [T] at *
  nlinarith only [hcs,hb]

end ChenUnitParseval
#print axioms ChenUnitParseval.coefficient_L1
