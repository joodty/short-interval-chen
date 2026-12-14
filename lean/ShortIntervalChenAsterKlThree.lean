/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterUnitary

/-! Exact untwisted autocorrelation of the centered rank-three local
kernel. All inverses in the summation are on the unit group. -/
namespace ChenAster.Local
open Finset
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ}

def seed (ψ : AddChar (ZMod p) ℂ) (z : (ZMod p)ˣ) :=
  ψ z.val + 1 / ((p:ℂ)-1)

def center3 (ψ : AddChar (ZMod p) ℂ) (t : (ZMod p)ˣ) :=
  kl3 ψ t + 1 / ((p:ℂ)-1)

lemma seed_sum (hne : ψ ≠ 1) : ∑ z, seed ψ z = 0 := by
  have hp := Fact.out (p := p.Prime)
  have hc : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  simp only [seed,sum_add_distrib,punctured hne,sum_const,card_univ,
    ZMod.card_units_eq_totient,Nat.totient_prime hp,nsmul_eq_mul,
    Nat.cast_sub hp.one_le,Nat.cast_one,one_div,mul_inv_cancel₀ hc,neg_add_cancel]

lemma seed_corr (hne : ψ ≠ 1) (a b : (ZMod p)ˣ) :
    corr (seed ψ) a b = (if a=b then (p:ℂ) else 0) - p/((p:ℂ)-1) := by
  have hp := Fact.out (p := p.Prime)
  have hc : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  simp only [corr,seed,Units.val_mul,map_add,map_div₀,map_one,map_sub,map_natCast,
    add_mul,mul_add,sum_add_distrib,unit_orth hne,←sum_mul,←mul_sum,←map_sum,
    punctured_mul hne,sum_const,card_univ,ZMod.card_units_eq_totient,
    Nat.totient_prime hp,nsmul_eq_mul,Nat.cast_sub hp.one_le,Nat.cast_one,map_neg]
  field_simp
  ring

lemma step_twice (hne : ψ ≠ 1) : step ψ (step ψ (seed ψ)) = center3 ψ := by
  funext t
  have he (u v : (ZMod p)ˣ) : t/u/v=t/(u*v) := by simp [div_eq_mul_inv,mul_comm,mul_assoc]
  simp only [step,seed,center3,kl3,mul_sum,mul_add,sum_add_distrib,he,AddChar.map_add_eq_mul]
  have hh : (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, ψ u.val * (ψ v.val * (1/((p:ℂ)-1)))) =
      1/((p:ℂ)-1) := by
    simp only [←mul_sum,←sum_mul,punctured hne]
    ring
  rw [hh]
  simp only [mul_assoc]

theorem center3_corr (hne : ψ ≠ 1) (a b : (ZMod p)ˣ) :
    corr (center3 ψ) a b =
      (p:ℂ)^2*((if a=b then (p:ℂ) else 0)-p/((p:ℂ)-1)) := by
  rw [←step_twice hne,correlation_step hne _ (step_zero _ (seed_sum hne)),
    correlation_step hne _ (seed_sum hne),seed_corr hne]
  ring

#print axioms seed_corr
#print axioms step_twice
#print axioms center3_corr
end
end ChenAster.Local
