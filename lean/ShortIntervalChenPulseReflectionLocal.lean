/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterLocal

/-!
Exact product of two centered local masks in the first Poisson transform.
The Ramanujan term is retained, also at the trivial additive character.
-/
namespace ChenPulse.ReflectionLocal
open Finset ChenAster.Local
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 600000
noncomputable section

lemma linear (N n : (ZMod p)ˣ) (f : (ZMod p)ˣ → ℂ) :
    (∑ x : (ZMod p)ˣ, mask N (n*x)*f x) =
    f (N/n) - (1/((p:ℂ)-1)) * ∑ x : (ZMod p)ˣ, f x := by
  simp only [mask,product_iff,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,← mul_sum]

lemma centered (N u v : (ZMod p)ˣ) (f : (ZMod p)ˣ → ℂ) :
    (∑ x : (ZMod p)ˣ, mask N (u*x) * (mask N (v*x)*f x)) =
    ((if u=v then (1:ℂ) else 0) - 1/((p:ℂ)-1))*f (N/u)
    - (1/((p:ℂ)-1))*f (N/v)
    + (1/((p:ℂ)-1))^2 * ∑ x : (ZMod p)ˣ, f x := by
  have hit : v * (N/u) = N ↔ u = v := by
    rw [product_iff]
    simp only [div_eq_mul_inv, mul_right_inj, inv_inj]
  rw [linear,linear]
  unfold mask
  rw [if_congr hit rfl rfl]
  ring

lemma ramanujan (ψ : AddChar (ZMod p) ℂ) :
    (∑ x : (ZMod p)ˣ, ψ x.val) = if ψ=1 then (p:ℂ)-1 else -1 := by
  by_cases h : ψ=1
  · have hp := Fact.out (p := p.Prime)
    rw [ite_eq_left h,h]
    simp [ZMod.card_units_eq_totient,Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  · rw [ite_eq_right h]
    exact punctured h

/-- Formula K3 on units. Here the frequency has already been incorporated in ψ. -/
theorem shared (N u v : (ZMod p)ˣ) (ψ : AddChar (ZMod p) ℂ) :
    (∑ x : (ZMod p)ˣ, mask N (u*x) * (mask N (v*x)*ψ x.val)) =
    ((if u=v then (1:ℂ) else 0) - 1/((p:ℂ)-1))*ψ (N/u).val
    - (1/((p:ℂ)-1))*ψ (N/v).val
    + (1/((p:ℂ)-1))^2 * (if ψ=1 then (p:ℂ)-1 else -1) := by
  rw [centered,ramanujan]

#print axioms shared
end
end ChenPulse.ReflectionLocal
