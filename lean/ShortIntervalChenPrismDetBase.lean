/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Count row collisions after switching the order of summation.
The numerator is integral; only the denominators must be units.
The diagonal is retained separately and counted exactly. -/
namespace ChenPrism
open Finset
open scoped Classical
set_option maxHeartbeats 690000

def det (x y : ℤ × ℕ) : ℤ := x.1*(y.2:ℤ)-y.1*(x.2:ℤ)

noncomputable def residue (k : ℕ) (x : ℤ × ℕ) : ZMod k :=
  (x.1:ZMod k)*(x.2:ZMod k)⁻¹

variable {x y : ℤ × ℕ} {k T : ℕ} {X : Finset (ℤ × ℕ)} {J : Finset ℕ}

lemma residue_mul (hx : k.Coprime x.2) :
    residue k x * (x.2:ZMod k) = (x.1:ZMod k) := by
  rw [residue,mul_assoc,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hx.symm),
    mul_one]

theorem residue_eq_iff (hx : k.Coprime x.2) (hy : k.Coprime y.2) :
    residue k x = residue k y ↔ (k:ℤ) ∣ det x y := by
  have ux := (ZMod.isUnit_iff_coprime x.2 k).mpr hx.symm
  have uy := (ZMod.isUnit_iff_coprime y.2 k).mpr hy.symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,det,Int.cast_sub,Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,sub_eq_zero]
  calc
    _ ↔ residue k x*((x.2:ZMod k)*y.2) = residue k y*((x.2:ZMod k)*y.2) :=
      (ux.mul uy).mul_left_inj.symm
    _ ↔ _ := by
      rw [←mul_assoc,residue_mul hx,mul_comm (x.2:ZMod k) (y.2:ZMod k),
        ←mul_assoc,residue_mul hy]

theorem residue_eq_natAbs (hx : k.Coprime x.2) (hy : k.Coprime y.2) :
    residue k x = residue k y ↔ k ∣ (det x y).natAbs := by
  rw [residue_eq_iff hx hy,Int.natCast_dvd]

lemma collision_swap (J : Finset ℕ) (X : Finset (ℤ × ℕ)) :
    (∑ k∈J, ∑ x∈X, (X.filter (fun y => residue k y = residue k x)).card) =
      ∑ x∈X, ∑ y∈X, (J.filter (fun k => residue k x = residue k y)).card := by
  have he (k : ℕ) (x : ℤ × ℕ) :
      (X.filter (fun y => residue k y = residue k x)).card =
        ∑ y∈X, if residue k x = residue k y then (1:ℕ) else 0 := by
    rw [sum_boole]
    exact congrArg Finset.card (filter_congr (fun _ _ => eq_comm))
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_boole,Nat.cast_id]

theorem collision_bound_of_pairs
    (hp : ∀ x∈X, ∀ y∈X, x ≠ y →
      (J.filter (fun k => residue k x = residue k y)).card ≤ T) :
    (∑ k∈J, ∑ x∈X, (X.filter (fun y => residue k y = residue k x)).card) ≤
      J.card*X.card + T*X.card*(X.card-1) := by
  rw [collision_swap]
  calc
    _ ≤ ∑ _∈X, (J.card+(X.card-1)*T) := by
      apply sum_le_sum
      intro x hx
      rw [←add_sum_erase _ _ hx]
      apply Nat.add_le_add (card_filter_le ..)
      have h (y : ℤ × ℕ) (hy : y∈X.erase x) :=
        hp x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
      apply (sum_le_sum h).trans
      rw [sum_const,smul_eq_mul,card_erase_of_mem hx]
    _ = _ := by
      rw [sum_const,smul_eq_mul]
      ring

#print axioms residue_eq_iff
#print axioms residue_eq_natAbs
#print axioms collision_swap
#print axioms collision_bound_of_pairs
end ChenPrism
