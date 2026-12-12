/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitBase

/-! Uniform fibers of reduction of unit groups. -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 620000

lemma fibers {U V : Type} [Group U] [Group V] [Fintype U] [Fintype V] [DecidableEq V]
    (f : U →* V) (hf : Function.Surjective f) (a : V) :
    (Fintype.card V:ℝ)*(∑ x : U, if f x=a then (1:ℝ) else 0) = (Fintype.card U:ℝ) := by
  have h (b : V) : (∑ x : U, if f x=a then (1:ℝ) else 0) =
      ∑ x : U, if f x=b then (1:ℝ) else 0 := by
    obtain ⟨y,hy⟩ := hf (b*a⁻¹)
    have hy' : f y*a=b := by rw [hy,mul_assoc,inv_mul_cancel,mul_one]
    apply Fintype.sum_equiv (Equiv.mulLeft y)
    intro x
    change (if f x=a then (1:ℝ) else 0) = if f (y*x)=b then (1:ℝ) else 0
    rw [map_mul,←hy']
    simp only [mul_right_inj]
  calc
    _ = ∑ _b : V, ∑ x : U, if f x=a then (1:ℝ) else 0 := by simp
    _ = ∑ b : V, ∑ x : U, if f x=b then (1:ℝ) else 0 := sum_congr rfl (fun b _ => h b)
    _ = _ := by rw [sum_comm];simp

noncomputable def indicator {m q : ℕ} (hm : m∣q) (a : (ZMod m)ˣ) (x : (ZMod q)ˣ) : ℝ :=
  if ZMod.unitsMap hm x = a then 1 else 0

theorem reduced {m q : ℕ} [NeZero m] [NeZero q] (hm : m∣q) (a : (ZMod m)ˣ) :
    (m.totient:ℝ) * (∑ x : (ZMod q)ˣ, indicator hm a x) = (q.totient:ℝ) := by
  have h := fibers _ (ZMod.unitsMap_surjective hm) a
  rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at h
  exact h

lemma cardinal {m s : ℕ} (hm : 0 < m) (_hs : 0 < s) :
    (Nat.gcd m s).totient * (Nat.lcm m s).totient = m.totient*s.totient := by
  have h : Nat.gcd m s ∣ Nat.lcm m s :=
    (Nat.gcd_dvd_left m s).trans (Nat.dvd_lcm_left _ _)
  have h₁ := Nat.totient_mul_of_dvd h
  rw [Nat.gcd_mul_lcm] at h₁
  have h₂ := Nat.totient_gcd_mul_totient_mul m s
  rw [h₁,mul_comm (Nat.gcd m s) (Nat.lcm m s).totient,←mul_assoc] at h₂
  exact Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left s hm) h₂

#print axioms reduced
#print axioms cardinal
end ChenAqUnit.Crt
