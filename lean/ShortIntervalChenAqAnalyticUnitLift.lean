/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitCorrelate
import ShortIntervalChenAqAnalyticUnitRoot

/-! Uniform push-forward from a multiple of the common period. -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 600000

lemma push {d q : ℕ} [NeZero d] [NeZero q] (hd : d∣q) (F : (ZMod d)ˣ→ℝ) :
    (d.totient:ℝ)*(∑ x : (ZMod q)ˣ, F (ZMod.unitsMap hd x)) =
      (q.totient:ℝ)*(∑ y : (ZMod d)ˣ, F y) := by
  have he (x : (ZMod q)ˣ) :
      F (ZMod.unitsMap hd x) = ∑ y : (ZMod d)ˣ, indicator hd y x*F y := by
    simp [indicator]
  simp_rw [he]
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [←sum_mul,←mul_assoc,reduced]

lemma project {m s q : ℕ} [NeZero m] [NeZero s] [NeZero q] (hm : m∣q) (hs : s∣q)
    (a : (ZMod m)ˣ) (b : (ZMod s)ˣ) :
    ((Nat.lcm m s).totient:ℝ)*
      (∑ x : (ZMod q)ˣ, center hm a x * center hs b x) =
    (q.totient:ℝ)*((if Nat.ModEq (Nat.gcd m s) (repr a) (repr b) then 1 else 0) -
        1/((Nat.gcd m s).totient:ℝ)) := by
  let _ : NeZero (Nat.lcm m s) := ⟨(Nat.lcm_pos (NeZero.pos m) (NeZero.pos s)).ne'⟩
  have hd := Nat.lcm_dvd hm hs
  have h := push hd (fun x =>
    center (Nat.dvd_lcm_left m s) a x * center (Nat.dvd_lcm_right m s) b x)
  rw [correlate] at h
  apply Eq.trans _ h
  apply congrArg (fun z : ℝ => (↑(Nat.lcm m s).totient:ℝ)*z)
  apply sum_congr rfl
  intro x _
  have h₁ (i : ℕ) (hi : i∣Nat.lcm m s) (u : (ZMod i)ˣ) :
      center hi u (ZMod.unitsMap hd x) = center (hi.trans hd) u x := by
    have ht := DFunLike.congr_fun (ZMod.unitsMap_comp hi hd) x
    rw [MonoidHom.comp_apply] at ht
    unfold center indicator
    rw [ht]
  rw [h₁,h₁]

lemma project_root {m s q p t N : ℕ} [NeZero m] [NeZero s] [NeZero q] (hm : m∣q) (hs : s∣q)
    (hp : p.Coprime m) (ht : t.Coprime s) (hN : N.Coprime m) (hN' : N.Coprime s) :
    (m.totient:ℝ)*s.totient*
      (∑ x : (ZMod q)ˣ, center hm (root hp hN) x * center hs (root ht hN') x) =
    ((Nat.gcd m s).totient:ℝ)*q.totient*
      ((if Nat.ModEq (Nat.gcd m s) p t then 1 else 0) - 1/((Nat.gcd m s).totient:ℝ)) := by
  have h := project hm hs (root hp hN) (root ht hN')
  simp only [compatible hp ht hN hN'] at h
  have hc : (m.totient:ℝ)*s.totient = ((Nat.gcd m s).totient:ℝ)*(Nat.lcm m s).totient :=
    by exact_mod_cast (cardinal (NeZero.pos m) (NeZero.pos s)).symm
  rw [hc,mul_assoc,h,mul_assoc]

#print axioms project_root
end ChenAqUnit.Crt
