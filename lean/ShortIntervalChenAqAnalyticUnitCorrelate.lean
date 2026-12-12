/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitCRT

/-! Pair correlations on the group of units modulo lcm(m,s). -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 650000

variable {m s : ℕ} [NeZero m] [NeZero s] [NeZero (Nat.lcm m s)]

theorem joint (a : (ZMod m)ˣ) (b : (ZMod s)ˣ) :
    (∑ x : (ZMod (Nat.lcm m s))ˣ, indicator (Nat.dvd_lcm_left m s) a x *
      indicator (Nat.dvd_lcm_right m s) b x) =
      if Nat.ModEq (Nat.gcd m s) (repr a) (repr b) then 1 else 0 := by
  have he (x : (ZMod (Nat.lcm m s))ˣ)
      (h : ¬(ZMod.unitsMap (Nat.dvd_lcm_left m s) x=a ∧ ZMod.unitsMap (Nat.dvd_lcm_right m s) x=b)) :
      indicator (Nat.dvd_lcm_left m s) a x * indicator (Nat.dvd_lcm_right m s) b x = 0 := by
    unfold indicator
    by_cases hx : ZMod.unitsMap (Nat.dvd_lcm_left m s) x=a
    · rw [ite_eq_right (show ¬ZMod.unitsMap (Nat.dvd_lcm_right m s) x=b from fun h' => h ⟨hx,h'⟩),mul_zero]
    · rw [ite_eq_right hx,zero_mul]
  split
  · rename_i h
    obtain ⟨x,hx⟩ := combined a b h
    rw [sum_eq_single x]
    · simp [indicator,hx.1,hx.2]
    · intro y _ hy
      exact he y (fun h' => hy (alone a b y x h' hx))
    · simp
  · rename_i h
    apply sum_eq_zero
    intro x _
    apply he
    intro hx
    exact h ((((mapped _ _ _).mp hx.1).of_dvd (Nat.gcd_dvd_left m s)).symm.trans
      (((mapped _ _ _).mp hx.2).of_dvd (Nat.gcd_dvd_right m s)))

noncomputable def center {q m : ℕ} (hm : m∣q) (a : (ZMod m)ˣ) (x : (ZMod q)ˣ) :=
  indicator hm a x - 1/(m.totient:ℝ)

lemma algebra {U V Q G A B : ℝ} (hu : 0 < U) (hv : 0 < V) (hg : 0 < G)
    (ha : U*A=Q) (hb : V*B=Q) (hq : G*Q=U*V) (C : ℝ) :
    C - A*(1/V) - (1/U)*(B-Q*(1/V)) = C-1/G := by
  have hu' : A=Q/U := (eq_div_iff hu.ne').mpr (by linarith)
  have hv' : B=Q/V := (eq_div_iff hv.ne').mpr (by linarith)
  rw [hu',hv']
  field_simp
  nlinarith only [hq]

theorem correlate (a : (ZMod m)ˣ) (b : (ZMod s)ˣ) :
    (∑ x : (ZMod (Nat.lcm m s))ˣ,
      center (Nat.dvd_lcm_left m s) a x * center (Nat.dvd_lcm_right m s) b x) =
      (if Nat.ModEq (Nat.gcd m s) (repr a) (repr b) then 1 else 0) -
        1/((Nat.gcd m s).totient:ℝ) := by
  have hm := NeZero.pos m
  have hs := NeZero.pos s
  have h₁ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have h₂ : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  have h₃ : (0:ℝ)<(Nat.gcd m s).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left s hm)
  have hq : ((Nat.gcd m s).totient:ℝ)*(Nat.lcm m s).totient = (m.totient:ℝ)*s.totient := by
    exact_mod_cast cardinal hm hs
  unfold center
  simp_rw [sub_mul]
  rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    ZMod.card_units_eq_totient]
  simp_rw [mul_sub (indicator (Nat.dvd_lcm_left m s) a _) ]
  rw [sum_sub_distrib,←sum_mul,joint]
  exact algebra h₁ h₂ h₃ (reduced (Nat.dvd_lcm_left m s) a)
    (reduced (Nat.dvd_lcm_right m s) b) hq _

#print axioms joint
#print axioms correlate
end ChenAqUnit.Crt
