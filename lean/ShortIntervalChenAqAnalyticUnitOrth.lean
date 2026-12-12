/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitLift
import ShortIntervalChenAqAnalyticUnitHigh

namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 620000

lemma common_div {e m s : ℕ} (he : e∣m) (hg : Nat.gcd m s∣e) :
    Nat.gcd e s = Nat.gcd m s :=
  Nat.dvd_antisymm (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans he) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd hg (Nat.gcd_dvd_right _ _))

noncomputable def slice {m q e : ℕ} (hm : m∣q) (he : e∣m)
    (a : (ZMod m)ˣ) (b : (ZMod e)ˣ) (x : (ZMod q)ˣ) : ℝ :=
  center hm a x - (e.totient:ℝ)/m.totient * center (he.trans hm) b x

lemma subtract {A B C U V W : ℝ} (hu : 0 < U) (hv : 0 < V)
    (ha : U*V*A=C) (hb : W*V*B=C) : A-W/U*B=0 := by
  apply sub_eq_zero.mpr
  rw [div_mul_eq_mul_div,eq_div_iff hu.ne']
  exact mul_right_cancel₀ hv.ne' (by linarith only [ha,hb])

theorem orth {m s q e p t N : ℕ} [NeZero m] [NeZero s] [NeZero q] (hm : m∣q) (hs : s∣q)
    (he : e∣m) (hg : Nat.gcd m s∣e)
    (hp : p.Coprime m) (ht : t.Coprime s) (hN : N.Coprime m) (hN' : N.Coprime s) :
    (∑ x : (ZMod q)ˣ,
      slice hm he (root hp hN) (root (hp.coprime_dvd_right he) (hN.coprime_dvd_right he)) x *
      center hs (root ht hN') x) = 0 := by
  let _ : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (NeZero.pos m)).ne'⟩
  have h₁ := project_root hm hs hp ht hN hN'
  have h₂ := project_root (he.trans hm) hs (hp.coprime_dvd_right he) ht (hN.coprime_dvd_right he) hN'
  rw [common_div he hg] at h₂
  have hu : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hv : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos s)
  unfold slice
  simp_rw [sub_mul,mul_assoc ((e.totient:ℝ)/m.totient)]
  rw [sum_sub_distrib,←mul_sum]
  exact subtract hu hv h₁ h₂

#print axioms orth
end ChenAqUnit.Crt
