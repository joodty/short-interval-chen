/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitOrth
import ShortIntervalChenAqAnalyticUnitZero

/-! Complete-period cancellation after conditioning on a divisor which
contains the common part of two moduli. -/
namespace ChenAqUnit.Crt
open Finset
open scoped Classical
set_option maxHeartbeats 740000

variable {m s e d N p t k c B q i : ℕ}

lemma high_vanish (hN : N.Coprime m) (hi : ¬i.Coprime m) (he : p*i ≤ N) :
    high N m e (p*i) = 0 := by
  have h : ¬(p*i).Coprime m := fun z => hi (Nat.coprime_mul_iff_left.mp z).2
  rw [high,ite_eq_right h,vanish hN hi he,sub_zero]

lemma high_unit [NeZero m] [NeZero q] (hm : m∣q) (he : e∣m)
    (hp : p.Coprime m) (hN : N.Coprime m) (hi : i.Coprime q) (hle : p*i ≤ N) :
    high N m e (p*i) = slice hm he (root hp hN)
      (root (hp.coprime_dvd_right he) (hN.coprime_dvd_right he)) (ZMod.unitOfCoprime i hi) := by
  let _ : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (NeZero.pos m)).ne'⟩
  rw [high,ite_eq_left (hp.mul_left (hi.coprime_dvd_right hm)),row_unit hm hp hN hi hle,
    row_unit (he.trans hm) (hp.coprime_dvd_right he) (hN.coprime_dvd_right he) hi hle]
  rfl

lemma orth_both [NeZero m] [NeZero s] [NeZero q] (hm : m∣q) (hs : s∣q)
    (he : e∣m) (hd : d∣s) (hg : Nat.gcd m s∣e)
    (hp : p.Coprime m) (ht : t.Coprime s) (hN : N.Coprime m) (hN' : N.Coprime s) :
    (∑ x : (ZMod q)ˣ,
      slice hm he (root hp hN) (root (hp.coprime_dvd_right he) (hN.coprime_dvd_right he)) x *
      slice hs hd (root ht hN') (root (ht.coprime_dvd_right hd) (hN'.coprime_dvd_right hd)) x) = 0 := by
  let _ : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos s)).ne'⟩
  have hg' : Nat.gcd m d ∣ e :=
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hd)).trans hg
  let F := slice hm he (root hp hN) (root (hp.coprime_dvd_right he) (hN.coprime_dvd_right he))
  change (∑ x : (ZMod q)ˣ, F x * (center hs (root ht hN') x -
    (d.totient:ℝ)/s.totient * center (hd.trans hs)
      (root (ht.coprime_dvd_right hd) (hN'.coprime_dvd_right hd)) x)) = 0
  simp_rw [mul_sub,mul_left_comm (F _) ((d.totient:ℝ)/s.totient)]
  rw [sum_sub_distrib,←mul_sum]
  unfold F
  rw [orth hm hs he hg hp ht hN hN', orth hm (hd.trans hs) he hg' hp
    (ht.coprime_dvd_right hd) hN (hN'.coprime_dvd_right hd),mul_zero,sub_zero]

theorem high_cancel
    (hm : 0 < m) (hs : 0 < s) (he : e∣m) (hg : Nat.gcd m s∣e)
    (hp : p.Coprime m) (ht : t.Coprime s)
    (hN : N.Coprime m) (hN' : N.Coprime s) (hk : k.Coprime (Nat.lcm m s))
    (h₁ : p*(c+k*(B+Nat.lcm m s)) ≤ N)
    (h₂ : t*(c+k*(B+Nat.lcm m s)) ≤ N) :
    (∑ j∈Ioc B (B+Nat.lcm m s), high N m e (p*(c+k*j))*row N s (t*(c+k*j))) = 0 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  let _ : NeZero (Nat.lcm m s) := ⟨(Nat.lcm_pos hm hs).ne'⟩
  have hq : Nat.lcm m s ∣ m*s := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hz (j : ℕ) (hj : j∈Ioc B (B+Nat.lcm m s)) : p*(c+k*j) ≤ N ∧ t*(c+k*j) ≤ N := by
    have h := Nat.add_le_add_left (Nat.mul_le_mul_left k (mem_Ioc.mp hj).2) c
    exact ⟨(Nat.mul_le_mul_left p h).trans h₁,(Nat.mul_le_mul_left t h).trans h₂⟩
  apply Eq.trans _ (orth (Nat.dvd_lcm_left m s) (Nat.dvd_lcm_right m s) he hg hp ht hN hN')
  apply progression (B:=B) (c:=c) hk
  · intro j hj h
    obtain ⟨ha,hb⟩ := hz j hj
    by_cases hi : (c+k*j).Coprime m
    · have hi' : ¬(c+k*j).Coprime s := fun h' => h ((hi.mul_right h').coprime_dvd_right hq)
      rw [vanish hN' hi' hb,mul_zero]
    · rw [high_vanish hN hi ha,zero_mul]
  · intro j hj hi
    obtain ⟨ha,hb⟩ := hz j hj
    rw [high_unit (Nat.dvd_lcm_left m s) he hp hN hi ha,
      row_unit (Nat.dvd_lcm_right m s) ht hN' hi hb]
    rfl


theorem both_cancel (hd : d∣s)
    (hm : 0 < m) (hs : 0 < s) (he : e∣m) (hg : Nat.gcd m s∣e)
    (hp : p.Coprime m) (ht : t.Coprime s)
    (hN : N.Coprime m) (hN' : N.Coprime s) (hk : k.Coprime (Nat.lcm m s))
    (h₁ : p*(c+k*(B+Nat.lcm m s)) ≤ N)
    (h₂ : t*(c+k*(B+Nat.lcm m s)) ≤ N) :
    (∑ j∈Ioc B (B+Nat.lcm m s), high N m e (p*(c+k*j))*high N s d (t*(c+k*j))) = 0 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  let _ : NeZero (Nat.lcm m s) := ⟨(Nat.lcm_pos hm hs).ne'⟩
  have hq : Nat.lcm m s ∣ m*s := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hz (j : ℕ) (hj : j∈Ioc B (B+Nat.lcm m s)) : p*(c+k*j) ≤ N ∧ t*(c+k*j) ≤ N := by
    have h := Nat.add_le_add_left (Nat.mul_le_mul_left k (mem_Ioc.mp hj).2) c
    exact ⟨(Nat.mul_le_mul_left p h).trans h₁,(Nat.mul_le_mul_left t h).trans h₂⟩
  apply Eq.trans _ (orth_both (Nat.dvd_lcm_left m s) (Nat.dvd_lcm_right m s) he hd hg hp ht hN hN')
  apply progression (B:=B) (c:=c) hk
  · intro j hj h
    obtain ⟨ha,hb⟩ := hz j hj
    by_cases hi : (c+k*j).Coprime m
    · have hi' : ¬(c+k*j).Coprime s := fun h' => h ((hi.mul_right h').coprime_dvd_right hq)
      rw [high_vanish hN' hi' hb,mul_zero]
    · rw [high_vanish hN hi ha,zero_mul]
  · intro j hj hi
    obtain ⟨ha,hb⟩ := hz j hj
    rw [high_unit (Nat.dvd_lcm_left m s) he hp hN hi ha,
      high_unit (Nat.dvd_lcm_right m s) hd ht hN' hi hb]


#print axioms high_cancel
#print axioms both_cancel
end ChenAqUnit.Crt
