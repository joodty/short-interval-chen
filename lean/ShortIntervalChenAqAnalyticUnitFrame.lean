/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticUnitHits

/-! A frame describes the integer sites retained after one dispersion square.
The two endpoints may depend on every variable. Arbitrary subsets are allowed.
Only the maximum length L along the fixed progression is charged. -/
namespace ChenAqUnit
open Finset Real ChenAqAnalytic
open scoped Classical
set_option maxHeartbeats 1700000

structure Frame where
  J : ℕ → Finset ℕ
  B : ℕ → ℕ
  a : ℕ → ℕ
  c : ℕ → ℕ

def Frame.fits (x : Frame) (N K k t L : ℕ) : Prop :=
  ∀ i∈Ioc 0 K, x.J i ⊆ Ioc (x.B i) (x.B i+L) ∧
      ∀ j∈x.J i, (x.a i+t*i)*(x.c i+k*j) ≤ N

noncomputable def Frame.mass (x : Frame) (N K k t m s : ℕ) : ℝ :=
  ∑ i∈Ioc 0 K, ∑ j∈x.J i, |row N m (x.a i*(x.c i+k*j)) *
    row N s ((x.a i+t*i)*(x.c i+k*j))|

variable {N K k t L m s : ℕ}

lemma pad (L : ℕ) (hm : 0 < m) (hs : 0 < s) :
    ∃ q : ℕ, 0<q ∧ m∣q ∧ s∣q ∧ L≤q ∧ q≤L+Nat.lcm m s := by
  let u := Nat.lcm m s
  have hum : m∣u := Nat.dvd_lcm_left _ _
  have hus : s∣u := Nat.dvd_lcm_right _ _
  have hu : 0<u := Nat.pos_of_dvd_of_pos (Nat.lcm_dvd (dvd_mul_right m s) (dvd_mul_left s m))
    (Nat.mul_pos hm hs)
  refine ⟨u*(L/u+1),by positivity,dvd_mul_of_dvd_left hum _,dvd_mul_of_dvd_left hus _,?_,?_⟩
  · rw [mul_add,mul_one]
    have h := Nat.div_add_mod L u
    have h' := Nat.mod_lt L hu
    omega
  · rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le L u) _

lemma Frame.count (hm : 0 < m) (hs : 0 < s)
    (hN : N.Coprime (m*s)) (hk : k.Coprime (m*s)) (ht : t.Coprime (Nat.gcd m s))
    (x : Frame) (hx : x.fits N K k t L) {d e : ℕ} (hd : d∣m) (he : e∣s) :
    (∑ i∈Ioc 0 K, ∑ j∈x.J i, atom N d (x.a i*(x.c i+k*j))*
      atom N e ((x.a i+t*i)*(x.c i+k*j))) ≤ ((L:ℝ)+Nat.lcm m s)*K := by
  obtain ⟨q,hq,hmq,hsq,hl,hu⟩ := pad L hm hs
  have ht' := ht.coprime_dvd_right (Nat.dvd_gcd
    ((Nat.gcd_dvd_left d e).trans hd) ((Nat.gcd_dvd_right d e).trans he))
  have hsub : ∀ i∈Ioc 0 K, x.J i ⊆ Ioc (x.B i) (x.B i+q) := fun i hi =>
    (hx i hi).1.trans (Ioc_subset_Ioc_right (Nat.add_le_add_left hl _))
  apply (shift_count hq (hd.trans hmq) (he.trans hsq)
    (hN.coprime_dvd_right (Nat.mul_dvd_mul hd he)) (hk.coprime_dvd_right (Nat.mul_dvd_mul hd he))
    ht' x.J x.a x.c x.B hsub).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (Nat.cast_nonneg _)

theorem Frame.pair (hm : 0 < m) (hs : 0 < s)
    (hN : N.Coprime (m*s)) (hk : k.Coprime (m*s)) (ht : t.Coprime (Nat.gcd m s))
    (x : Frame) (hx : x.fits N K k t L) :
    ((m.totient:ℝ)*s.totient)*x.mass N K k t m s ≤ 4*((L:ℝ)+Nat.lcm m s)*K := by
  have hb {d e : ℕ} (hd : d∣m) (he : e∣s) := x.count hm hs hN hk ht hx hd he
  calc
    _ ≤ ∑ i∈Ioc 0 K, ∑ j∈x.J i,
      (atom N m (x.a i*(x.c i+k*j)) + atom N 1 (x.a i*(x.c i+k*j))) *
      (atom N s ((x.a i+t*i)*(x.c i+k*j)) + atom N 1 ((x.a i+t*i)*(x.c i+k*j))) := by
        rw [Frame.mass,mul_sum]
        apply sum_le_sum
        intro i hi
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        have hy := (hx i hi).2 j hj
        have hz := (Nat.mul_le_mul_right (x.c i+k*j) (Nat.le_add_right (x.a i) (t*i))).trans hy
        rw [abs_mul,mul_mul_mul_comm]
        exact mul_le_mul (atom_support hm hz) (atom_support hs hy) (by positivity)
          (add_nonneg (atom_nn ..) (atom_nn ..))
    _ ≤ _ := by
      simp only [show ∀ a b c d : ℝ, (a+b)*(c+d)=a*c+a*d+(b*c+b*d) by intros;ring, sum_add_distrib]
      apply (add_le_add (add_le_add (hb (dvd_refl m) (dvd_refl s))
          (hb (dvd_refl m) (one_dvd s)))
        (add_le_add (hb (one_dvd m) (dvd_refl s)) (hb (one_dvd m) (one_dvd s)))).trans_eq
      ring

#print axioms Frame.pair
end ChenAqUnit
