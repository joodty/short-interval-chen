/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenPulseRatio

/-! Full-period orthogonality and exclusion of all short periods.
These conclusions do not approximate an incomplete interval. -/
namespace ChenPulse.Conductor
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {ι : Type*} [DecidableEq ι]

lemma period_bound (J : Finset ι) (r a v : ι→ℕ) {ζ : ℂ}
    (hp : IsPrimitiveRoot ζ (∏ i∈J,r i))
    (hr : ∀ i∈J,0<r i) (ha : ∀ i∈J,Nat.Coprime (a i) (r i))
    {t : ℕ} (ht : 0<t) (hs : (ζ ^ slope J r a v)^t = 1) :
    (∏ i∈J,r i) ≤ loss J r v*t := by
  rw [←pow_mul,hp.pow_eq_one_iff_dvd] at hs
  have hh : 0<loss J r v :=
    prod_pos fun i hi => Nat.gcd_pos_of_pos_left _ (hr i hi)
  exact Nat.le_of_dvd (Nat.mul_pos hh ht) (period J r a v ha hs)

theorem complete (J : Finset ι) (r a v : ι→ℕ) {ζ : ℂ}
    (hp : IsPrimitiveRoot ζ (∏ i∈J,r i))
    (hr : ∀ i∈J,0<r i) (ha : ∀ i∈J,Nat.Coprime (a i) (r i))
    (he : loss J r v < ∏ i∈J,r i) :
    ∑ n∈range (∏ i∈J,r i),(ζ ^ slope J r a v)^n = 0 := by
  have hn : ζ ^ slope J r a v ≠ 1 := by
    intro hx
    have hm := period_bound J r a v hp hr ha (t:=1) (by decide) (by rw [hx,one_pow])
    rw [mul_one] at hm
    exact he.not_ge hm
  have hz : (ζ ^ slope J r a v)^(∏ i∈J,r i) = 1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hp.pow_eq_one,one_pow]
  apply (mul_eq_zero.mp (show (∑ n∈range (∏ i∈J,r i),(ζ ^ slope J r a v)^n)*
    (ζ ^ slope J r a v - 1) = 0 by rw [geom_sum_mul,hz,sub_self])).resolve_right
  exact sub_ne_zero.mpr hn

lemma four {L Y t : ℕ} (r a v : Fin 4→ℕ) {ζ : ℂ}
    (hp : IsPrimitiveRoot ζ (∏ i,r i))
    (hr : ∀ i,L<r i) (ha : ∀ i,Nat.Coprime (a i) (r i))
    (hy : loss univ r v ≤ Y)
    (ht : 0<t) (hs : (ζ ^ slope univ r a v)^t = 1) :
    (L+1)^4 ≤ Y*t := by
  have hm := period_bound univ r a v hp (fun i _ => Nat.zero_lt_of_lt (hr i))
    (fun i _ => ha i) ht hs
  have he : (∏ _ : Fin 4,(L+1)) ≤ ∏ i,r i := by
    exact prod_le_prod (fun i _ => hr i)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  exact (he.trans hm).trans (Nat.mul_le_mul_right _ hy)

#print axioms complete
#print axioms four
end ChenPulse.Conductor
