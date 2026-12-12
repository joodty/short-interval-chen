/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenOrbitAbelCRTHalf

namespace ChenOrbit
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 1200000

open ChenAqUnit ChenAqUnit.Crt ChenOrbitAbel.CRT

lemma row_transport {r N d x u : ℕ} [NeZero r] (hd : d.Coprime r)
    (hx : x*d≤N) (hu : Nat.ModEq r u x) :
    (row N r (x*d):ℂ) = signal (target N d r:ZMod r) u := by
  have h : (u:ZMod r)=(x:ZMod r) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hu
  rw [h,Nat.mul_comm x d,row_phase (NeZero.pos r) hd (by rwa [Nat.mul_comm]),signal_nat]

theorem translated_at {N m d r s h a J : ℕ} (hr : 0<r) (hs : 0< s)
    (hnr : N.Coprime r) (hns : N.Coprime s) (hrs : r.Coprime s)
    (hm : m.Coprime (r*s))
    (hx : ∀ x∈range J,(a+m*x)*d≤N) (hy : ∀ x∈range J,(a+m*x+h)*d≤N) :
    ∃ z : ℕ, Nat.ModEq r z a ∧ Nat.ModEq s z (a+h) ∧
      (∑ x∈range J, row N r ((a+m*x)*d)*row N s ((a+m*x+h)*d)) =
        exactPhase N d d r s z m J := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  obtain ⟨z,hz₁,hz₂⟩ := Nat.chineseRemainder hrs a (a+h)
  refine ⟨z,hz₁,hz₂,?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,exact_signal hrs hm]
  by_cases hc : d.Coprime r ∧ d.Coprime s
  · rw [ite_eq_left hc,total]
    apply sum_congr rfl
    intro x hj
    have hz := hz₂.add_right (m*x)
    rw [add_right_comm a] at hz
    rw [Complex.ofReal_mul,row_transport hc.1 (hx x hj) (hz₁.add_right (m*x)),
      row_transport hc.2 (hy x hj) hz]
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro x hj
    rcases not_and_or.mp hc with hu|hu
    · have he := row_empty hnr hu (by rw [Nat.mul_comm]; exact hx x hj : d*(a+m*x)≤N)
      rw [Nat.mul_comm] at he
      rw [he,zero_mul,Complex.ofReal_zero]
    · have he := row_empty hns hu (by rw [Nat.mul_comm]; exact hy x hj : d*(a+m*x+h)≤N)
      rw [Nat.mul_comm] at he
      rw [he,mul_zero,Complex.ofReal_zero]

theorem translated {N m d r s h a J : ℕ} (hr : 0<r) (hs : 0< s)
    (hnr : N.Coprime r) (hns : N.Coprime s) (hrs : r.Coprime s)
    (hm : m.Coprime (r*s))
    (hx : ∀ x∈range J,(a+m*x)*d≤N) (hy : ∀ x∈range J,(a+m*x+m*h)*d≤N) :
    ∃ z : ℕ, Nat.ModEq r z a ∧ Nat.ModEq s z (a+m*h) ∧
      (∑ x∈range J, row N r ((a+m*x)*d)*row N s ((a+m*x+m*h)*d)) =
        exactPhase N d d r s z m J :=
  translated_at (h:=m*h) hr hs hnr hns hrs hm hx hy

#print axioms translated_at
#print axioms translated
end ChenOrbit
