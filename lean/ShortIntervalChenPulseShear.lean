/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenNovaRect
open Finset
open scoped Classical

lemma tau_mul (x y : ℕ) :
    (x*y).divisors.card ≤ x.divisors.card*y.divisors.card := by
  have hu : (x*y).divisors ⊆ (x.divisors ×ˢ y.divisors).image (fun z => z.1*z.2) := by
    intro d hd
    obtain ⟨ha,hb⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul hb⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hb⟩⟩,rfl⟩
  exact (card_le_card hu).trans (card_image_le.trans_eq (card_product ..))

#print axioms tau_mul
end ChenNovaRect

/-!
Submodularity of the logarithm of the divisor count on products.
No coprimality is imposed, not even between adjacent factors.
-/
namespace ChenPulse
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

def tau (n : ℕ) := n.divisors.card

lemma tau_pos {n : ℕ} (h : 0 < n) : 1 ≤ tau n :=
  card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩

lemma extend_prod {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : m∣n) :
    tau m = ∏ p∈n.primeFactors,(m.factorization p + 1) := by
  rw [tau,Nat.card_divisors hm.ne']
  apply prod_subset (Nat.primeFactors_mono hd hn.ne')
  intro p _ hp
  rw [←Nat.support_factorization] at hp
  simp [Finsupp.notMem_support_iff.mp hp]

lemma diminishing {x y z : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    tau (x*y*z) * tau y ≤ tau (x*y)*tau (y*z) := by
  have ht : 0<x*y*z := by positivity
  rw [extend_prod ht ht (dvd_refl _), extend_prod hy ht ((dvd_mul_left y x).trans
      (dvd_mul_right (x*y) z)), extend_prod (Nat.mul_pos hx hy) ht (dvd_mul_right _ _),
      extend_prod (Nat.mul_pos hy hz) ht (by rw [mul_assoc];exact dvd_mul_left _ _),
      ←prod_mul_distrib,←prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p _
  simp only [Nat.factorization_mul (Nat.mul_pos hx hy).ne' hz.ne',
    Nat.factorization_mul hx.ne' hy.ne',Nat.factorization_mul hy.ne' hz.ne',Finsupp.add_apply]
  nlinarith only [Nat.zero_le (x.factorization p*z.factorization p)]

theorem fourth {a b c d : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    tau (a*b*c*d)^3 ≤ tau (a*b*c)*tau (a*b*d)*tau (a*c*d)*tau (b*c*d) := by
  have h1 := diminishing hc (Nat.mul_pos ha hb) hd
  rw [mul_comm c (a*b)] at h1
  have h2 := diminishing hb ha (Nat.mul_pos hc hd)
  rw [mul_comm b a,←mul_assoc (a*b),←mul_assoc a] at h2
  have h3 : tau (a*b*c*d) ≤ tau a*tau (b*c*d) := by
    rw [mul_assoc a b c,mul_assoc a (b*c)]
    exact ChenNovaRect.tau_mul _ _
  calc
    _ ≤ tau (a*b*c*d)^2 * (tau a*tau (b*c*d)) := by
      rw [pow_succ];exact Nat.mul_le_mul_left _ h3
    _ = tau (a*b*c*d)*(tau (a*b*c*d)*tau a)*tau (b*c*d) := by ring
    _ ≤ tau (a*b*c*d)*(tau (a*b)*tau (a*c*d))*tau (b*c*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = tau (a*b*c*d)*tau (a*b)*tau (a*c*d)*tau (b*c*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

#print axioms diminishing
#print axioms fourth
end ChenPulse
