/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! The two simultaneous progression conditions in a dispersion square.
A common factor is charged only when it divides the difference between
the two multiplicative variables. -/
namespace ChenAqAnalytic
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

lemma cardinal_one_class {S : Finset ℕ} {B q l : ℕ} (hq : 0<q) (hl : l∣q)
    (hs : S⊆Ioc B (B+q)) (hi : ∀ i∈S, ∀ j∈S, Nat.ModEq l i j) :
    S.card ≤ q/l := by
  let f (i : ℕ) := (i-(B+1))/l
  have hp := Nat.pos_of_dvd_of_pos hl hq
  have hf : Set.InjOn f S := by
    intro i h₁ j h₂ h
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp (hs h₁)
    obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp (hs h₂)
    have hmod : (i-(B+1))%l = (j-(B+1))%l :=
      (hi i h₁ j h₂).sub_right (by omega) (by omega)
    change (i-(B+1))/l = (j-(B+1))/l at h
    have hu := Nat.mod_add_div (i-(B+1)) l
    rw [hmod,h,Nat.mod_add_div] at hu
    omega
  have ht : S.image f ⊆ range (q/l) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp (hs hi)
    refine mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr ?_)
    rw [Nat.div_mul_cancel hl]
    omega
  simpa only [card_image_of_injOn hf,card_range] using card_le_card ht

def common (r s a b : ℕ) := Nat.gcd (Nat.gcd r s) (Nat.dist a b)

lemma unit_hit {N m a d : ℕ} (hN : N.Coprime d) (h : Nat.ModEq d (a*m) N) :
    a.Coprime d ∧ m.Coprime d :=
  Nat.coprime_mul_iff_left.mp (h.gcd_eq.trans hN)

lemma shared_hit {N r s d e a b m : ℕ} (hN : N.Coprime r) (hd : d∣r) (he : e∣s)
    (ha : Nat.ModEq d (a*m) N) (hb : Nat.ModEq e (b*m) N) :
    Nat.gcd d e ∣ common r s a b := by
  have hd' := Nat.gcd_dvd_left d e
  have he' := Nat.gcd_dvd_right d e
  have hu := (unit_hit (hN.coprime_dvd_right hd) ha).2.coprime_dvd_right hd'
  have ht : Nat.ModEq (Nat.gcd d e) a b :=
    Nat.ModEq.cancel_right_of_coprime hu.symm ((ha.of_dvd hd').trans (hb.of_dvd he').symm)
  apply Nat.dvd_gcd (Nat.dvd_gcd (hd'.trans hd) (he'.trans he))
  rcases le_total a b with hab|hab
  · rw [Nat.dist_eq_sub_of_le hab]
    exact (Nat.modEq_iff_dvd' hab).mp ht
  · rw [Nat.dist_eq_sub_of_le_right hab]
    exact (Nat.modEq_iff_dvd' hab).mp ht.symm

lemma same_class {N a c k d i j : ℕ} (hN : N.Coprime d) (hk : k.Coprime d)
    (hi : Nat.ModEq d (a*(c+k*i)) N) (hj : Nat.ModEq d (a*(c+k*j)) N) :
    Nat.ModEq d i j := by
  have hu := (unit_hit hN hi).1
  exact Nat.ModEq.cancel_left_of_coprime hk.symm
    (Nat.ModEq.add_left_cancel' c
      (Nat.ModEq.cancel_left_of_coprime hu.symm (hi.trans hj.symm)))

noncomputable def hits (T : Finset ℕ) (N a b c k d e : ℕ) :=
  T.filter (fun i => Nat.ModEq d (a*(c+k*i)) N ∧ Nat.ModEq e (b*(c+k*i)) N)

theorem weighted_hits {N r s q B a b c k d e : ℕ} {T : Finset ℕ}
    (hq : 0<q) (hr : r∣q) (hs : s∣q) (hN : N.Coprime q) (hk : k.Coprime q)
    (ht : T ⊆ Ioc B (B+q)) (hd : d∣r) (he : e∣s) :
    (hits T N a b c k d e).card * (d*e) ≤ q * common r s a b := by
  let S := hits T N a b c k d e
  have hdq := hd.trans hr
  have heq := he.trans hs
  have hl := Nat.lcm_dvd hdq heq
  have hw : S.card ≤ q/(Nat.lcm d e) := by
    apply cardinal_one_class hq hl ((filter_subset _ _).trans ht)
    intro i hi j hj
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hj
    exact Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨same_class (hN.coprime_dvd_right hdq)
      (hk.coprime_dvd_right hdq) h₁ h₃,same_class (hN.coprime_dvd_right heq)
      (hk.coprime_dvd_right heq) h₂ h₄⟩
  by_cases hem : S.Nonempty
  · obtain ⟨j,hj⟩ := hem
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
    have hdiv := shared_hit (hN.coprime_dvd_right hr) hd he h₁ h₂
    have hrp := Nat.pos_of_dvd_of_pos hr hq
    have hcp : 0 < common r s a b := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hrp)
    have hlt := Nat.le_of_dvd hcp hdiv
    calc
      _ = (S.card*Nat.lcm d e)*Nat.gcd d e := by
        rw [mul_assoc,mul_comm (Nat.lcm d e),Nat.gcd_mul_lcm]
      _ ≤ q * common r s a b := Nat.mul_le_mul
        ((Nat.mul_le_mul_right _ hw).trans_eq (Nat.div_mul_cancel hl)) hlt
  · change S.card * (d*e) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty,zero_mul]
    exact Nat.zero_le _

#print axioms cardinal_one_class
#print axioms shared_hit
#print axioms weighted_hits
end ChenAqAnalytic
