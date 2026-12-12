/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
Count reduced numerators close to a rational with prescribed denominator.
Multiplication by b need not permute the residue classes.  Its image has
step gcd q b and the quotient by q / gcd q b distinguishes its preimages.
-/
namespace ChenNovaNear
open Finset
open scoped Classical
set_option maxHeartbeats 650000

def near (K b q a : ℕ) : Prop :=
  b*a%q*K ≤ q ∨ (q-b*a%q)*K ≤ q

private lemma side (K b q : ℕ) (hq : 0<q) (hk : 0<K) (f : ℕ → ℕ)
    (hd : ∀ a, q.gcd b ∣ f a)
    (hp : ∀ a, a.Coprime q → 0 < f a)
    (he : ∀ a c, f a = f c → b*a%q = b*c%q) :
    (((range q).filter (fun a => a.Coprime q ∧ f a*K ≤ q)).card) ≤ q/K := by
  let g := q.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b hq
  have hgq : g ∣ q := Nat.gcd_dvd_left q b
  have hm : 0<q/g := Nat.div_pos (Nat.le_of_dvd hq hgq) hg
  let target := Icc 1 (q/K/g) ×ˢ range g
  have hc : target.card ≤ q/K := by
    unfold target
    rw [card_product, Nat.card_Icc, card_range,
      Nat.add_sub_cancel]
    exact Nat.div_mul_le_self _ _
  refine le_trans (card_le_card_of_injOn (fun a : ℕ => (f a/g,a/(q/g))) ?_ ?_) hc
  · intro a ha
    obtain ⟨ha,hcop,hbound⟩ := mem_filter.mp ha
    have hap := hp a hcop
    apply mem_product.mpr
    constructor
    · exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hap (hd a)) hg,
        Nat.div_le_div_right ((Nat.le_div_iff_mul_le hk).mpr hbound)⟩
    · apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      rw [Nat.mul_div_cancel' hgq]
      exact mem_range.mp ha
  · intro a _ c _ h
    have h₁ : f a/g = f c/g := congrArg Prod.fst h
    have h₂ : a/(q/g) = c/(q/g) := congrArg Prod.snd h
    have hf : f a = f c := by
      calc
        f a = g * (f a/g) := (Nat.mul_div_cancel' (hd a)).symm
        _ = g * (f c/g) := by rw [h₁]
        _ = f c := Nat.mul_div_cancel' (hd c)
    have hmod : b*a ≡ b*c [MOD q] := he a c hf
    have hrem : a%(q/g) = c%(q/g) := hmod.cancel_left_div_gcd hq
    have hrec := Nat.mod_add_div a (q/g)
    rw [hrem,h₂,Nat.mod_add_div] at hrec
    exact hrec.symm

theorem single (K b q : ℕ) (hb : 0<b) (hbq : b<q) (hk : 0<K) :
    (((range q).filter (fun a => a.Coprime q ∧ near K b q a)).card)*K ≤ 2*q := by
  have hq := hb.trans hbq
  have hd (a : ℕ) : q.gcd b ∣ b*a%q :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_left q b)).mpr
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right q b) a)
  have hp (a : ℕ) (ha : a.Coprime q) : 0 < b*a%q := by
    by_contra! h
    have hdv : q ∣ b*a := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
    exact hbq.not_ge (Nat.le_of_dvd hb (ha.symm.dvd_of_dvd_mul_right hdv))
  let S := (range q).filter (fun a => a.Coprime q ∧ b*a%q*K ≤ q)
  let T := (range q).filter (fun a => a.Coprime q ∧ (q-b*a%q)*K ≤ q)
  have hs : S.card ≤ q/K := side K b q hq hk (fun a => b*a%q) hd hp (fun _ _ h => h)
  have ht : T.card ≤ q/K := by
    apply side K b q hq hk (fun a => q-b*a%q)
    · exact fun a => Nat.dvd_sub (Nat.gcd_dvd_left q b) (hd a)
    · exact fun a _ => Nat.sub_pos_of_lt (Nat.mod_lt (b*a) hq)
    · intro a c h
      have ha := Nat.mod_lt (b*a) hq
      have hc := Nat.mod_lt (b*c) hq
      omega
  have hsub : (range q).filter (fun a => a.Coprime q ∧ near K b q a) ⊆ S ∪ T := by
    intro a ha
    obtain ⟨hr,hc,h|h⟩ := mem_filter.mp ha
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hr,hc,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hr,hc,h⟩))
  have hc := (card_le_card hsub).trans ((card_union_le S T).trans (Nat.add_le_add hs ht))
  apply (Nat.mul_le_mul_right K hc).trans
  rw [Nat.add_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

#print axioms single
end ChenNovaNear
