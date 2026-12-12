/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
Two rational frequencies with arbitrary integral multipliers.
For g = gcd q u and d = gcd s (v * (q / g)), the residues occur
in steps of g*d. Two quotients distinguish the preimages within a step.
Exact zero is omitted, including when neither multiplier is a unit.
-/
namespace ChenNovaNear
open Finset
open scoped Classical
set_option maxHeartbeats 900000

def num (u v q s a b : ℕ) := (u*a*s + v*b*q) % (q*s)

def pairNear (K u v q s a b : ℕ) : Prop :=
  0 < num u v q s a b ∧
    (num u v q s a b*K ≤ q*s ∨ (q*s-num u v q s a b)*K ≤ q*s)

private lemma recover {x y m : ℕ} (h : x ≡ y [MOD m]) (hd : x/m=y/m) : x=y := by
  have hr : x%m=y%m := h
  have hc := Nat.mod_add_div x m
  rw [hr,hd,Nat.mod_add_div] at hc
  exact hc.symm

private lemma in_box {n g x : ℕ} (hn : 0<n) (hg : 0<g) (hd : g∣n) (hx : x<n) :
    x/(n/g) < g := by
  have h := Nat.div_pos (Nat.le_of_dvd hn hd) hg
  rw [Nat.div_lt_iff_lt_mul h, Nat.mul_div_cancel' hd]
  exact hx

private lemma step_dvd (u v q s g d : ℕ)
    (hgq : g∣q) (hgu : g∣u) (hds : d∣s) (hdv : d∣v*(q/g)) (a b : ℕ) :
    g*d ∣ num u v q s a b := by
  apply (Nat.dvd_mod_iff (Nat.mul_dvd_mul hgq hds)).mpr
  apply Nat.dvd_add
  · exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left hgu a) hds
  · have h : v*b*q = g*((v*(q/g))*b) := by
      calc
        v*b*q = v*b*(g*(q/g)) := by rw [Nat.mul_div_cancel' hgq]
        _ = g*((v*(q/g))*b) := by ring
    rw [h]
    exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left hdv b)

private lemma recover_pair (u v q s a b x y : ℕ) (hq : 0<q) (hs : 0<s)
    (h : num u v q s a b = num u v q s x y)
    (ha : a/(q/(q.gcd u))=x/(q/(q.gcd u)))
    (hb : b/(s/(s.gcd (v*(q/(q.gcd u)))))=y/(s/(s.gcd (v*(q/(q.gcd u)))))) :
    (a,b)=(x,y) := by
  let g := q.gcd u
  have hg : 0<g := Nat.gcd_pos_of_pos_left u hq
  have hgq : g∣q := Nat.gcd_dvd_left q u
  have hgu : g∣u := Nat.gcd_dvd_right q u
  have hm : u*a*s + v*b*q ≡ u*x*s + v*y*q [MOD q*s] := h
  have hfirst (i : ℕ) : u*i*s ≡ 0 [MOD g*s] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left hgu i) s)
  have hsmall := hm.of_dvd (Nat.mul_dvd_mul_right hgq s)
  have hb0 : v*b*q ≡ v*y*q [MOD g*s] :=
    ((hfirst a).trans (hfirst x).symm).add_left_cancel hsmall
  have hmul (j : ℕ) : v*j*q = g*((v*(q/g))*j) := by
    calc
      v*j*q = v*j*(g*(q/g)) := by rw [Nat.mul_div_cancel' hgq]
      _ = g*((v*(q/g))*j) := by ring
  rw [hmul b,hmul y] at hb0
  have hb1 := Nat.ModEq.mul_left_cancel' hg.ne' hb0
  have hby : b=y := recover (hb1.cancel_left_div_gcd hs) hb
  subst y
  have ha0 : u*a*s ≡ u*x*s [MOD q*s] := Nat.ModEq.add_right_cancel' _ hm
  have ha1 := Nat.ModEq.mul_right_cancel' hs.ne' ha0
  have hax : a=x := recover (ha1.cancel_left_div_gcd hq) ha
  rw [hax]

private lemma side_pair (K u v q s : ℕ) (hq : 0<q) (hs : 0<s) (hk : 0<K)
    (f : ℕ → ℕ)
    (hd : ∀ m n, m∣q*s → m∣n → m∣f n)
    (hp : ∀ n, 0<n → n<q*s → 0<f n)
    (he : ∀ n n', n<q*s → n'<q*s → f n=f n' → n=n') :
    ((range q ×ˢ range s).filter (fun p =>
      0 < num u v q s p.1 p.2 ∧ f (num u v q s p.1 p.2)*K ≤ q*s)).card ≤ q*s/K := by
  let g := q.gcd u
  let d := s.gcd (v*(q/g))
  have hg : 0<g := Nat.gcd_pos_of_pos_left u hq
  have hgq : g∣q := Nat.gcd_dvd_left q u
  have hgu : g∣u := Nat.gcd_dvd_right q u
  have hd0 : 0<d := Nat.gcd_pos_of_pos_left _ hs
  have hds : d∣s := Nat.gcd_dvd_left s _
  have hdv : d∣v*(q/g) := Nat.gcd_dvd_right s _
  have hgd := Nat.mul_pos hg hd0
  have hdiv (a b : ℕ) : g*d ∣ f (num u v q s a b) :=
    hd _ _ (Nat.mul_dvd_mul hgq hds) (step_dvd u v q s g d hgq hgu hds hdv a b)
  have hlt (a b : ℕ) : num u v q s a b < q*s := Nat.mod_lt _ (Nat.mul_pos hq hs)
  let target := Icc 1 (q*s/K/(g*d)) ×ˢ (range g ×ˢ range d)
  have hc : target.card ≤ q*s/K := by
    unfold target
    rw [card_product, card_product, Nat.card_Icc, card_range, card_range,
      Nat.add_sub_cancel]
    exact Nat.div_mul_le_self _ _
  refine le_trans (card_le_card_of_injOn (fun p : ℕ×ℕ =>
    (f (num u v q s p.1 p.2)/(g*d), p.1/(q/g), p.2/(s/d))) ?_ ?_) hc
  · rintro ⟨a,b⟩ hab
    obtain ⟨hm,hpos,hbound⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have hf := hp _ hpos (hlt a b)
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd hf (hdiv a b)) hgd
    · exact Nat.div_le_div_right ((Nat.le_div_iff_mul_le hk).mpr hbound)
    · exact mem_range.mpr (in_box hq hg hgq (mem_range.mp ha))
    · exact mem_range.mpr (in_box hs hd0 hds (mem_range.mp hb))
  · rintro ⟨a,b⟩ _ ⟨x,y⟩ _ h
    have h₁ : f (num u v q s a b)/(g*d) = f (num u v q s x y)/(g*d) :=
      congrArg Prod.fst h
    have h₂ : a/(q/g)=x/(q/g) := congrArg (fun z => z.2.1) h
    have h₃ : b/(s/d)=y/(s/d) := congrArg (fun z => z.2.2) h
    refine recover_pair u v q s a b x y hq hs (he _ _ (hlt a b) (hlt x y) ?_) h₂ h₃
    calc
      f (num u v q s a b) = g*d * (f (num u v q s a b)/(g*d)) :=
        (Nat.mul_div_cancel' (hdiv a b)).symm
      _ = g*d * (f (num u v q s x y)/(g*d)) := by rw [h₁]
      _ = f (num u v q s x y) := Nat.mul_div_cancel' (hdiv x y)

theorem pair (K u v q s : ℕ) (hq : 0<q) (hs : 0<s) (hk : 0<K) :
    (((range q ×ˢ range s).filter (fun p => pairNear K u v q s p.1 p.2)).card)*K
      ≤ 2*(q*s) := by
  let S := (range q ×ˢ range s).filter (fun p => 0 < num u v q s p.1 p.2 ∧
    num u v q s p.1 p.2*K ≤ q*s)
  let T := (range q ×ˢ range s).filter (fun p => 0 < num u v q s p.1 p.2 ∧
    (q*s-num u v q s p.1 p.2)*K ≤ q*s)
  have hS : S.card ≤ q*s/K :=
    side_pair K u v q s hq hs hk (fun n => n) (fun _ _ _ h => h)
      (fun _ h _ => h) (fun _ _ _ _ h => h)
  have hT : T.card ≤ q*s/K :=
    side_pair K u v q s hq hs hk (fun n => q*s-n)
      (fun _ _ h h' => Nat.dvd_sub h h') (fun _ _ h => Nat.sub_pos_of_lt h)
      (by intro n n' hn hn' h; omega)
  have hsub : (range q ×ˢ range s).filter
      (fun p => pairNear K u v q s p.1 p.2) ⊆ S ∪ T := by
    intro p h
    obtain ⟨hp,h0,h|h⟩ := mem_filter.mp h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp,h0,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,h0,h⟩))
  have hc := (card_le_card hsub).trans ((card_union_le S T).trans (Nat.add_le_add hS hT))
  apply (Nat.mul_le_mul_right K hc).trans
  rw [Nat.add_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

#print axioms pair
end ChenNovaNear
