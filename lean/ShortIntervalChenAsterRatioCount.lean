/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenAster.Ratio

open Finset

def gap (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  Nat.dist (z.1.1*z.2.2) (z.2.1*z.1.2)

/-- For one orientation, store the smaller product n and the first
coordinate from each pair. They are divisors of n and n+k respectively.
Positivity makes the other two coordinates uniquely recoverable. -/
theorem oriented {X : Finset (ℕ × ℕ)} {U C D : ℕ}
    (hX : ∀ z ∈ X, z.1 ∈ Icc 1 U ∧ z.2 ∈ Icc 1 C)
    (hD : ∀ n ∈ Icc 1 (U*C), n.divisors.card ≤ D) (k : ℕ) :
    ((X ×ˢ X).filter (fun z => z.1.1*z.2.2 + k = z.2.1*z.1.2)).card ≤ (U*C)*D^2 := by
  let I := (Icc 1 (U*C)).filter (fun n => n+k ≤ U*C)
  let T := I.sigma (fun n => n.divisors ×ˢ (n+k).divisors)
  have hT : T.card ≤ (U*C)*D^2 := by
    have hI : I.card ≤ U*C := (card_filter_le _ _).trans (by simp)
    unfold T
    rw [card_sigma]
    calc
      _ ≤ ∑ _n ∈ I, D^2 := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn,hnk⟩ := mem_filter.mp hn
        have hk : n+k ∈ Icc 1 (U*C) :=
          mem_Icc.mpr ⟨(mem_Icc.mp hn).1.trans (Nat.le_add_right _ _),hnk⟩
        rw [card_product,sq]
        exact Nat.mul_le_mul (hD n hn) (hD _ hk)
      _ = I.card * D^2 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hI
  let f : (ℕ × ℕ) × (ℕ × ℕ) → Sigma (fun _ : ℕ => ℕ × ℕ) :=
    fun z => ⟨z.1.1*z.2.2,z.1.1,z.2.1⟩
  apply le_trans _ hT
  apply card_le_card_of_injOn f
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hab,hcd⟩ := mem_product.mp hz
    obtain ⟨ha,hb⟩ := hX _ hab
    obtain ⟨hc,hd⟩ := hX _ hcd
    change a*d + k = c*b at he
    have had : a*d ∈ Icc 1 (U*C) := mem_Icc.mpr
      ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hd).1,
        Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hd).2⟩
    have hcb : c*b ∈ Icc 1 (U*C) := mem_Icc.mpr
      ⟨Nat.mul_pos (mem_Icc.mp hc).1 (mem_Icc.mp hb).1,
        Nat.mul_le_mul (mem_Icc.mp hc).2 (mem_Icc.mp hb).2⟩
    apply mem_sigma.mpr
    change a*d ∈ I ∧ (a,c) ∈ (a*d).divisors ×ˢ (a*d+k).divisors
    rw [he]
    exact ⟨mem_filter.mpr ⟨had, he.trans_le (mem_Icc.mp hcb).2⟩, mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a d, Nat.ne_of_gt (mem_Icc.mp had).1⟩,
       Nat.mem_divisors.mpr ⟨dvd_mul_right c b, Nat.ne_of_gt (mem_Icc.mp hcb).1⟩⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hz ⟨⟨a',b'⟩,⟨c',d'⟩⟩ hw he
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hw' := (mem_filter.mp hw).2
    have ha : a = a' := congrArg (fun x : Sigma (fun _ : ℕ => ℕ × ℕ) => x.2.1) he
    have hc : c = c' := congrArg (fun x : Sigma (fun _ : ℕ => ℕ × ℕ) => x.2.2) he
    subst a'
    subst c'
    have heq : a*d = a*d' := congrArg Sigma.fst he
    have ha0 : 0 < a := (mem_Icc.mp (hX _ (mem_product.mp hz).1).1).1
    have hc0 : 0 < c := (mem_Icc.mp (hX _ (mem_product.mp hz).2).1).1
    change a*d+k = c*b at hz'
    change a*d'+k = c*b' at hw'
    have hb := Nat.mul_left_cancel hc0 (hz'.symm.trans ((congrArg (· + k) heq).trans hw'))
    have hd := Nat.mul_left_cancel ha0 heq
    rw [hb,hd]

/-- Both orientations are allowed, even for gap zero. -/
theorem multiplicity {X : Finset (ℕ × ℕ)} {U C D : ℕ}
    (hX : ∀ z ∈ X, z.1 ∈ Icc 1 U ∧ z.2 ∈ Icc 1 C)
    (hD : ∀ n ∈ Icc 1 (U*C), n.divisors.card ≤ D) (k : ℕ) :
    ((X ×ˢ X).filter (fun z => gap z = k)).card ≤ 2*(U*C)*D^2 := by
  let F := (X ×ˢ X).filter (fun z => z.1.1*z.2.2 + k = z.2.1*z.1.2)
  have hf : F.card ≤ (U*C)*D^2 := oriented hX hD k
  have hs : ((X ×ˢ X).filter (fun z => gap z = k)) ⊆ F ∪ F.image Prod.swap := by
    intro z hz
    obtain ⟨hz,hg⟩ := mem_filter.mp hz
    unfold gap at hg
    rcases le_total (z.1.1*z.2.2) (z.2.1*z.1.2) with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hg
      exact mem_union_left _ (mem_filter.mpr ⟨hz,by omega⟩)
    · rw [Nat.dist_eq_sub_of_le_right h] at hg
      refine mem_union_right _ (mem_image.mpr ⟨z.swap,mem_filter.mpr ⟨?_,?_⟩,
        Prod.swap_swap z⟩)
      · exact mem_product.mpr (mem_product.mp hz).symm
      · change z.2.1*z.1.2+k = z.1.1*z.2.2
        omega
  calc
    _ ≤ (F ∪ F.image Prod.swap).card := card_le_card hs
    _ ≤ F.card + (F.image Prod.swap).card := card_union_le _ _
    _ ≤ (U*C)*D^2 + (U*C)*D^2 := Nat.add_le_add hf (card_image_le.trans hf)
    _ = _ := by ring

#print axioms oriented
#print axioms multiplicity
end ChenAster.Ratio
