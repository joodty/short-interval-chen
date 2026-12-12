/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! Sparse congruence classes for small-coefficient resonances.
For fixed u,v,a and sign, the quotient of v times a representative by m
determines the representative. In particular no coprimality is needed. -/

namespace ChenNovaCenter

open Finset Real
open scoped Classical

def bad (N m p r : ℕ) : Prop :=
  ∃ u v : ℕ, 1≤u ∧ 1≤v ∧ (u:ℝ)≤(N:ℝ)^(6/1000:ℝ) ∧ (v:ℝ)≤(N:ℝ)^(6/1000:ℝ) ∧
    ∃ a : ℕ, (a:ℝ)≤(N:ℝ)^(13/1000:ℝ) ∧
      (Nat.ModEq m (u*p+a) (v*r) ∨ Nat.ModEq m (u*p) (v*r+a))

lemma bad_self {N : ℕ} (hn : 1≤N) (m p : ℕ) : bad N m p p := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hu : ((1:ℕ):ℝ) ≤ (N:ℝ)^(6/1000:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow h1 (by norm_num)
  exact ⟨1,1,le_rfl,le_rfl,hu,hu,0,by positivity,Or.inl (by rw [add_zero])⟩

private def solutions (m t v a : ℕ) : Finset ℕ :=
  (range m).filter (fun x => Nat.ModEq m t (v*x+a))

private lemma solution_mem {m t v a r : ℕ} (hm : 0 < m) (h : Nat.ModEq m t (v*r+a)) :
    r%m ∈ solutions m t v a :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hm),
    h.trans (((Nat.mod_modEq r m).mul_left v).add_right a).symm⟩

private lemma solution_card {m v : ℕ} (hm : 0 < m) (hv : 0<v) (t a : ℕ) :
    (solutions m t v a).card ≤ v := by
  suffices (solutions m t v a).card ≤ (range v).card by simpa only [card_range] using this
  apply card_le_card_of_injOn (fun x => v*x/m)
  · intro x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hx).1) hv))
  · intro x hx y hy hq
    change v*x/m = v*y/m at hq
    have hmod : (v*x)%m = (v*y)%m :=
      Nat.ModEq.add_right_cancel' a ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    apply Nat.mul_left_cancel hv
    calc
      v*x = v*x%m + m*(v*x/m) := (Nat.mod_add_div _ _).symm
      _ = v*y%m + m*(v*y/m) := by rw [hmod,hq]
      _ = v*y := Nat.mod_add_div _ _

private lemma union_bound {s : Finset ℕ} {f : ℕ → Finset ℕ} {b : ℕ}
    (h : ∀ i∈s, (f i).card ≤ b) : (s.biUnion f).card ≤ s.card*b := by
  calc
    _ ≤ ∑ i∈s, (f i).card := card_biUnion_le
    _ ≤ ∑ _i∈s, b := sum_le_sum h
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem bad_cover {N m : ℕ} (hn : 1≤N) (hm : 0 < m) (p : ℕ) :
    ∃ T : Finset ℕ, (T.card:ℝ) ≤ 4*(N:ℝ)^(31/1000:ℝ) ∧
      ∀ r : ℕ, bad N m p r → r%m ∈ T := by
  let U := ⌊(N:ℝ)^(6/1000:ℝ)⌋₊
  let B := ⌊(N:ℝ)^(13/1000:ℝ)⌋₊
  let S := Icc 1 U
  let T := S.biUnion fun u => S.biUnion fun v => (range (B+1)).biUnion fun a =>
    solutions m (u*p+a) v 0 ∪ solutions m (u*p) v a
  have hcard : T.card ≤ U*(U*((B+1)*(U+U))) := by
    have hs : S.card = U := by rw [show S = Icc 1 U by rfl,Nat.card_Icc]; omega
    calc
      _ ≤ S.card*(S.card*((range (B+1)).card*(U+U))) := by
        apply union_bound
        intro u _
        apply union_bound
        intro v hv
        obtain ⟨hv,hvU⟩ := mem_Icc.mp hv
        apply union_bound
        intro a _
        exact (card_union_le ..).trans (Nat.add_le_add
          ((solution_card hm hv _ _).trans hvU) ((solution_card hm hv _ _).trans hvU))
      _ = _ := by rw [hs,card_range]
  refine ⟨T,?_,?_⟩
  · have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
    have hpos : (0:ℝ) < N := by linarith
    have hu : (U:ℝ) ≤ (N:ℝ)^(6/1000:ℝ) := Nat.floor_le (by positivity)
    have hb : (B:ℝ)+1 ≤ (N:ℝ)^(13/1000:ℝ)+(N:ℝ)^(13/1000:ℝ) :=
      add_le_add (Nat.floor_le (by positivity)) (Real.one_le_rpow h1 (by norm_num))
    apply (Nat.cast_le.mpr hcard : (T.card:ℝ) ≤ _).trans
    push_cast
    calc
      _ ≤ (N:ℝ)^(6/1000:ℝ)*((N:ℝ)^(6/1000:ℝ)*
          (((N:ℝ)^(13/1000:ℝ)+(N:ℝ)^(13/1000:ℝ))*
            ((N:ℝ)^(6/1000:ℝ)+(N:ℝ)^(6/1000:ℝ)))) := by
        exact mul_le_mul hu (mul_le_mul hu
          (mul_le_mul hb (add_le_add hu hu) (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        rw [show (31/1000:ℝ) = 6/1000+(6/1000+(13/1000+6/1000)) by norm_num,
          Real.rpow_add hpos,Real.rpow_add hpos,Real.rpow_add hpos]
        ring
  · rintro r ⟨u,v,hu,hv,hu',hv',a,ha,h⟩
    refine mem_biUnion.mpr ⟨u,mem_Icc.mpr ⟨hu,Nat.le_floor hu'⟩,mem_biUnion.mpr
      ⟨v,mem_Icc.mpr ⟨hv,Nat.le_floor hv'⟩,mem_biUnion.mpr
        ⟨a,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ha)),mem_union.mpr ?_⟩⟩⟩
    rcases h with h|h
    · exact Or.inl (solution_mem hm (by simpa only [add_zero] using h))
    · exact Or.inr (solution_mem hm h)

#print axioms bad_self
#print axioms bad_cover
end ChenNovaCenter
