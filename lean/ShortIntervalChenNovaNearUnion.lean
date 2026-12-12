/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaNearPair

/-!
Count nonzero pair resonances for both signs and all small multipliers.
The sign change uses v*(s-1), congruent to -v modulo s.
-/
namespace ChenNovaNear
open Finset
open scoped Classical
set_option maxHeartbeats 650000

theorem pair_union (P K q s : ℕ) (hq : 0<q) (hs : 0<s) (hk : 0<K) :
    ((range q ×ˢ range s).filter (fun p =>
      ∃ u∈Icc 1 P, ∃ v∈Icc 1 P,
       pairNear K u v q s p.1 p.2 ∨ pairNear K u (v*(s-1)) q s p.1 p.2)).card * K
      ≤ P*P*(4*(q*s)) := by
  let B := Icc 1 P ×ˢ Icc 1 P
  let U (u v : ℕ) := (range q ×ˢ range s).filter (fun p => pairNear K u v q s p.1 p.2)
  let T (r : ℕ×ℕ) := U r.1 r.2 ∪ U r.1 (r.2*(s-1))
  have h : (range q ×ˢ range s).filter (fun p =>
      ∃ u∈Icc 1 P, ∃ v∈Icc 1 P,
       pairNear K u v q s p.1 p.2 ∨ pairNear K u (v*(s-1)) q s p.1 p.2) ⊆ B.biUnion T := by
    intro p hp
    obtain ⟨hm,u,hu,v,hv,he⟩ := mem_filter.mp hp
    refine mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,mem_union.mpr ?_⟩
    rcases he with he|he
    · exact Or.inl (mem_filter.mpr ⟨hm,he⟩)
    · exact Or.inr (mem_filter.mpr ⟨hm,he⟩)
  have hc := (card_le_card h).trans card_biUnion_le
  apply (Nat.mul_le_mul_right K hc).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _r∈B, 4*(q*s) := by
      apply sum_le_sum
      intro r _
      apply (Nat.mul_le_mul_right K (card_union_le (U r.1 r.2) (U r.1 (r.2*(s-1))))).trans
      rw [Nat.add_mul]
      have h1 := pair K r.1 r.2 q s hq hs hk
      have h2 := pair K r.1 (r.2*(s-1)) q s hq hs hk
      exact (Nat.add_le_add h1 h2).trans_eq (by ring)
    _ = _ := by
      rw [sum_const,smul_eq_mul]
      unfold B
      rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]

def pairBad (N q s a b : ℕ) : Prop :=
  ∃ u∈Icc 1 ⌊(N:ℝ)^(27/100:ℝ)⌋₊, ∃ v∈Icc 1 ⌊(N:ℝ)^(27/100:ℝ)⌋₊,
    pairNear ⌈2*(N:ℝ)^(94/100:ℝ)⌉₊ u v q s a b ∨
      pairNear ⌈2*(N:ℝ)^(94/100:ℝ)⌉₊ u (v*(s-1)) q s a b

theorem union_bound (N q s : ℕ) (hn : 1≤N) (hq : 0<q) (hs : 0<s) :
    (((range q ×ˢ range s).filter (fun p => pairBad N q s p.1 p.2)).card:ℝ)*
      (N:ℝ)^(2/5:ℝ) ≤ 2*q*s := by
  let P := ⌊(N:ℝ)^(27/100:ℝ)⌋₊
  let K := ⌈2*(N:ℝ)^(94/100:ℝ)⌉₊
  let M := ((range q ×ˢ range s).filter (fun p => pairBad N q s p.1 p.2)).card
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have hp : (P:ℝ) ≤ (N:ℝ)^(27/100:ℝ) := Nat.floor_le (by positivity)
  have hk : 2*(N:ℝ)^(94/100:ℝ) ≤ (K:ℝ) := Nat.le_ceil _
  have hkn : 0<K := Nat.ceil_pos.mpr (by positivity)
  have hm : M*K ≤ P*P*(4*(q*s)) := by
    apply le_trans _ (pair_union P K q s hq hs hkn)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro p h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hr,he⟩
  have hm' : (M:ℝ)*K ≤ (P:ℝ)*P*(4*((q:ℝ)*s)) := by exact_mod_cast hm
  have he : (N:ℝ)^(2/5:ℝ)*(N:ℝ)^(27/100:ℝ)*(N:ℝ)^(27/100:ℝ) =
      (N:ℝ)^(94/100:ℝ) := by
    rw [←Real.rpow_add hN,←Real.rpow_add hN]
    norm_num
  apply le_of_mul_le_mul_right _
    (show 0<2*(N:ℝ)^(27/100:ℝ)*(N:ℝ)^(27/100:ℝ) by positivity)
  calc
    _ = (M:ℝ)*(2*((N:ℝ)^(2/5:ℝ)*(N:ℝ)^(27/100:ℝ)*(N:ℝ)^(27/100:ℝ))) := by ring
    _ = (M:ℝ)*(2*(N:ℝ)^(94/100:ℝ)) := by rw [he]
    _ ≤ (M:ℝ)*K := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
    _ ≤ _ := hm'
    _ ≤ (N:ℝ)^(27/100:ℝ)*(N:ℝ)^(27/100:ℝ)*(4*((q:ℝ)*s)) := by gcongr
    _ = _ := by ring

#print axioms union_bound
end ChenNovaNear
