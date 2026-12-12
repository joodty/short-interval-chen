/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
An elementary count of small integer multiples in a prescribed interval.
The estimates hold on any finite set of natural numbers.
-/
namespace ChenNovaPrimeBand
open Finset
open scoped Classical
set_option maxHeartbeats 550000

def near (N p r : ℕ) : Prop :=
  ∃ u v : ℕ, 1≤u ∧ 1≤v ∧ (u:ℝ)≤(N:ℝ)^(1/125:ℝ) ∧
    (v:ℝ)≤(N:ℝ)^(1/125:ℝ) ∧ (Nat.dist (u*p) (v*r):ℝ) ≤ (N:ℝ)^(15/1000:ℝ)

lemma near_self {N : ℕ} (hn : 1≤N) (p : ℕ) : near N p p := by
  have hN : (1:ℝ)≤N := by exact_mod_cast hn
  have h1 : ((1:ℕ):ℝ)≤(N:ℝ)^(1/125:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hN (by norm_num)
  refine ⟨1,1,le_rfl,le_rfl,h1,h1,?_⟩
  rw [Nat.dist_self,Nat.cast_zero]
  positivity

private lemma fixed_card (x v R : ℕ) (hv : 0<v) (S : Finset ℕ) :
    (S.filter (fun r => Nat.dist x (v*r) ≤ R)).card ≤ 2*R+1 := by
  have hc : (Icc (x-R) (x+R)).card ≤ 2*R+1 := by
    rw [Nat.card_Icc]
    omega
  refine le_trans (card_le_card_of_injOn (fun r => v*r) ?_ ?_) hc
  · intro r hr
    have h := (mem_filter.mp hr).2
    unfold Nat.dist at h
    change v*r ∈ Icc (x-R) (x+R)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro r _ s _ h
    exact Nat.mul_left_cancel hv h

theorem near_card {N : ℕ} (hn : 1≤N) (p : ℕ) (S : Finset ℕ) :
    ((S.filter (near N p)).card:ℝ) ≤ 3*(N:ℝ)^(31/1000:ℝ) := by
  let U := ⌊(N:ℝ)^(1/125:ℝ)⌋₊
  let R := ⌊(N:ℝ)^(15/1000:ℝ)⌋₊
  let B := Icc 1 U ×ˢ Icc 1 U
  let T (w : ℕ×ℕ) := S.filter (fun r => Nat.dist (w.1*p) (w.2*r) ≤ R)
  have hs : S.filter (near N p) ⊆ B.biUnion T := by
    intro r hr
    obtain ⟨hm,u,v,hu,hv,hu',hv',hd⟩ := mem_filter.mp hr
    refine mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_Icc.mpr ⟨hu,Nat.le_floor hu'⟩
    · exact mem_Icc.mpr ⟨hv,Nat.le_floor hv'⟩
    · exact mem_filter.mpr ⟨hm,Nat.le_floor hd⟩
  have hc : (S.filter (near N p)).card ≤ U*U*(2*R+1) := by
    apply ((card_le_card hs).trans card_biUnion_le).trans
    calc
      _ ≤ ∑ _w∈B, (2*R+1) := by
        apply sum_le_sum
        intro w hw
        have hv : 1≤w.2 := (mem_Icc.mp (mem_product.mp hw).2).1
        exact fixed_card (w.1*p) w.2 R hv S
      _ = _ := by
        rw [sum_const,smul_eq_mul]
        unfold B
        rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hN0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hU : (U:ℝ) ≤ (N:ℝ)^(1/125:ℝ) := Nat.floor_le (by positivity)
  have hR : (R:ℝ) ≤ (N:ℝ)^(15/1000:ℝ) := Nat.floor_le (by positivity)
  have hR1 : 1 ≤ (N:ℝ)^(15/1000:ℝ) := Real.one_le_rpow hN (by norm_num)
  have h3 : 2*(R:ℝ)+1 ≤ 3*(N:ℝ)^(15/1000:ℝ) := by linarith only [hR,hR1]
  calc
    _ ≤ (U:ℝ)*U*(2*R+1) := by exact_mod_cast hc
    _ ≤ (N:ℝ)^(1/125:ℝ)*(N:ℝ)^(1/125:ℝ)*(3*(N:ℝ)^(15/1000:ℝ)) := by
      exact mul_le_mul (mul_le_mul hU hU (by positivity) (by positivity)) h3
        (by positivity) (by positivity)
    _ = 3*((N:ℝ)^(1/125:ℝ)*(N:ℝ)^(1/125:ℝ)*(N:ℝ)^(15/1000:ℝ)) := by ring
    _ = _ := by rw [←Real.rpow_add hN0,←Real.rpow_add hN0]; norm_num

#print axioms near_self
#print axioms near_card
end ChenNovaPrimeBand
