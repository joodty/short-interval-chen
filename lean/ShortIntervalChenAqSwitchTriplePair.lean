/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchTripleGrid

/-! The boundary d j ≤ W in the expanded Type II form has no
remaining cutoff on d b when W² ≤ L. It is a standard Type I batch. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenNovaVaughan ChenAqUnit ChenAtlasV
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1500000
noncomputable section

def form (N q L R : ℕ) (P : ℕ→ℕ→ℕ→Prop) :=
  ∑ d∈Ioc 0 R, ∑ b∈Ioc 0 R, ∑ j∈Ioc 0 R,
    if d*b*j∈Ioc L R then
      (if P d b j then (μ d:ℝ)*vonMangoldt j*row N q (d*b*j) else 0)
    else 0

theorem typeII_form (N q L R : ℕ) {W : ℕ} (hw : 1 ≤ W) :
    -box L R W (R/(1+1)) 1 (beta W) vonMangoldt (row N q) =
      form N q L R (fun d b _ => d ≤ W ∧ W < d*b) := by
  rw [←typeII,long_one,convolution]
  unfold form
  refine Eq.trans ?_ ((grid3 L R (fun d b j => if d ≤ W ∧ W < d*b then
    (μ d:ℝ)*vonMangoldt j*row N q (d*b*j) else 0)).trans ?_)
  · simp only [ChenNovaVaughan.box,Nat.zero_max,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [beta_antidiagonal hw,mul_neg,neg_mul,neg_neg,mul_sum,sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
    split <;> ring
  · apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro j _
    dsimp only
    split_ifs <;> rfl

theorem batch_form (N q L : ℕ) {W R : ℕ} (hw : W ≤ R) :
    batch N q L R (Ioc 0 W) (alpha W W) =
      form N q L R (fun d _ j => d*j ≤ W) := by
  let F (d j b : ℕ) := if d*j ≤ W then (μ d:ℝ)*vonMangoldt j*row N q (d*j*b) else 0
  calc
    _ = ∑ i∈Ioc 0 R, ∑ b∈Ioc (L/i) (R/i), ∑ x∈i.divisorsAntidiagonal, F x.1 x.2 b := by
      have hs : Ioc 0 W ⊆ Ioc 0 R := fun i hi =>
        mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hw⟩
      apply Eq.trans _ (sum_subset hs (f:=fun i =>
        ∑ b∈Ioc (L/i) (R/i), ∑ x∈i.divisorsAntidiagonal, F x.1 x.2 b) ?_)
      · apply sum_congr rfl
        intro i hi
        rw [alpha_antidiagonal (mem_Ioc.mp hi).2,mul_sum]
        apply sum_congr rfl
        intro b _
        rw [sum_mul]
        apply sum_congr rfl
        intro x hx
        unfold F
        rw [(Nat.mem_divisorsAntidiagonal.mp hx).1,ite_eq_left (mem_Ioc.mp hi).2]
      · intro i hi h
        have hi' : ¬i ≤ W := fun h' => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,h'⟩)
        apply sum_eq_zero
        intro b _
        apply sum_eq_zero
        intro x hx
        unfold F
        rw [(Nat.mem_divisorsAntidiagonal.mp hx).1,ite_eq_right hi']
    _ = _ := by
      rw [grid3 L R F]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro j _
      unfold F
      rw [mul_right_comm d j b]
      dsimp only
      split_ifs <;> rfl

lemma facets {d b j W L : ℕ} (hs : W*W ≤ L) (hl : L < d*b*j)
    (hd : 0 < d) (_hb : 0 < b) (hj : 0 < j) :
    (d*j ≤ W → d ≤ W ∧ W < d*b) ∧ (d ≤ W → W < b*j) := by
  constructor
  · intro hw
    have h₁ := (Nat.le_mul_of_pos_right _ hj).trans hw
    have h₂ := (Nat.le_mul_of_pos_left _ hd).trans hw
    refine ⟨h₁,lt_of_not_ge fun hn => hl.not_ge ?_⟩
    exact (Nat.mul_le_mul hn h₂).trans hs
  · intro hw
    apply lt_of_not_ge
    intro h
    exact hl.not_ge (by rw [mul_assoc];exact (Nat.mul_le_mul hw h).trans hs)

theorem split_form (N q R : ℕ) {W L : ℕ} (hs : W*W ≤ L) :
    form N q L R (fun d b _ => d ≤ W ∧ W < d*b) =
    form N q L R (fun d _ j => d*j ≤ W) +
      form N q L R (fun d b j => d ≤ W ∧ W < d*b ∧ W < d*j ∧ W < b*j) := by
  simp only [form,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro j hj
  by_cases h : d*b*j∈Ioc L R
  · obtain ⟨h₁,h₂⟩ := facets hs (mem_Ioc.mp h).1 (mem_Ioc.mp hd).1
      (mem_Ioc.mp hb).1 (mem_Ioc.mp hj).1
    simp only [ite_eq_left h]
    split_ifs <;> first | omega | ring
  · simp only [ite_eq_right h,add_zero]

#print axioms typeII_form
#print axioms batch_form
#print axioms split_form
end
end ChenAqRecip
