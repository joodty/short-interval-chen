/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchTriplePair

/-! All three pairwise products exceed W. Thus each of b,j is
bounded by R/(W+1), with the Möbius variable bounded by W itself. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenNovaVaughan ChenAqUnit ChenAtlasV
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1500000
noncomputable section

def active (L R W d b j : ℕ) : Prop :=
  d*b*j ∈ Ioc L R ∧ W < d*b ∧ W < d*j ∧ W < b*j

def atom (N q L R W d b j : ℕ) : ℝ :=
  if active L R W d b j then (μ d:ℝ)*vonMangoldt j*row N q (d*b*j) else 0

def tri (N q L R W : ℕ) : ℝ :=
  -(∑ d∈Ioc 0 W, ∑ b∈Ioc 0 (R/(W+1)), ∑ j∈Ioc 0 (R/(W+1)), atom N q L R W d b j)

lemma active_small {L R W d b j : ℕ} (h : active L R W d b j) :
    d ≤ R/(W+1) ∧ b ≤ R/(W+1) ∧ j ≤ R/(W+1) := by
  obtain ⟨h,h₁,h₂,h₃⟩ := h
  have hh := (mem_Ioc.mp h).2
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos W),Nat.le_div_iff_mul_le (Nat.succ_pos W),
    Nat.le_div_iff_mul_le (Nat.succ_pos W)]
  refine ⟨(Nat.mul_le_mul_left _ h₃).trans ?_,(Nat.mul_le_mul_left _ h₂).trans ?_,
    (Nat.mul_le_mul_left _ h₁).trans ?_⟩
  · rwa [←mul_assoc]
  · rwa [←mul_assoc,Nat.mul_comm b d]
  · rwa [Nat.mul_comm j]

lemma shrink {W R : ℕ} {f : ℕ→ℝ} (hw : W ≤ R)
    (h : ∀ i∈Ioc 0 R, W < i → f i=0) :
    (∑ i∈Ioc 0 R, f i) = ∑ i∈Ioc 0 W, f i := by
  symm
  apply sum_subset (fun i hi => mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hw⟩)
  intro i hi hn
  rw [mem_Ioc] at hi hn
  exact h i (mem_Ioc.mpr hi) (by omega)

theorem form_tri (N q L : ℕ) {W R : ℕ} (hw : W ≤ R) :
    form N q L R (fun d b j => d ≤ W ∧ W < d*b ∧ W < d*j ∧ W < b*j) =
      -tri N q L R W := by
  rw [tri,neg_neg]
  unfold form
  rw [shrink hw]
  · apply sum_congr rfl
    intro d hd
    rw [shrink (Nat.div_le_self R (W+1))]
    · apply sum_congr rfl
      intro b hb
      rw [shrink (Nat.div_le_self R (W+1))]
      · apply sum_congr rfl
        intro j _
        unfold atom active
        simp only [(mem_Ioc.mp hd).2,true_and]
        split_ifs <;> first | rfl | tauto
      · intro j _ hj
        split_ifs
        · rename_i h h'
          exact (hj.not_ge (active_small (show active L R W d b j from ⟨h,h'.2⟩)).2.2).elim
        all_goals rfl
    · intro b _ hb
      apply sum_eq_zero
      intro j _
      split_ifs
      · rename_i h h'
        exact (hb.not_ge (active_small (show active L R W d b j from ⟨h,h'.2⟩)).2.1).elim
      all_goals rfl
  · intro d _ hd
    simp [not_le.mpr hd]

theorem typeII_tri {N q A H W : ℕ} (hw : 1 ≤ W) (hs : W*W ≤ A+H/4) :
    typeIIq N A H W 1 q = tri N q (A+H/4) (A+H/2) W -
      batch N q (A+H/4) (A+H/2) (Ioc 0 W) (alpha W W) := by
  have hw' : W ≤ A+H/2 := (Nat.le_mul_of_pos_right _ hw).trans (hs.trans (by omega))
  have h := typeII_form N q (A+H/4) (A+H/2) hw
  rw [split_form _ _ _ hs,←batch_form N q _ hw',form_tri N q _ hw'] at h
  unfold typeIIq
  linarith only [h]

#print axioms active_small
#print axioms form_tri
#print axioms typeII_tri
end
end ChenAqRecip
