/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasMass

namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 1000000


variable {R S X Y : Finset ℕ} {F : MatrixR} {w : ℕ→ℝ} {B : ℝ}

theorem staircase {x y : ℕ→ℕ} (h : rectCost R S (fun r m => x r < y m) F w B)
    (hw : ∀ i, 0≤w i) (hb : 0≤B) (k l : ℕ)
    (hx : ∀ r∈R, l ≤ x r ∧ x r < l+2^k) (hy : ∀ m∈S, l ≤ y m ∧ y m < l+2^k) :
    total R S (mask F (fun r m => x r < y m)) ≤ k*B*fee w R S := by
  induction k generalizing l R S with
  | zero =>
    have he : ∀ r∈R,∀ m∈S, ¬x r < y m := by
      intro r hr m hm
      have := hx r hr
      have := hy m hm
      simp only [pow_zero] at *
      omega
    rw [mask_empty he]
    simp
  | succ k ih =>
    let a := l+2^k
    let p (r : ℕ) := x r<a
    let q (m : ℕ) := y m<a
    let R₀ := R.filter p
    let R₁ := R.filter (fun i => ¬p i)
    let S₀ := S.filter q
    let S₁ := S.filter (fun i => ¬q i)
    let P (r m : ℕ) := x r < y m
    have hr₀ : R₀ ⊆ R := filter_subset _ _
    have hr₁ : R₁ ⊆ R := filter_subset _ _
    have hs₀ : S₀ ⊆ S := filter_subset _ _
    have hs₁ : S₁ ⊆ S := filter_subset _ _
    have ha := ih (h.sub hr₀ hs₀) l
      (fun r hr => ⟨(hx r (hr₀ hr)).1,(mem_filter.mp hr).2⟩)
      (fun m hm => ⟨(hy m (hs₀ hm)).1,(mem_filter.mp hm).2⟩)
    have ha' : a+2^k=l+2^(k+1) := by unfold a;ring
    have hd := ih (h.sub hr₁ hs₁) a
      (fun r hr => ⟨le_of_not_gt (mem_filter.mp hr).2,by rw [ha'];exact (hx r (hr₁ hr)).2⟩)
      (fun m hm => ⟨le_of_not_gt (mem_filter.mp hm).2,by rw [ha'];exact (hy m (hs₁ hm)).2⟩)
    have hf : within R₀ S₁ P := by
      intro r hr m hm
      exact lt_of_lt_of_le (show x r<a from (mem_filter.mp hr).2)
        (le_of_not_gt (mem_filter.mp hm).2)
    have hz : ∀ r∈R₁,∀ m∈S₀,¬P r m := by
      intro r hr m hm
      exact (show ¬x r<a from (mem_filter.mp hr).2) ∘
        (fun h => lt_trans h (show y m<a from (mem_filter.mp hm).2))
    have hm : total R₀ S₁ F ≤ B*fee w R S :=
      (h _ hr₀ _ hs₁ hf).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mass_mono hw hr₀) (mass_mono hw hs₁)) hb)
    have he : fee w R₀ S₀+fee w R₁ S₁=fee w R S := by
      unfold fee
      rw [add_add_add_comm]
      exact congrArg₂ (·+·) (splitMass R p w) (splitMass S q w)
    change total R S (mask F P) ≤ _
    rw [←splitRow R S p,←splitCol R₀ S q,←splitCol R₁ S q,mask_full hf,mask_empty hz,
      Nat.cast_succ]
    calc
      _ = total R₀ S₀ (mask F P)+total R₁ S₁ (mask F P)+total R₀ S₁ F := by ring
      _ ≤ _ := (add_le_add (add_le_add ha hd) hm).trans_eq (by rw [←mul_add,he];ring)

#print axioms staircase
end ChenTensor
