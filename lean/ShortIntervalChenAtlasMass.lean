/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasFrame

namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 1000000


noncomputable def total (R S : Finset ℕ) (F : MatrixR) :=
  ∑ r∈R, ∑ m∈S, F r m

noncomputable def mass (w : ℕ→ℝ) (R : Finset ℕ) := ∑ r∈R, w r

noncomputable def fee (w : ℕ→ℝ) (R S : Finset ℕ) := mass w R + mass w S

def within (R S : Finset ℕ) (P : ℕ→ℕ→Prop) : Prop :=
  ∀ r∈R, ∀ m∈S, P r m

def rectCost (R S : Finset ℕ) (P : ℕ→ℕ→Prop) (F : MatrixR) (w : ℕ→ℝ) (B : ℝ) : Prop :=
  ∀ X ⊆ R, ∀ Y ⊆ S, within X Y P → total X Y F ≤ B * fee w X Y

variable {R S X Y : Finset ℕ} {F : MatrixR} {w : ℕ→ℝ} {B : ℝ}

lemma mass_nonneg (hw : ∀ i, 0≤w i) (R : Finset ℕ) : 0 ≤ mass w R :=
  sum_nonneg fun i _ => hw i

lemma mass_mono (hw : ∀ i, 0≤w i) (h : X ⊆ R) : mass w X ≤ mass w R :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i

lemma splitMass (R : Finset ℕ) (p : ℕ→Prop) [DecidablePred p] (w : ℕ→ℝ) :
    mass w (R.filter p) + mass w (R.filter (fun r => ¬p r)) = mass w R :=
  sum_filter_add_sum_filter_not _ _ _

lemma splitRow (R S : Finset ℕ) (p : ℕ→Prop) [DecidablePred p] (F : MatrixR) :
    total (R.filter p) S F + total (R.filter (fun r => ¬p r)) S F = total R S F :=
  sum_filter_add_sum_filter_not _ _ _

lemma splitCol (R S : Finset ℕ) (p : ℕ→Prop) [DecidablePred p] (F : MatrixR) :
    total R (S.filter p) F + total R (S.filter (fun r => ¬p r)) F = total R S F := by
  unfold total
  rw [←sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_filter_add_sum_filter_not _ _ _

lemma total_congr {G : MatrixR} (h : ∀ r∈R,∀ m∈S,F r m=G r m) :
    total R S F = total R S G :=
  sum_congr rfl fun r hr => sum_congr rfl (h r hr)

lemma mask_full {P : ℕ→ℕ→Prop} (h : within R S P) :
    total R S (mask F P) = total R S F := by
  apply total_congr
  intro r hr m hm
  simp [mask,h r hr m hm]

lemma mask_empty {P : ℕ→ℕ→Prop} (h : ∀ r∈R,∀ m∈S,¬ P r m) :
    total R S (mask F P) = 0 := by
  apply sum_eq_zero
  intro r hr
  apply sum_eq_zero
  intro m hm
  simp [mask,h r hr m hm]

lemma rectCost.sub {P : ℕ→ℕ→Prop} (h : rectCost R S P F w B) (hx : X⊆R) (hy : Y⊆S) :
    rectCost X Y P F w B :=
  fun _ h₁ _ h₂ => h _ (h₁.trans hx) _ (h₂.trans hy)

#print axioms splitCol
end ChenTensor
