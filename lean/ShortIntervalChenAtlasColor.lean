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


variable {R S : Finset ℕ} {P : ℕ→ℕ→Prop} {F : MatrixR} {w : ℕ→ℝ} {B : ℝ}

noncomputable def part (X : Finset ℕ) (u : ℕ→ℕ) (i : ℕ) :=
  X.filter (fun x => u x=i)

lemma part_sum {X : Finset ℕ} {L : ℕ} {u : ℕ→ℕ} (h : ∀ x∈X, u x<L) (f : ℕ→ℝ) :
    ∑ i∈range L, ∑ x∈part X u i, f x = ∑ x∈X, f x :=
  sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr (h x hx)) f

lemma part_total {L : ℕ} {u v : ℕ→ℕ} (hu : ∀ x∈R, u x<L) (hv : ∀ y∈S, v y<L)
    (F : MatrixR) :
    ∑ i∈range L, ∑ j∈range L, total (part R u i) (part S v j) F = total R S F := by
  unfold total
  rw [←part_sum hu (fun r => ∑ m∈S, F r m)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun r _ => part_sum hv (F r)

lemma part_fee {L : ℕ} {u v : ℕ→ℕ} (hu : ∀ x∈R, u x<L) (hv : ∀ y∈S, v y<L)
    (w : ℕ→ℝ) :
    ∑ i∈range L, ∑ j∈range L, fee w (part R u i) (part S v j) = L*fee w R S := by
  unfold fee mass
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,part_sum hu,part_sum hv]
  ring

def monoLabel (u : ℕ→ℕ) (X : Finset ℕ) := ∃ i : ℕ, ∀ r∈X,u r=i

theorem colors {L : ℕ} {u v : ℕ→ℕ} (hu : ∀ x∈R, u x<L) (hv : ∀ y∈S, v y<L)
    (h : ∀ X ⊆ R, ∀ Y ⊆ S, within X Y P → monoLabel u X → monoLabel v Y →
      total X Y F ≤ B * fee w X Y) :
    rectCost R S P F w (L*B) := by
  intro X hx Y hy hp
  have hu' := fun x (h : x∈X) => hu x (hx h)
  have hv' := fun y (h : y∈Y) => hv y (hy h)
  rw [mul_assoc,mul_left_comm,←part_fee hu' hv' w,←part_total hu' hv' F,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hr : part X u i ⊆ X := filter_subset _ _
  have hs : part Y v j ⊆ Y := filter_subset _ _
  exact h _ (hr.trans hx) _ (hs.trans hy) (fun r h₁ m h₂ => hp r (hr h₁) m (hs h₂))
    ⟨i,fun _ hh => (mem_filter.mp hh).2⟩ ⟨j,fun _ hh => (mem_filter.mp hh).2⟩

#print axioms colors
end ChenTensor
