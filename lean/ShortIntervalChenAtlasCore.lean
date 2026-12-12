/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasColor
import ShortIntervalChenAtlasPeel

namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 1000000


variable {R S : Finset ℕ} {F : MatrixR} {w : ℕ→ℝ} {B : ℝ}

def thick (X Y : Finset ℕ) (F : MatrixR) (w : ℕ→ℝ) (B : ℝ) : Prop :=
  B*fee w X Y < total X Y F ∧ X.Nonempty ∧ Y.Nonempty ∧
    (∀ r∈X, B*w r ≤ ∑ m∈Y, F r m) ∧ (∀ m∈Y, B*w m ≤ ∑ r∈X, F r m)

theorem thicken (hw : ∀ i,0≤w i) (hb : 0≤B) (h : B*fee w R S < total R S F) :
    ∃ X ⊆ R, ∃ Y ⊆ S, thick X Y F w B := by
  let T := R.powerset ×ˢ S.powerset
  let gain (z : Finset ℕ × Finset ℕ) := total z.1 z.2 F - B*fee w z.1 z.2
  have h0 : (R,S)∈T := mem_product.mpr
    ⟨mem_powerset.mpr (Subset.refl _),mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨⟨X,Y⟩,hxy,ht⟩ := exists_max_image T gain ⟨_,h0⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hp : B*fee w X Y < total X Y F := sub_pos.mp ((sub_pos.mpr h).trans_le (ht _ h0))
  have hp' : 0 < total X Y F := lt_of_le_of_lt
    (mul_nonneg hb (add_nonneg (mass_nonneg hw X) (mass_nonneg hw Y))) hp
  refine ⟨X,mem_powerset.mp hx,Y,mem_powerset.mp hy,hp,?_,?_,?_,?_⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp'
    simp [total] at hp'
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp'
    simp [total] at hp'
  · intro r hr
    have hh := ht (X.erase r,Y) (mem_product.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hx)),hy⟩)
    dsimp [gain,fee,mass,total] at hh
    rw [←add_sum_erase _ (fun a => ∑ m∈Y,F a m) hr,←add_sum_erase _ w hr] at hh
    linarith only [hh]
  · intro m hm
    have hh := ht (X,Y.erase m) (mem_product.mpr
      ⟨hx,mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hy))⟩)
    change total X (Y.erase m) F - B*fee w X (Y.erase m) ≤ total X Y F - B*fee w X Y at hh
    rw [swap_total X (Y.erase m),swap_total X Y] at hh
    unfold total fee mass at hh
    rw [←add_sum_erase _ (fun a => ∑ r∈X,F r a) hm,←add_sum_erase _ w hm] at hh
    linarith only [hh]

#print axioms thicken
end ChenTensor
