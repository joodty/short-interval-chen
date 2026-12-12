/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasMass

/-! Quantization by cumulative mass. Strict prefix masses keep an
arbitrarily large single atom on the correct side of the boundary. -/
namespace ChenAqQuantile
open Finset ChenTensor
open scoped Classical
set_option maxHeartbeats 1000000
noncomputable section

def below (S : Finset ℕ) (d : ℕ → ℕ) (x : ℕ) := S.filter (fun m => d m < x)
def bin (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) (d : ℕ → ℕ) (x : ℕ) :=
  ⌊M * mass w (below S d x)⌋₊
def missed (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) (d : ℕ → ℕ) (t : ℕ) :=
  S.filter (fun m => d m < t ∧ ¬bin w S M d (d m) < bin w S M d t)

variable {w : ℕ → ℝ} {S : Finset ℕ} {M : ℝ} {x y : ℕ} {d : ℕ → ℕ}

lemma below_mono (h : x ≤ y) : below S d x ⊆ below S d y := by
  intro m hm
  obtain ⟨hs,hd⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hs,hd.trans_le h⟩

lemma bin_mono (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (h : x ≤ y) :
    bin w S M d x ≤ bin w S M d y :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (mass_mono hw (below_mono h)) hM.le)

lemma recover (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (h : bin w S M d x < bin w S M d y) :
    x < y :=
  lt_of_not_ge (fun h' => h.not_ge (bin_mono hw hM h'))

lemma bin_bound (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (d : ℕ → ℕ) (x : ℕ) :
    bin w S M d x ≤ ⌊M * mass w S⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (mass_mono hw (filter_subset _ _)) hM.le)

lemma missed_bound (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (d : ℕ → ℕ) (t : ℕ) :
    mass w (missed w S M d t) ≤ 1/M := by
  let Y := missed w S M d t
  by_cases h : Y.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image Y d h
    obtain ⟨_,hxt,hb⟩ := mem_filter.mp hx
    have hdis : Disjoint (below S d (d x)) Y :=
      disjoint_left.mpr fun y hy hy' => (mem_filter.mp hy).2.not_ge (hmin y hy')
    have hsub : below S d (d x) ∪ Y ⊆ below S d t := by
      apply union_subset (below_mono hxt.le)
      intro y hy
      obtain ⟨hs,ht,_⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hs,ht⟩
    have ht : mass w (below S d (d x)) + mass w Y ≤ mass w (below S d t) := by
      simpa only [mass,sum_union hdis] using mass_mono hw hsub
    have hlt : M * mass w (below S d t) < (bin w S M d t : ℝ)+1 :=
      Nat.lt_floor_add_one _
    have hh : (bin w S M d t : ℝ) ≤ M * mass w (below S d (d x)) :=
      le_trans (Nat.cast_le.mpr (le_of_not_gt hb)) (Nat.floor_le
        (mul_nonneg hM.le (mass_nonneg hw _)))
    rw [le_div_iff₀ hM]
    change mass w Y * M ≤ 1
    linarith only [hlt,hh,mul_le_mul_of_nonneg_left ht hM.le]
  · change mass w Y ≤ 1/M
    rw [not_nonempty_iff_eq_empty.mp h,mass,sum_empty]
    positivity

abbrev Label := ℕ × ℕ × ℕ
def below3 (u v : Label) := u.1 < v.1 ∧ u.2.1 < v.2.1 ∧ u.2.2 < v.2.2
def quant (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) (l : ℕ → Label) (x : Label) : Label :=
  (bin w S M (fun m => (l m).1) x.1,
   bin w S M (fun m => (l m).2.1) x.2.1,
   bin w S M (fun m => (l m).2.2) x.2.2)

lemma recover3 (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) {l : ℕ → Label} {x t : Label}
    (h : below3 (quant w S M l x) (quant w S M l t)) : below3 x t :=
  ⟨recover hw hM h.1,recover hw hM h.2.1,recover hw hM h.2.2⟩

lemma boundary (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (l : ℕ → Label) (t : Label) :
    mass w (S.filter (fun m => below3 (l m) t ∧
      ¬below3 (quant w S M l (l m)) (quant w S M l t))) ≤ 3/M := by
  let A := missed w S M (fun m => (l m).1) t.1
  let B := missed w S M (fun m => (l m).2.1) t.2.1
  let C := missed w S M (fun m => (l m).2.2) t.2.2
  have hA : mass w A ≤ 1/M := missed_bound hw hM _ _
  have hB : mass w B ≤ 1/M := missed_bound hw hM _ _
  have hC : mass w C ≤ 1/M := missed_bound hw hM _ _
  apply le_trans _ ((add_le_add (add_le_add hA hB) hC).trans_eq (show 1/M+1/M+1/M=3/M by ring))
  unfold mass A B C missed
  simp only [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro m _
  have h := hw m
  unfold below3 quant
  dsimp only
  split_ifs <;> first | linarith | tauto

#print axioms missed_bound
#print axioms boundary
end
end ChenAqQuantile
