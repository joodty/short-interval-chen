/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchQuantile

/-! Explicit Cartesian products. The suffix sets partition S. A row is
included only if it accepts the entire corresponding suffix set. -/
namespace ChenAqQuantile
open Finset ChenTensor
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

def keys (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) : Finset Label :=
  let L := range (⌊M * mass w S⌋₊+1)
  L ×ˢ (L ×ˢ L)

def cols (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) (l : ℕ → Label) (i : Label) :=
  S.filter (fun m => quant w S M l (l m)=i)

def lines (w : ℕ → ℝ) (R S : Finset ℕ) (M : ℝ) (l t : ℕ → Label) (i : Label) :=
  R.filter (fun r => below3 i (quant w S M l (t r)))

def keep (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) (l t : ℕ → Label) (r m : ℕ) :=
  below3 (quant w S M l (l m)) (quant w S M l (t r))

def paired (w : ℕ → ℝ) : MatrixR := fun r m => w r * w m

variable {w : ℕ → ℝ} {R S : Finset ℕ} {M : ℝ} {l t : ℕ → Label}
variable {P : ℕ → ℕ → Prop} {i : Label}

theorem number (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) :
    (keys w S M).card = (⌊M * mass w S⌋₊+1)^3 := by
  simp [keys,card_product]
  ring

lemma number_pos (w : ℕ → ℝ) (S : Finset ℕ) (M : ℝ) : 0 < (keys w S M).card := by
  rw [number]
  positivity

lemma location (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (l : ℕ → Label) (x : Label) :
    quant w S M l x ∈ keys w S M :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bin_bound hw hM _ _)),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bin_bound hw hM _ _)),
    mem_range.mpr (Nat.lt_succ_of_le (bin_bound hw hM _ _))⟩⟩

lemma complete (hw : ∀ i, 0 ≤ w i) (hM : 0 < M)
    (hp : ∀ r∈R, ∀ m∈S, P r m ↔ below3 (l m) (t r)) :
    within (lines w R S M l t i) (cols w S M l i) P := by
  intro r hr m hm
  obtain ⟨hr,hq⟩ := mem_filter.mp hr
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  rw [←he] at hq
  exact (hp r hr m hm).mpr (recover3 hw hM hq)

lemma col_sum (hw : ∀ i, 0 ≤ w i) (hM : 0 < M) (l : ℕ → Label) (f : ℕ → ℝ) :
    ∑ i∈keys w S M, ∑ m∈cols w S M l i, f m = ∑ m∈S, f m :=
  sum_fiberwise_of_maps_to (fun m _ => location hw hM l (l m)) f

theorem regroup (hw : ∀ i, 0 ≤ w i) (hM : 0 < M)
    (l t : ℕ → Label) (F : MatrixR) :
    ∑ i∈keys w S M, total (lines w R S M l t i) (cols w S M l i) F =
    total R S (mask F (keep w S M l t)) := by
  unfold total
  conv_rhs => rw [sum_comm]
  rw [←col_sum hw hM l (fun m => ∑ r∈R, mask F (keep w S M l t) r m)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [lines,sum_filter]
  simp only [mask,keep,(mem_filter.mp hm).2]

lemma product_mass (w : ℕ → ℝ) (R S : Finset ℕ) :
    total R S (paired w) = mass w R * mass w S := by
  simp only [total,paired,mass,←mul_sum,←sum_mul]

lemma product_le (hw : ∀ i, 0 ≤ w i) (hM : 0 < M)
    (hp : ∀ r∈R, ∀ m∈S, P r m ↔ below3 (l m) (t r)) :
    ∑ i∈keys w S M, mass w (lines w R S M l t i)*mass w (cols w S M l i) ≤
      total R S (mask (paired w) P) := by
  simp only [←product_mass,regroup hw hM]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro m hm
  have he : keep w S M l t r m → P r m :=
    fun h => (hp r hr m hm).mpr (recover3 hw hM h)
  have hn : 0 ≤ paired w r m := mul_nonneg (hw _) (hw _)
  unfold mask
  split_ifs <;> first | exact le_rfl | exact hn | tauto

#print axioms number
#print axioms complete
#print axioms regroup
#print axioms product_le
end
end ChenAqQuantile
