/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaRectCS

/-!
Remove both diagonals of the weighted fourth trace by inclusion-exclusion.
The off-diagonal products retain their signs. For a rectangular matrix
the two diagonal contributions are computed on the two different sides.
-/
namespace ChenNovaRect
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable def diag (I : Finset ℕ) (M : ℕ→ℕ→ℝ) : ℝ :=
  ∑ j∈I, (j:ℝ)^2*(gram I M j j)^2

noncomputable def off (I : Finset ℕ) (M : ℕ→ℕ→ℝ) : ℝ :=
  ∑ j∈I, ∑ k∈I.erase j, ∑ i∈I, ∑ l∈I.erase i,
    (j:ℝ)*k*i*l*M i j*M i k*M l j*M l k

noncomputable def entry (M : ℕ→ℕ→ℝ) (j k i l : ℕ) : ℝ :=
  (j:ℝ)*k*i*l*M i j*M i k*M l j*M l k

noncomputable def diagRect (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) : ℝ :=
  ∑ j∈J, (j:ℝ)^2*(gram I M j j)^2

noncomputable def offRect (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) : ℝ :=
  ∑ j∈J, ∑ k∈J.erase j, ∑ i∈I, ∑ l∈I.erase i, entry M j k i l

/-- The intersection of the two diagonals has only a single matrix entry. -/
noncomputable def overlap (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) : ℝ :=
  ∑ j∈J, ∑ i∈I, (j:ℝ)^2*(i:ℝ)^2*(M i j)^4

lemma overlap_nonneg (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) : 0≤overlap I J M := by
  unfold overlap
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma column_expansion (I : Finset ℕ) (M : ℕ→ℕ→ℝ) (j k : ℕ) :
    (j:ℝ)*k*(gram I M j k)^2 = ∑ i∈I, ∑ l∈I, entry M j k i l := by
  rw [gram,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro l _
  unfold entry
  ring

lemma row_expansion (J : Finset ℕ) (M : ℕ→ℕ→ℝ) (i : ℕ) :
    (i:ℝ)^2*(gram J (fun j i => M i j) i i)^2 =
      ∑ j∈J, ∑ k∈J, entry M j k i i := by
  rw [sq (i:ℝ),column_expansion]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  unfold entry
  ring

lemma split_columns (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) :
    trace4 I J M =
      (∑ j∈J, ∑ k∈J.erase j, ∑ i∈I, ∑ l∈I, entry M j k i l) + diagRect I J M := by
  rw [trace4,sum_product,diagRect,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  change (∑ k∈J, (j:ℝ)*k*(gram I M j k)^2) = _
  rw [←sum_erase_add J (fun k => (j:ℝ)*k*(gram I M j k)^2) hj]
  rw [sq (j:ℝ)]
  exact congrArg (· + (j:ℝ)*j*(gram I M j j)^2) (sum_congr rfl
    (fun k _ => column_expansion I M j k))

lemma split_rows (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) :
    (∑ j∈J, ∑ k∈J.erase j, ∑ i∈I, ∑ l∈I, entry M j k i l) =
      offRect I J M + ∑ j∈J, ∑ k∈J.erase j, ∑ i∈I, entry M j k i i := by
  unfold offRect
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  exact (sum_erase_add I (entry M j k i) hi).symm

lemma row_overlap (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) :
    (∑ j∈J, ∑ k∈J.erase j, ∑ i∈I, entry M j k i i) + overlap I J M =
      diagRect J I (fun j i => M i j) := by
  calc
    _ = ∑ j∈J, ∑ k∈J, ∑ i∈I, entry M j k i i := by
      rw [overlap,←sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [←sum_erase_add J (fun k => ∑ i∈I, entry M j k i i) hj]
      apply congrArg (fun x : ℝ => (∑ k∈J.erase j, ∑ i∈I, entry M j k i i)+x)
      apply sum_congr rfl
      intro i _
      unfold entry
      ring
    _ = ∑ i∈I, ∑ j∈J, ∑ k∈J, entry M j k i i := by
      rw [sum_comm (s:=I) (t:=J)]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
    _ = _ := sum_congr rfl (fun i _ => (row_expansion J M i).symm)

/-- Exact rectangular identity. The two diagonal sums need not be equal. -/
theorem rect_split (I J : Finset ℕ) (M : ℕ→ℕ→ℝ) :
    trace4 I J M = offRect I J M + diagRect I J M +
      diagRect J I (fun j i => M i j) - overlap I J M := by
  rw [split_columns,split_rows,←row_overlap I J M]
  ring

theorem trace4_split (I : Finset ℕ) (M : ℕ→ℕ→ℝ)
    (hs : ∀ i∈I, ∀ j∈I, M i j=M j i) :
    trace4 I I M = off I M + 2*diag I M - overlap I I M := by
  have he : diagRect I I (fun j i => M i j) = diagRect I I M := by
    unfold diagRect
    apply sum_congr rfl
    intro j hj
    have hu : gram I (fun j i => M i j) j j = gram I M j j := by
      unfold gram
      apply sum_congr rfl
      intro i hi
      dsimp only
      rw [hs j hj i hi]
    rw [hu]
  rw [rect_split,he]
  change off I M + diag I M + diag I M - overlap I I M = _
  ring

theorem trace4_le (I : Finset ℕ) (M : ℕ→ℕ→ℝ)
    (hs : ∀ i∈I, ∀ j∈I, M i j=M j i) :
    trace4 I I M ≤ off I M + 2*diag I M := by
  rw [trace4_split I M hs]
  exact sub_le_self _ (overlap_nonneg I I M)

#print axioms rect_split
#print axioms trace4_split
#print axioms trace4_le
end ChenNovaRect
