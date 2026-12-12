/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaRectSplit

/-!
A signed rectangle sum with a bounded number of excluded edges at each vertex.
Each excluded edge is charged to its endpoints. The repeated diagonal contributes
a subtraction even after this estimate.
-/
namespace ChenNovaRect
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable def clean (I : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (bad : ℕ → ℕ → ℕ → ℕ → Prop) : ℝ :=
  ∑ j∈I, ∑ k∈I.erase j, ∑ i∈I, ∑ l∈I.erase i,
    if bad j k i l then 0 else (j:ℝ)*k*i*l*M i j*M i k*M l j*M l k

def collision (j k i l : ℕ) : Prop := i*j=l*k ∨ i*k=l*j

private lemma erase_ite (I : Finset ℕ) (i : ℕ) (f : ℕ → ℝ) :
    (∑ l∈I.erase i, f l) = ∑ l∈I, if l ≠ i then f l else 0 := by
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext l
  simp [and_comm]

private lemma erase_transpose (I : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i∈I, ∑ l∈I.erase i, f i l) = ∑ l∈I, ∑ i∈I.erase l, f i l := by
  simp_rw [erase_ite]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  simp only [ne_comm]

private lemma degree_sq (I : Finset ℕ) (B : ℕ → ℕ → Prop) (d : ℕ) (x : ℕ → ℝ)
    (hrow : ∀ i∈I, ((I.erase i).filter (fun l => B i l)).card ≤ d) :
    (∑ i∈I, ∑ l∈I.erase i, if B i l then (x i)^2 else 0) ≤
      (d:ℝ)*(∑ i∈I, (x i)^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hrow i hi)) (sq_nonneg _)

/-- No symmetry of the relation is required. -/
theorem bad_energy (I : Finset ℕ) (B : ℕ → ℕ → Prop) (d : ℕ) (x : ℕ → ℝ)
    (hrow : ∀ i∈I, ((I.erase i).filter (fun l => B i l)).card ≤ d)
    (hcol : ∀ l∈I, ((I.erase l).filter (fun i => B i l)).card ≤ d) :
    (∑ i∈I, ∑ l∈I.erase i, if B i l then x i*x l else 0) ≤
      (d:ℝ)*(∑ i∈I, (x i)^2) := by
  have h1 := degree_sq I B d x hrow
  have h2 : (∑ i∈I, ∑ l∈I.erase i, if B i l then (x l)^2 else 0) ≤
      (d:ℝ)*(∑ i∈I, (x i)^2) := by
    rw [erase_transpose]
    exact degree_sq I (fun l i => B i l) d x hcol
  have h : 2*(∑ i∈I, ∑ l∈I.erase i, if B i l then x i*x l else 0) ≤
      (∑ i∈I, ∑ l∈I.erase i, if B i l then (x i)^2 else 0) +
      (∑ i∈I, ∑ l∈I.erase i, if B i l then (x l)^2 else 0) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro l _
    by_cases he : B i l
    · simp only [ite_eq_left he]
      linarith only [sq_nonneg (x i - x l)]
    · simp [he]
  linarith only [h,h1,h2]

private lemma pair_prune (I : Finset ℕ) (M : ℕ → ℕ → ℝ) (j k : ℕ)
    (B : ℕ → ℕ → Prop) (d : ℕ)
    (hrow : ∀ i∈I, ((I.erase i).filter (fun l => B i l)).card ≤ d)
    (hcol : ∀ l∈I, ((I.erase l).filter (fun i => B i l)).card ≤ d) :
    (∑ i∈I, ∑ l∈I.erase i, entry M j k i l) -
      (∑ i∈I, ∑ l∈I.erase i, if B i l then 0 else entry M j k i l) ≤
      (d:ℝ)*(∑ i∈I, entry M j k i i) := by
  let x (i : ℕ) : ℝ := (i:ℝ)*M i j*M i k
  have he (i l : ℕ) : entry M j k i l = ((j:ℝ)*k)*(x i*x l) := by
    unfold entry x
    ring
  calc
    _ = ((j:ℝ)*k)*(∑ i∈I, ∑ l∈I.erase i, if B i l then x i*x l else 0) := by
      rw [←sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [←sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro l _
      by_cases h : B i l <;> simp [he,h]
    _ ≤ ((j:ℝ)*k)*((d:ℝ)*(∑ i∈I, (x i)^2)) :=
      mul_le_mul_of_nonneg_left (bad_energy I B d x hrow hcol) (by positivity)
    _ = _ := by
      rw [mul_left_comm]
      apply congrArg (fun r : ℝ => (d:ℝ)*r)
      rw [mul_sum]
      simp_rw [he,sq]


lemma off_prune (I : Finset ℕ) (M : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → ℕ → ℕ → Prop) (d : ℕ)
    (hrow : ∀ j∈I, ∀ k∈I.erase j, ∀ i∈I, ((I.erase i).filter (fun l => bad j k i l)).card ≤ d)
    (hcol : ∀ j∈I, ∀ k∈I.erase j, ∀ l∈I, ((I.erase l).filter (fun i => bad j k i l)).card ≤ d) :
    off I M - clean I M bad ≤
      (d:ℝ)*(∑ j∈I, ∑ k∈I.erase j, ∑ i∈I, entry M j k i i) := by
  rw [off,clean,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro k hk
  exact pair_prune I M j k (bad j k) d (hrow j hj k hk) (hcol j hj k hk)

lemma diag_minus_overlap (I : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (hs : ∀ i∈I, ∀ j∈I, M i j=M j i) :
    (∑ j∈I, ∑ k∈I.erase j, ∑ i∈I, entry M j k i i) =
      diag I M - overlap I I M := by
  have ht := split_columns I I M
  rw [split_rows] at ht
  change trace4 I I M = off I M + _ + diag I M at ht
  linarith only [ht,trace4_split I M hs]

theorem prune_strong (I : Finset ℕ) (M : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → ℕ → ℕ → Prop) (d : ℕ)
    (hs : ∀ i∈I, ∀ j∈I, M i j=M j i)
    (hrow : ∀ j∈I, ∀ k∈I.erase j, ∀ i∈I, ((I.erase i).filter (fun l => bad j k i l)).card ≤ d)
    (hcol : ∀ j∈I, ∀ k∈I.erase j, ∀ l∈I, ((I.erase l).filter (fun i => bad j k i l)).card ≤ d) :
    trace4 I I M ≤ clean I M bad + (2+(d:ℝ))*diag I M - (1+(d:ℝ))*overlap I I M := by
  have hp := off_prune I M bad d hrow hcol
  rw [diag_minus_overlap I M hs] at hp
  rw [trace4_split I M hs]
  linarith only [hp]

theorem prune (I : Finset ℕ) (M : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → ℕ → ℕ → Prop) (d : ℕ)
    (hs : ∀ i∈I, ∀ j∈I, M i j=M j i)
    (hrow : ∀ j∈I, ∀ k∈I.erase j, ∀ i∈I, ((I.erase i).filter (fun l => bad j k i l)).card ≤ d)
    (hcol : ∀ j∈I, ∀ k∈I.erase j, ∀ l∈I, ((I.erase l).filter (fun i => bad j k i l)).card ≤ d) :
    trace4 I I M ≤ clean I M bad + (2+(d:ℝ))*diag I M := by
  exact (prune_strong I M bad d hs hrow hcol).trans
    (sub_le_self _ (mul_nonneg (by positivity) (overlap_nonneg I I M)))

private lemma singleton_factor (I : Finset ℕ) (a b : ℕ) (hb : 0<b) :
    (I.filter (fun l => a=l*b)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact Nat.eq_of_mul_eq_mul_right hb (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2)

lemma collision_symm (j k i l : ℕ) : collision j k i l ↔ collision j k l i := by
  unfold collision
  constructor <;> rintro (h|h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

lemma collision_degree (I : Finset ℕ) (j k i : ℕ) (hj : 0<j) (hk : 0<k) :
    (I.filter (fun l => collision j k i l)).card ≤ 2 := by
  have hs : (I.filter (fun l => collision j k i l)) ⊆
      (I.filter (fun l => i*j=l*k)) ∪ (I.filter (fun l => i*k=l*j)) := by
    intro l hl
    obtain ⟨hI,he⟩ := mem_filter.mp hl
    rcases he with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hI,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hI,h⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (singleton_factor I (i*j) k hk) (singleton_factor I (i*k) j hj)))

theorem prune_collision_strong (I : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (hi : ∀ i∈I, 0 < i) (hs : ∀ i∈I, ∀ j∈I, M i j=M j i) :
    trace4 I I M ≤ clean I M collision + 4*diag I M - 3*overlap I I M := by
  have hr : ∀ j∈I, ∀ k∈I.erase j, ∀ i∈I,
      ((I.erase i).filter (fun l => collision j k i l)).card ≤ 2 := by
    intro j hj k hk i _
    exact collision_degree (I.erase i) j k i (hi j hj) (hi k (mem_erase.mp hk).2)
  have hc : ∀ j∈I, ∀ k∈I.erase j, ∀ l∈I,
      ((I.erase l).filter (fun i => collision j k i l)).card ≤ 2 := by
    intro j hj k hk l hl
    have he : (I.erase l).filter (fun i => collision j k i l) =
        (I.erase l).filter (fun i => collision j k l i) := by
      apply filter_congr
      intro i _
      exact collision_symm j k i l
    rw [he]
    exact hr j hj k hk l hl
  have ht := prune_strong I M collision 2 hs hr hc
  norm_num at ht
  exact ht

theorem prune_collision (I : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (hi : ∀ i∈I, 0 < i) (hs : ∀ i∈I, ∀ j∈I, M i j=M j i) :
    trace4 I I M ≤ clean I M collision + 4*diag I M := by
  exact (prune_collision_strong I M hi hs).trans
    (sub_le_self _ (mul_nonneg (by norm_num) (overlap_nonneg I I M)))


/-- Under the two erased diagonals the only remaining coincidences are the two
cross-products. All six inequalities hold for each retained term. -/
theorem collision_distinct (I : Finset ℕ) (hi : ∀ t∈I, 0<t)
    {j k i l : ℕ} (hj : j∈I) (hk : k∈I.erase j)
    (hi' : i∈I) (hl : l∈I.erase i) (hc : ¬collision j k i l) :
    i*j ≠ i*k ∧ i*j ≠ l*j ∧ i*j ≠ l*k ∧ i*k ≠ l*j ∧ i*k ≠ l*k ∧ l*j ≠ l*k := by
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  obtain ⟨hli,hl'⟩ := mem_erase.mp hl
  exact ⟨fun h => hkj (Nat.eq_of_mul_eq_mul_left (hi i hi') h.symm),
    fun h => hli (Nat.eq_of_mul_eq_mul_right (hi j hj) h.symm),
    fun h => hc (Or.inl h), fun h => hc (Or.inr h),
    fun h => hli (Nat.eq_of_mul_eq_mul_right (hi k hk') h.symm),
    fun h => hkj (Nat.eq_of_mul_eq_mul_left (hi l hl') h.symm)⟩

theorem collision_card (I : Finset ℕ) (hi : ∀ t∈I, 0<t)
    {j k i l : ℕ} (hj : j∈I) (hk : k∈I.erase j)
    (hi' : i∈I) (hl : l∈I.erase i) (hc : ¬collision j k i l) :
    ({i*j,i*k,l*j,l*k} : Finset ℕ).card = 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := collision_distinct I hi hj hk hi' hl hc
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals simp [a,b,c,d,e,f]

#print axioms bad_energy
#print axioms prune_strong
#print axioms prune
#print axioms prune_collision_strong
#print axioms prune_collision
#print axioms collision_distinct
#print axioms collision_card
end ChenNovaRect
