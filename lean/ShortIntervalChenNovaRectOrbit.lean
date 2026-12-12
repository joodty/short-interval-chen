/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenNovaRectPrune

/-!
The six unordered pairs of a rectangle fall into two classes under row exchange,
column exchange and transposition. The surviving rectangle sum retains its signs.
-/
namespace ChenNovaRect
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

noncomputable def full (I : Finset ℕ) (u : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i∈I, ∑ j∈I, ∑ k∈I, ∑ l∈I, u i j k l

def products (i j k l : ℕ) : Finset ℕ := {i*j,i*k,l*j,l*k}

noncomputable def weighted (M : ℕ → ℕ → ℝ) (i j k l : ℕ) : ℝ :=
  (j:ℝ)*k*i*l*M i j*M i k*M l j*M l k

def safe (P : ℕ → ℕ → Prop) (i j k l : ℕ) : Prop :=
  (products i j k l).card = 4 ∧
    ∀ t∈products i j k l, ∀ u∈products i j k l, t ≠ u → ¬ P t u

lemma full_congr (I : Finset ℕ) {f g : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i∈I, ∀ j∈I, ∀ k∈I, ∀ l∈I, f i j k l = g i j k l) :
    full I f = full I g :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    sum_congr rfl fun k hk => sum_congr rfl (h i hi j hj k hk)

lemma full_mono (I : Finset ℕ) {f g : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i∈I, ∀ j∈I, ∀ k∈I, ∀ l∈I, f i j k l ≤ g i j k l) :
    full I f ≤ full I g :=
  sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun k hk => sum_le_sum (h i hi j hj k hk)

lemma full_add (I : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    full I (fun i j k l => f i j k l + g i j k l) = full I f + full I g := by
  simp only [full,sum_add_distrib]

lemma full_rotate (I : Finset ℕ) (u : ℕ → ℕ → ℕ → ℕ → ℝ) :
    full I u = ∑ j∈I, ∑ k∈I, ∑ i∈I, ∑ l∈I, u i j k l := by
  rw [full,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

lemma full_rows (I : Finset ℕ) (u : ℕ → ℕ → ℕ → ℕ → ℝ) :
    full I u = full I (fun i j k l => u l j k i) := by
  rw [full_rotate,full_rotate]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

lemma full_cols (I : Finset ℕ) (u : ℕ → ℕ → ℕ → ℕ → ℝ) :
    full I u = full I (fun i j k l => u i k j l) := by
  unfold full
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

lemma full_transpose (I : Finset ℕ) (u : ℕ → ℕ → ℕ → ℕ → ℝ) :
    full I u = full I (fun i j k l => u j i l k) := by
  unfold full
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

lemma weighted_rows (M : ℕ → ℕ → ℝ) (i j k l : ℕ) :
    weighted M l j k i = weighted M i j k l := by
  unfold weighted
  ring

lemma weighted_cols (M : ℕ → ℕ → ℝ) (i j k l : ℕ) :
    weighted M i k j l = weighted M i j k l := by
  unfold weighted
  ring

lemma weighted_transpose (I : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (hs : ∀ i∈I, ∀ j∈I, M i j = M j i)
    {i j k l : ℕ} (hi : i∈I) (hj : j∈I) (hk : k∈I) (hl : l∈I) :
    weighted M j i l k = weighted M i j k l := by
  unfold weighted
  rw [hs j hj i hi,hs j hj l hl,hs k hk i hi,hs k hk l hl]
  ring

lemma products_card_four (i j k l : ℕ) :
    (products i j k l).card = 4 ↔
      i*j ≠ i*k ∧ i*j ≠ l*j ∧ i*j ≠ l*k ∧ i*k ≠ l*j ∧ i*k ≠ l*k ∧ l*j ≠ l*k := by
  simp only [products,card_insert_eq_ite,mem_insert,mem_singleton,card_singleton]
  split_ifs <;> norm_num only <;> tauto

lemma products_card_iff (I : Finset ℕ) (hi : ∀ i∈I, 0 < i)
    {i j k l : ℕ} (hi' : i∈I) (hj : j∈I) (hk : k∈I) (hl : l∈I) :
    (products i j k l).card = 4 ↔ k ≠ j ∧ l ≠ i ∧ ¬ collision j k i l := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,_⟩ := (products_card_four i j k l).mp h
    exact ⟨fun hkj => a (by rw [hkj]), fun hli => b (by rw [hli]),
      fun hbad => Or.elim hbad c d⟩
  · rintro ⟨hkj,hli,hc⟩
    exact collision_card I hi hj (mem_erase.mpr ⟨hkj,hk⟩) hi' (mem_erase.mpr ⟨hli,hl⟩) hc

private lemma erase_as_if (I : Finset ℕ) (i : ℕ) (f : ℕ → ℝ) :
    (∑ l∈I.erase i, f l) = ∑ l∈I, if l ≠ i then f l else 0 := by
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext l
  simp [and_comm]

theorem clean_eq_full (I : Finset ℕ) (M : ℕ → ℕ → ℝ) (hi : ∀ i∈I, 0 < i) :
    clean I M collision = full I (fun i j k l =>
      if (products i j k l).card = 4 then weighted M i j k l else 0) := by
  rw [full_rotate,clean]
  apply sum_congr rfl
  intro j hj
  rw [erase_as_if]
  apply sum_congr rfl
  intro k hk
  by_cases hkj : k ≠ j
  · rw [ite_eq_left hkj]
    apply sum_congr rfl
    intro i hi'
    rw [erase_as_if]
    apply sum_congr rfl
    intro l hl
    have hc := products_card_iff I hi hi' hj hk hl
    by_cases hli : l ≠ i <;> by_cases hb : collision j k i l <;>
      simp [hc,hkj,hli,hb,weighted]
  · rw [ite_eq_right hkj]
    symm
    apply sum_eq_zero
    intro i hi'
    apply sum_eq_zero
    intro l hl
    simp [products_card_iff I hi hi' hj hk hl,hkj]



/-- This identity allows any function of a selected ordered pair of corners
and the signed weight. No symmetry of that function is needed. -/
theorem orbit_reduce (I : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (hs : ∀ i∈I, ∀ j∈I, M i j = M j i) (E : ℕ → ℕ → ℝ → ℝ) :
    full I (fun i j k l =>
      E (i*j) (i*k) (weighted M i j k l) +
      E (l*j) (l*k) (weighted M i j k l) +
      E (i*j) (l*j) (weighted M i j k l) +
      E (i*k) (l*k) (weighted M i j k l) +
      E (i*j) (l*k) (weighted M i j k l) +
      E (i*k) (l*j) (weighted M i j k l)) =
       4*full I (fun i j k l => E (i*j) (i*k) (weighted M i j k l)) +
       2*full I (fun i j k l => E (i*j) (l*k) (weighted M i j k l)) := by
  have hr : full I (fun i j k l => E (l*j) (l*k) (weighted M i j k l)) =
      full I (fun i j k l => E (i*j) (i*k) (weighted M i j k l)) := by
    rw [full_rows]
    apply full_congr
    intro i _ j _ k _ l _
    rw [weighted_rows]
  have hc : full I (fun i j k l => E (i*k) (l*k) (weighted M i j k l)) =
      full I (fun i j k l => E (i*j) (l*j) (weighted M i j k l)) := by
    rw [full_cols]
    apply full_congr
    intro i _ j _ k _ l _
    rw [weighted_cols]
  have ht : full I (fun i j k l => E (i*j) (l*j) (weighted M i j k l)) =
      full I (fun i j k l => E (i*j) (i*k) (weighted M i j k l)) := by
    rw [full_transpose]
    apply full_congr
    intro i hi j hj k hk l hl
    rw [weighted_transpose I M hs hi hj hk hl,Nat.mul_comm j i,Nat.mul_comm k i]
  have hd : full I (fun i j k l => E (i*k) (l*j) (weighted M i j k l)) =
      full I (fun i j k l => E (i*j) (l*k) (weighted M i j k l)) := by
    rw [full_cols]
    apply full_congr
    intro i _ j _ k _ l _
    rw [weighted_cols]
  simp only [full_add,hr,hc,ht,hd]
  ring

lemma unsafe_pair (P : ℕ → ℕ → Prop) (hp : ∀ t u, P t u → P u t)
    {i j k l : ℕ} (hc : (products i j k l).card = 4) (hu : ¬ safe P i j k l) :
    P (i*j) (i*k) ∨ P (l*j) (l*k) ∨ P (i*j) (l*j) ∨ P (i*k) (l*k) ∨
      P (i*j) (l*k) ∨ P (i*k) (l*j) := by
  by_contra hn
  apply hu
  refine ⟨hc,?_⟩
  intro t ht u hu' hne htu
  have hut := hp _ _ htu
  simp only [products,mem_insert,mem_singleton] at ht hu'
  rcases ht with rfl|rfl|rfl|rfl <;> rcases hu' with rfl|rfl|rfl|rfl <;>
    first | exact hne rfl | exact hn (by solve_by_elim (maxDepth := 7) [Or.inl,Or.inr])


private noncomputable def charge (q : Prop) (w : ℝ) : ℝ := if q then |w| else 0

private lemma charge_nonneg (q : Prop) (w : ℝ) : 0 ≤ charge q w := by
  unfold charge
  split
  · exact abs_nonneg _
  · exact le_rfl

private lemma charge_eq {q : Prop} (h : q) (w : ℝ) : charge q w = |w| :=
  ite_eq_left h

private lemma charge_six (a b c d e f : Prop) (w : ℝ) (h : a ∨ b ∨ c ∨ d ∨ e ∨ f) :
    |w| ≤ charge a w + charge b w + charge c w + charge d w + charge e w + charge f w := by
  have ha := charge_nonneg a w
  have hb := charge_nonneg b w
  have hc := charge_nonneg c w
  have hd := charge_nonneg d w
  have he := charge_nonneg e w
  have hf := charge_nonneg f w
  rcases h with h|h|h|h|h|h <;> linarith only [ha,hb,hc,hd,he,hf,charge_eq h w]

private lemma charge_pointwise (P : ℕ → ℕ → Prop) (hp : ∀ t u, P t u → P u t)
    (i j k l : ℕ) (w : ℝ) :
    |(if (products i j k l).card = 4 then w else 0) -
      (if safe P i j k l then w else 0)| ≤
    charge (P (i*j) (i*k)) w + charge (P (l*j) (l*k)) w +
    charge (P (i*j) (l*j)) w + charge (P (i*k) (l*k)) w +
    charge (P (i*j) (l*k)) w + charge (P (i*k) (l*j)) w := by
  have hn := add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (charge_nonneg (P (i*j) (i*k)) w) (charge_nonneg (P (l*j) (l*k)) w))
    (charge_nonneg (P (i*j) (l*j)) w)) (charge_nonneg (P (i*k) (l*k)) w))
    (charge_nonneg (P (i*j) (l*k)) w)) (charge_nonneg (P (i*k) (l*j)) w)
  by_cases hs : safe P i j k l
  · rw [ite_eq_left hs,ite_eq_left hs.1,sub_self,abs_zero]
    exact hn
  rw [ite_eq_right hs,sub_zero]
  by_cases hc : (products i j k l).card = 4
  · rw [ite_eq_left hc]
    exact charge_six _ _ _ _ _ _ w (unsafe_pair P hp hc hs)
  · rw [ite_eq_right hc,abs_zero]
    exact hn

lemma full_sub (I : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    full I (fun i j k l => f i j k l - g i j k l) = full I f - full I g := by
  simp only [full,sum_sub_distrib]

lemma abs_full_le (I : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    |full I f| ≤ full I (fun i j k l => |f i j k l|) := by
  unfold full
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k _
  exact abs_sum_le_sum_abs _ _

/-- The two classes bound the absolute error incurred in replacing the
signed sum of distinct products by the signed sum of safe products. -/
theorem clean_abs_orbits (I : Finset ℕ) (M : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop)
    (hi : ∀ i∈I, 0 < i) (hs : ∀ i∈I, ∀ j∈I, M i j = M j i)
    (hp : ∀ t u, P t u → P u t) :
    |clean I M collision - full I (fun i j k l =>
      if safe P i j k l then weighted M i j k l else 0)| ≤
      4*full I (fun i j k l => if P (i*j) (i*k) then |weighted M i j k l| else 0) +
      2*full I (fun i j k l => if P (i*j) (l*k) then |weighted M i j k l| else 0) := by
  rw [clean_eq_full I M hi,← full_sub]
  refine (abs_full_le I _).trans ?_
  refine le_trans ?_ (orbit_reduce I M hs (fun a b w => charge (P a b) w)).le
  apply full_mono
  intro i _ j _ k _ l _
  exact charge_pointwise P hp i j k l (weighted M i j k l)

theorem clean_le_orbits (I : Finset ℕ) (M : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop)
    (hi : ∀ i∈I, 0 < i) (hs : ∀ i∈I, ∀ j∈I, M i j = M j i)
    (hp : ∀ t u, P t u → P u t) :
    clean I M collision ≤ full I (fun i j k l =>
      if safe P i j k l then weighted M i j k l else 0) +
      4*full I (fun i j k l => if P (i*j) (i*k) then |weighted M i j k l| else 0) +
      2*full I (fun i j k l => if P (i*j) (l*k) then |weighted M i j k l| else 0) := by
  have ht := (le_abs_self _).trans (clean_abs_orbits I M P hi hs hp)
  linarith only [ht]

#print axioms clean_eq_full
#print axioms orbit_reduce
#print axioms unsafe_pair
#print axioms clean_abs_orbits
#print axioms clean_le_orbits
end ChenNovaRect
