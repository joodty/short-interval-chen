/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! A dual certificate for signed combinations of separate sieve bounds.
The comparison is a theorem about main-term estimates. It does not assert
that an actual prime sequence has the law of the witness. -/

namespace ChenLP
open Finset MeasureTheory
open scoped Classical

noncomputable def price (w l u : ℝ) : ℝ :=
  if 0 ≤ w then w*l else w*u

lemma price_le {l u b e : ℝ} (w : ℝ) (hl : l ≤ b+e) (hu : b-e ≤ u) :
    price w l u ≤ w*b + |w| * e := by
  by_cases hw : 0 ≤ w
  · rw [price,ite_eq_left hw,abs_of_nonneg hw,←mul_add]
    exact mul_le_mul_of_nonneg_left hl hw
  · have hw' := (lt_of_not_ge hw).le
    rw [price,ite_eq_right hw,abs_of_nonpos hw',neg_mul,←sub_eq_add_neg,←mul_sub]
    exact mul_le_mul_of_nonpos_left hu hw'

section
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def score (s : Finset ι) (w : ι → ℝ) (row : ι → X → ℝ) (x : X) :=
  ∑ i∈s, w i * row i x

/-- With exact dual feasibility (error = 0, damage = 0), independent
signed estimates never beat the switching cost. With imperfect feasibility
the right side explicitly isolates what improvements could matter. -/
theorem budget (s : Finset ι) (w lo hi error : ι → ℝ)
    (row : ι → X → ℝ) (witness cap : X → ℝ)
    (hw : ∀ x, 0 ≤ witness x)
    (hr : ∀ i∈s, Integrable (fun x => witness x * row i x) μ)
    (hl : ∀ i∈s, lo i ≤ (∫ x, witness x * row i x ∂μ) + error i)
    (hu : ∀ i∈s, (∫ x, witness x * row i x ∂μ) - error i ≤ hi i)
    (hc : Integrable (fun x => cap x * max 0 (score s w row x)) μ)
    (hd : Integrable (fun x => max 0 (witness x - cap x) * max 0 (score s w row x)) μ) :
    (∑ i∈s, price (w i) (lo i) (hi i)) -
       (∫ x, cap x * max 0 (score s w row x) ∂μ) ≤
       (∑ i∈s, |w i| * error i) +
       (∫ x, max 0 (witness x - cap x) * max 0 (score s w row x) ∂μ) := by
  have hsum := sum_le_sum (s:=s) (fun i hi' =>
    price_le (w i) (hl i hi') (hu i hi'))
  rw [sum_add_distrib] at hsum
  have hint : ∀ i∈s, Integrable (fun x => w i * (witness x * row i x)) μ :=
    fun i hi' => (hr i hi').const_mul _
  have hp : (∑ i∈s, w i * ∫ x, witness x * row i x ∂μ) ≤
      (∫ x, cap x * max 0 (score s w row x) ∂μ) +
      (∫ x, max 0 (witness x - cap x) * max 0 (score s w row x) ∂μ) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum s hint,← integral_add hc hd]
    apply integral_mono (integrable_finsetSum s hint) (hc.add hd)
    intro x
    change (∑ i∈s,w i * (witness x * row i x)) ≤ _ + _
    have he : (∑ i∈s,w i * (witness x * row i x)) = witness x * score s w row x := by
      rw [score,mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm ..)
    rw [he,← add_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw x))
    exact mul_le_mul_of_nonneg_right (by linarith only [le_max_right 0 (witness x-cap x)])
      (le_max_left _ _)
  linarith only [hsum,hp]

theorem no_go (s : Finset ι) (w lo hi : ι → ℝ)
    (row : ι → X → ℝ) (witness cap : X → ℝ)
    (hw : ∀ x, 0 ≤ witness x) (hupper : ∀ x, witness x ≤ cap x)
    (hr : ∀ i∈s, Integrable (fun x => witness x * row i x) μ)
    (hl : ∀ i∈s, lo i ≤ (∫ x, witness x * row i x ∂μ))
    (hu : ∀ i∈s, (∫ x, witness x * row i x ∂μ) ≤ hi i)
    (hc : Integrable (fun x => cap x * max 0 (score s w row x)) μ) :
    (∑ i∈s, price (w i) (lo i) (hi i)) ≤ (∫ x, cap x * max 0 (score s w row x) ∂μ) := by
  have hz : ∀ x, max 0 (witness x - cap x) = 0 :=
    fun x => max_eq_left (sub_nonpos.mpr (hupper x))
  have hn := budget s w lo hi (fun _ => 0) row witness cap hw hr
    (by simpa using hl) (by simpa using hu) hc (by simp [hz])
  simpa [hz,sub_nonpos] using hn
end

/-- Three factor exponents ordered from smallest to largest. -/
structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ
  lower : 93/1000 ≤ x
  xy : x ≤ y
  yz : y ≤ z
  total : x+y+z = 1

/-- A layer is specified in thousandths in both coordinates. -/
def steps : List (ℕ × ℕ) :=
  [(103,235),(113,158),(123,179),(133,201),(143,229),(153,261),
   (163,298),(173,343),(183,398),(193,463),(203,545),(213,270)]

noncomputable def reward (x : ℝ) (w : ℕ × ℕ) : ℕ :=
  if (w.1:ℝ)/1000 ≤ x then w.2 else 0

noncomputable def layers (x : ℝ) : ℝ :=
  (5020 + ((steps.map (reward x)).sum : ℝ))/1000

noncomputable def density (t : Triple) : ℝ :=
  layers t.x + if t.x+t.y ≤ 196/1000 then 4/5 else 0

lemma reward_le (x : ℝ) (s : List (ℕ × ℕ)) :
    (s.map (reward x)).sum ≤ (s.map Prod.snd).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by unfold reward; split <;> omega) ih

lemma layer_range (x : ℝ) : 5 ≤ layers x ∧ layers x ≤ 43/5 := by
  have h : ((steps.map (reward x)).sum : ℝ) ≤ 3580 := by
    exact_mod_cast ((reward_le x steps).trans (by decide : (steps.map Prod.snd).sum ≤ 3580))
  unfold layers
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) (steps.map (reward x)).sum]
  · linarith

lemma low_reward (x : ℝ) (hx : x < 103/1000) (s : List (ℕ × ℕ))
    (hs : ∀ a∈s,103 ≤ a.1) : (s.map (reward x)).sum = 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha : (103:ℝ) ≤ a.1 := by exact_mod_cast (hs a (by simp))
    have hu : ¬ (a.1:ℝ)/1000 ≤ x := by linarith
    rw [List.map_cons,List.sum_cons,reward,ite_eq_right hu,zero_add]
    exact ih (fun b hb => hs b (by simp [hb]))

theorem envelope (t : Triple) : 5 ≤ density t ∧ density t ≤ 43/5 := by
  unfold density
  by_cases hp : t.x+t.y ≤ 196/1000
  · have hx : t.x < 103/1000 := by linarith only [t.xy,hp]
    rw [ite_eq_left hp,layers,low_reward _ hx steps (by decide)]
    norm_num
  · rw [ite_eq_right hp,add_zero]
    exact layer_range _

theorem origin : (43/5:ℝ) < 4*(817/1000)/(817/1000-1/2) ∧
    (817/1000:ℝ)*(513/1000) < 42/100 := by norm_num

theorem moving : (43/5:ℝ) < 4/(697/800-1/2) ∧
    (697/800:ℝ)-1/2 < 42/100 := by norm_num

#print axioms budget
#print axioms no_go
#print axioms envelope
#print axioms origin
#print axioms moving
end ChenLP
