/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterGreedy
import ShortIntervalChenAsterMovingFour
/-! A movable choice of genuine integer factors. No fixed bound on
the number of prime factors is assumed. -/
namespace ChenAster.Dense
open ChenAster.Greedy ChenAster.Peel ChenAster.Cone
open ChenAster.Moving (once)
open ChenAster.Triple (price)
set_option maxHeartbeats 1200000

variable {a b d x t : ℝ} {N q : ℕ}

def covers (N q : ℕ) (a b : ℝ) : Prop :=
  ∃ X T : ℕ, X*T ∣ q ∧
    let x := wt N X
    let d := wt N q
    let y := d-x
    let t := wt N T
    1/50 ≤ y ∧ 1/100 ≤ t ∧
      (once a b d x t ∨ room b a x y y y)

lemma origin_low (hd : 4084/10000 ≤ d) (hu : d ≤ 4135/10000)
    (ha : 3000/10000 ≤ a) (hb : 81699/100000 ≤ a+b) (ha' : a ≤ 3630/10000)
    (hx : a-122/10000 ≤ x) (hx' : x ≤ a-2/10000)
    (ht : 240/10000 ≤ t) (ht' : t ≤ 360/10000) :
    once a b d x t := by
  refine ⟨by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma origin_high (hd : 4084/10000 ≤ d) (hu : d ≤ 4135/10000)
    (ha : 3630/10000 ≤ a) (hb : 81699/100000 ≤ a+b) (hm : a ≤ b)
    (hx : 3508/10000 ≤ x) (hx' : x ≤ 3628/10000) :
    room b a x (d-x) (d-x) (d-x) := by
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases h : 0 ≤ x+(d-x)+(d-x)-a
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left (le_of_not_ge h)]
  linarith

theorem origin_covers (hq : Squarefree q)
    (hd : 4084/10000 ≤ wt N q) (hu : wt N q ≤ 4135/10000)
    (ha : 3000/10000 ≤ a) (hb : 81699/100000 ≤ a+b) (hm : a ≤ b)
    (hs : heavy q.primeFactors (wt N) (120/10000) ≤ 2878/10000) :
    covers N q a b := by
  let m := min a (3630/10000)
  have hm₁ : 3000/10000 ≤ m := le_min ha (by norm_num)
  have hm₂ : m ≤ 3630/10000 := min_le_right _ _
  obtain ⟨X,T,hXT,hx,hx',ht,ht'⟩ := divisors (N:=N) (x:=m-122/10000) (t:=240/10000)
    hq (by norm_num : (0:ℝ) ≤ 120/10000) (by linarith) (by norm_num) (by linarith)
  refine ⟨X,T,hXT,?_⟩
  dsimp only
  refine ⟨by linarith,by linarith,?_⟩
  rcases le_total a (3630/10000) with he|he
  · have me : m=a := min_eq_left he
    exact Or.inl (origin_low hd hu ha hb he (by linarith) (by linarith) ht (by linarith))
  have me : m=3630/10000 := min_eq_right he
  exact Or.inr (origin_high hd hu he hb hm (by linarith) (by linarith))

lemma moving_low (hd : 3712/10000 ≤ d) (hu : d ≤ 3750/10000)
    (ha : 2461/10000 ≤ a) (hb : 74240/100000 ≤ a+b) (ha' : a ≤ 3300/10000)
    (hx : a-66/10000 ≤ x) (hx' : x ≤ a-2/10000)
    (ht : 180/10000 ≤ t) (ht' : t ≤ 244/10000) :
    once a b d x t := by
  refine ⟨by linarith,?_⟩
  intro e he
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma moving_high (hd : 3712/10000 ≤ d) (hu : d ≤ 3750/10000)
    (ha : 3300/10000 ≤ a) (hb : 74240/100000 ≤ a+b) (hm : a ≤ b)
    (hx : 3234/10000 ≤ x) (hx' : x ≤ 3298/10000) :
    room b a x (d-x) (d-x) (d-x) := by
  refine ⟨by linarith,by linarith,?_⟩
  unfold price
  by_cases h : 0 ≤ x+(d-x)+(d-x)-a
  · rw [max_eq_right h]
    linarith
  rw [max_eq_left (le_of_not_ge h)]
  linarith

theorem moving_covers (hq : Squarefree q)
    (hd : 3712/10000 ≤ wt N q) (hu : wt N q ≤ 3750/10000)
    (ha : 2461/10000 ≤ a) (hb : 74240/100000 ≤ a+b) (hm : a ≤ b)
    (hs : heavy q.primeFactors (wt N) (64/10000) ≤ 2395/10000) :
    covers N q a b := by
  let m := min a (3300/10000)
  have hm₁ : 2461/10000 ≤ m := le_min ha (by norm_num)
  have hm₂ : m ≤ 3300/10000 := min_le_right _ _
  obtain ⟨X,T,hXT,hx,hx',ht,ht'⟩ := divisors (N:=N) (x:=m-66/10000) (t:=180/10000)
    hq (by norm_num : (0:ℝ) ≤ 64/10000) (by linarith) (by norm_num) (by linarith)
  refine ⟨X,T,hXT,?_⟩
  dsimp only
  refine ⟨by linarith,by linarith,?_⟩
  rcases le_total a (3300/10000) with he|he
  · have me : m=a := min_eq_left he
    exact Or.inl (moving_low hd hu ha hb he (by linarith) (by linarith) ht (by linarith))
  have me : m=3300/10000 := min_eq_right he
  exact Or.inr (moving_high hd hu he hb hm (by linarith) (by linarith))

variable {h u v w z : ℝ}

theorem origin_three (hd : 4084/10000 ≤ d) (hu : d ≤ 4135/10000)
    (hh : 81699/100000 ≤ h) (h₁ : u≤v) (h₂ : v≤w)
    (hs : u+v+w+z=h) (hz : 0 ≤ z) (hw : w+z≤3/10) :
    let cost:=2*d-h+z
    cost+1/10000 ≤ (d-w)/2 ∧ cost+1/10000 ≤ d/4 ∧
    cost+1/10000 ≤ (2*d-u-v)/2-d/4 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms origin_covers
#print axioms moving_covers
#print axioms origin_three
end ChenAster.Dense

namespace ChenAster.Moving

variable {h d σ₀ u v w t : ℝ}

noncomputable def denseLoss (d h σ₀ t : ℝ) := 2*d-h+σ₀+5*t/2

theorem dense_small (hd : d≤3750/10000) (ht : t≤4/100)
    (hl : t+8712/10000≤h)
    (hs : 2*σ₀≤3*τ h-h) :
    denseLoss d h σ₀ t ≤ -(2/1000) := by
  unfold τ at hs
  unfold denseLoss
  linarith

theorem dense_large (hd : d≤3750/10000) (hn : 3712/10000≤d)
    (hh : h≤100001/100000) (ht : 4/100<t)
    (hl : t+8712/10000≤h) (hs : 2*σ₀≤3*τ h-h)
    (hz : 0≤σ₀) (hu : u≤v) (hv : v≤w) (hw : w+σ₀≤τ h) (he : u+v+w+σ₀=h) :
    let U:=d+t-u
    let B:=2*(d+t)-v-w
    let V:=1/50
    let E:=denseLoss d h σ₀ t
    35/1000≤d+t-w ∧ E+1/1000 ≤ (U+σ₀+V)/2 ∧
    E+2/1000 ≤ d/4+t/2-V ∧ E+4/1000 ≤ B/2-d/4+t/2-V ∧
    E+8/100 ≤ (U+σ₀+V+B)/2-d/4 := by
  unfold τ at hs hw
  dsimp only [denseLoss]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms dense_small
#print axioms dense_large
end ChenAster.Moving
