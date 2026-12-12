/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasTree

namespace ChenTensor
open Finset
open scoped Classical
set_option maxHeartbeats 1000000


variable {R S X Y : Finset ℕ} {F : MatrixR} {w : ℕ→ℝ} {B : ℝ} {k : ℕ}

lemma staircase_lt (x y : ℕ→ℕ) (h : rectCost R S (fun r m => x r < y m) F w B)
    (hw : ∀ i, 0≤w i) (hb : 0≤B) (hk : S.card < 2^k) :
    total R S (mask F (fun r m => x r < y m)) ≤ k*B*fee w R S := by
  let t := rank S y
  have ht (i : ℕ) : 0 ≤ t i ∧ t i < 0+2^k :=
    ⟨Nat.zero_le _,by rw [zero_add];exact (card_filter_le _ _).trans_lt hk⟩
  have ha : rectCost R S (fun r m => t (x r)<t (y m)) F w B := by
    intro X hx Y hy hd
    exact h X hx Y hy (fun r hr m hm => (rank_lt (hy hm) y _).mp (hd r hr m hm))
  apply le_trans _ (staircase ha hw hb k 0 (fun _ _ => ht _) (fun _ _ => ht _))
  apply le_of_eq
  apply total_congr
  intro r hr m hm
  have hg : t (x r)<t (y m) ↔ x r<y m := rank_lt hm y _
  unfold mask
  split_ifs <;> tauto

lemma swap_total (R S : Finset ℕ) (F : MatrixR) :
    total R S F = total S R (fun m r => F r m) := sum_comm

lemma staircase_gt (x y : ℕ→ℕ) (h : rectCost R S (fun r m => y m < x r) F w B)
    (hw : ∀ i, 0≤w i) (hb : 0≤B) (hk : R.card < 2^k) :
    total R S (mask F (fun r m => y m < x r)) ≤ k*B*fee w R S := by
  have ht : rectCost S R (fun m r => y m<x r) (fun m r => F r m) w B := by
    intro Y hy X hx hd
    rw [swap_total,fee,add_comm]
    exact h X hx Y hy (fun r hr m hm => hd m hm r hr)
  rw [swap_total,fee,add_comm]
  exact staircase_lt y x ht hw hb hk

lemma peel_gt {P : ℕ→ℕ→Prop} (x y : ℕ→ℕ)
    (h : rectCost R S (fun r m => y m < x r ∧ P r m) F w B)
    (hw : ∀ i, 0≤w i) (hb : 0≤B) (hk : R.card < 2^k) :
    rectCost R S P (mask F (fun r m => y m < x r)) w (k*B) := by
  intro X hx Y hy hp
  apply staircase_gt x y _ hw hb ((card_le_card hx).trans_lt hk)
  intro X' hx' Y' hy' ho
  apply h X' (hx'.trans hx) Y' (hy'.trans hy)
  exact fun r hr m hm => ⟨ho r hr m hm,hp r (hx' hr) m (hy' hm)⟩

#print axioms peel_gt
end ChenTensor
