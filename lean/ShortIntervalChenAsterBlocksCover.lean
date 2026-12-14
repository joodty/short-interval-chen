/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAsterBlocks
import ShortIntervalChenAsterBlockMargins

/-! Certificates for both short intervals. T and U can overlap,
since their copies are used in different columns of the second moment. -/
namespace ChenAster.Blocks
open Finset ChenAster.Peel ChenAster.Cone
open scoped Classical
set_option maxHeartbeats 2400000
variable {I : Finset ℕ} {w : ℕ → ℝ} {a b : ℝ} {N q : ℕ}

def choices (I : Finset ℕ) (w : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∃ Y ⊆ I, ∃ T ⊆ Y, ∃ U ⊆ Y,
    let d := ∑ i ∈ I,w i
    let x := ∑ i ∈ I \ Y,w i
    let y := ∑ i ∈ Y,w i
    1/50 ≤ y ∧ (step a b d x (∑ i ∈ T,w i) (∑ i ∈ U,w i) ∨
      room b a x y y y)

def actual (N q : ℕ) (a b : ℝ) : Prop :=
  ∃ X Y T U : ℕ, X*Y=q ∧ T∣Y ∧ U∣Y ∧ 1/50 ≤ wt N Y ∧
    (step a b (wt N q) (wt N X) (wt N T) (wt N U) ∨
      room b a (wt N X) (wt N Y) (wt N Y) (wt N Y))

theorem convertChoices (hq : Squarefree q)
    (hc : choices q.primeFactors (wt N) a b) : actual N q a b := by
  obtain ⟨Y,hY,T,hT,U,hU,ha⟩ := hc
  dsimp only at ha
  let X := q.primeFactors \ Y
  have hX : X ⊆ q.primeFactors := sdiff_subset
  have he := weigh (d:=q) (s:=q.primeFactors) (Subset.refl _) N
  rw [Nat.prod_primeFactors_of_squarefree hq] at he
  refine ⟨∏ i ∈ X,i,∏ i ∈ Y,i,∏ i ∈ T,i,∏ i ∈ U,i,?_,
    prod_dvd_prod_of_subset T Y id hT,prod_dvd_prod_of_subset U Y id hU,?_⟩
  · unfold X
    rw [prod_sdiff hY,Nat.prod_primeFactors_of_squarefree hq]
  rw [weigh hY N,weigh (hT.trans hY) N,weigh (hU.trans hY) N,weigh hX N,he]
  exact ha

theorem origin_choices
    (hn : ∀ i ∈ I, 0 ≤ w i)
    (hs : split I w (664/100000) (29490/100000) (6400/100000))
    (hd : 40840/100000 ≤ ∑ i ∈ I,w i) (hu : (∑ i ∈ I,w i) ≤ 41750/100000)
    (ha : 29500/100000 ≤ a) (hb : 81699/100000 ≤ a+b) (hab : a ≤ b) :
    choices I w a b := by
  by_cases high : 36700/100000 ≤ a
  · obtain ⟨Y,hY,h₁,h₂⟩ := chooseHigh (m:=36690/100000) hs (by norm_num)
      (by norm_num) (by linarith)
    have he := sum_sdiff hY (f:=w)
    refine ⟨Y,hY,∅,empty_subset _,∅,empty_subset _,?_,Or.inr ?_⟩
    · linarith
    have hv := origin_end (x:=∑ i ∈ I \ Y,w i) hu hb hab
      (by linarith) (by linarith) (by linarith)
    rw [show (∑ i ∈ I,w i)-(∑ i ∈ I \ Y,w i) = (∑ i ∈ Y,w i) by linarith] at hv
    exact hv
  obtain ⟨Y,hY,hcases⟩ := selectPool (m:=a-1/10000) hs hn (by norm_num)
    (by norm_num) (by linarith) (by linarith)
  have he := sum_sdiff hY.1 (f:=w)
  rcases hcases with ⟨hx,hx'⟩|⟨hx,hy⟩
  · by_cases low : a ≤ 31000/100000
    · obtain ⟨T,hT,U,hU,ht,ht',hu₁,hu₂⟩ := parts (t:=2485/100000) (u:=2750/100000)
        hY (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      refine ⟨Y,hY.1,T,hT,U,hU,?_,Or.inl ?_⟩
      · linarith
      exact origin_step hd hu ha hb (by linarith) hx' ht (by linarith) hu₁ (by linarith) low
    obtain ⟨T,hT,ht,ht'⟩ := subset_window Y w (lo:=2485/100000) (hi:=6400/100000)
      (by norm_num) (by norm_num) (by linarith : 2485/100000 ≤ ∑ i ∈ Y,w i) hY.2.1
    refine ⟨Y,hY.1,T,hT,∅,empty_subset _,?_,Or.inl ?_⟩
    · linarith
    rw [sum_empty]
    exact origin_middle hd hu (by linarith) hb (by linarith) hx' ht ht' (by linarith)
  refine ⟨Y,hY.1,∅,empty_subset _,∅,empty_subset _,?_,Or.inr ?_⟩
  · linarith
  have hv := origin_end hu hb hab hx (by linarith) (by linarith)
  rw [show (∑ i ∈ I,w i)-(∑ i ∈ I \ Y,w i) = (∑ i ∈ Y,w i) by linarith] at hv
  exact hv

theorem origin_actual (hN : 1 ≤ N) (hq : Squarefree q)
    (hs : split q.primeFactors (wt N) (664/100000) (29490/100000) (6400/100000))
    (hd : 40840/100000 ≤ wt N q) (hu : wt N q ≤ 41750/100000)
    (ha : 29500/100000 ≤ a) (hb : 81699/100000 ≤ a+b) (hab : a ≤ b) :
    actual N q a b := by
  have he := weigh (d:=q) (s:=q.primeFactors) (Subset.refl _) N
  rw [Nat.prod_primeFactors_of_squarefree hq] at he
  refine convertChoices hq (origin_choices ?_ hs (hd.trans he.le) (he.ge.trans hu) ha hb hab)
  intro i hi
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hi).one_le))
    (Real.log_nonneg (by exact_mod_cast hN))

theorem moving_choices
    (hn : ∀ i ∈ I, 0 ≤ w i)
    (hs : split I w (419/100000) (25800/100000) (6300/100000))
    (hd : 37120/100000 ≤ ∑ i ∈ I,w i) (hu : (∑ i ∈ I,w i) ≤ 37900/100000)
    (ha : 25810/100000 ≤ a) (hb : 74240/100000 ≤ a+b) (hab : a ≤ b) :
    choices I w a b := by
  by_cases high : 33600/100000 ≤ a
  · obtain ⟨Y,hY,h₁,h₂⟩ := chooseHigh (m:=33590/100000) hs (by norm_num)
      (by norm_num) (by linarith)
    have he := sum_sdiff hY (f:=w)
    refine ⟨Y,hY,∅,empty_subset _,∅,empty_subset _,?_,Or.inr ?_⟩
    · linarith
    have hv := moving_end (x:=∑ i ∈ I \ Y,w i) hu hb hab
      (by linarith) (by linarith) (by linarith)
    rw [show (∑ i ∈ I,w i)-(∑ i ∈ I \ Y,w i) = (∑ i ∈ Y,w i) by linarith] at hv
    exact hv
  obtain ⟨Y,hY,hcases⟩ := selectPool (m:=a-1/10000) hs hn (by norm_num)
    (by norm_num) (by linarith) (by linarith)
  have he := sum_sdiff hY.1 (f:=w)
  rcases hcases with ⟨hx,hx'⟩|⟨hx,hy⟩
  · by_cases low : a ≤ 27100/100000
    · obtain ⟨T,hT,U,hU,ht,ht',hu₁,hu₂⟩ := parts (t:=1999/100000) (u:=2392/100000)
        hY (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      refine ⟨Y,hY.1,T,hT,U,hU,?_,Or.inl ?_⟩
      · linarith
      exact moving_step hd hu ha hb (by linarith) hx' ht (by linarith) hu₁ (by linarith) low
    obtain ⟨T,hT,ht,ht'⟩ := subset_window Y w (lo:=1999/100000) (hi:=6300/100000)
      (by norm_num) (by norm_num) (by linarith : 1999/100000 ≤ ∑ i ∈ Y,w i) hY.2.1
    refine ⟨Y,hY.1,T,hT,∅,empty_subset _,?_,Or.inl ?_⟩
    · linarith
    rw [sum_empty]
    exact moving_middle hd hu (by linarith) hb (by linarith) hx' ht ht' (by linarith)
  refine ⟨Y,hY.1,∅,empty_subset _,∅,empty_subset _,?_,Or.inr ?_⟩
  · linarith
  have hv := moving_end hu hb hab hx (by linarith) (by linarith)
  rw [show (∑ i ∈ I,w i)-(∑ i ∈ I \ Y,w i) = (∑ i ∈ Y,w i) by linarith] at hv
  exact hv

theorem moving_actual (hN : 1 ≤ N) (hq : Squarefree q)
    (hs : split q.primeFactors (wt N) (419/100000) (25800/100000) (6300/100000))
    (hd : 37120/100000 ≤ wt N q) (hu : wt N q ≤ 37900/100000)
    (ha : 25810/100000 ≤ a) (hb : 74240/100000 ≤ a+b) (hab : a ≤ b) :
    actual N q a b := by
  have he := weigh (d:=q) (s:=q.primeFactors) (Subset.refl _) N
  rw [Nat.prod_primeFactors_of_squarefree hq] at he
  refine convertChoices hq (moving_choices ?_ hs (hd.trans he.le) (he.ge.trans hu) ha hb hab)
  intro i hi
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hi).one_le))
    (Real.log_nonneg (by exact_mod_cast hN))

#print axioms origin_actual
#print axioms moving_actual
end ChenAster.Blocks
