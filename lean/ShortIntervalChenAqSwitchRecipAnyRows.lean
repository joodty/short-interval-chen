/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipTranspose

/-! Prepare both Type I terms. Keep all possible factors up to W,
without changing the cutoff U V in the convolution coefficient. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenAtlasV ChenNovaVaughan ChenAqUnit
open scoped Classical ArithmeticFunction.Moebius
set_option maxHeartbeats 1400000
noncomputable section

def batch (N q L R : ℕ) (X : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ p∈X, a p * ∑ b∈Ioc (L/p) (R/p), row N q (p*b)

theorem log_error {N q L R U V₀ : ℕ} (hl : L≤R) (he : R≤N)
    (hq : 0<q) (hn : q.Coprime N) (hu : U≤V₀) :
    |box L R 0 (min U R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) (row N q)| ≤
      2*V₀*Real.log N := by
  simp only [ChenNovaVaughan.box,Nat.zero_max]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p∈Ioc 0 (min U R), Real.log N*2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hpr⟩ := mem_Ioc.mp hp
      have hp' : 0 < R/p := Nat.div_pos (hpr.trans (min_le_right _ _)) hp
      apply (log_row_bound (row N q) 2 hl (fun t _ ht =>
        uniform_row _ _ _ _ _ hq hn ht ((Nat.mul_div_le R p).trans he))).trans
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity)
        (Nat.cast_le.mpr ((Nat.div_le_self R p).trans he))) (by norm_num)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      have hL := Real.log_natCast_nonneg N
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((min_le_left U R).trans hu))
        (show 0 ≤ Real.log N*2 by positivity)).trans_eq (by ring)

theorem extend_batch (N q L : ℕ) {R U V W : ℕ} (hd : U*V≤W) (hw : W≤R) :
    box L R 0 (min (U*V) R) 0 (alpha U V) (fun _ => 1) (row N q) =
      batch N q L R (Ioc 0 W) (alpha U V) := by
  simp only [ChenNovaVaughan.box,Nat.zero_max,mul_one,←sum_mul,batch,min_eq_left (hd.trans hw)]
  have hs : Ioc 0 (U*V) ⊆ Ioc 0 W := fun p hp =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2.trans hd⟩
  apply Eq.trans _ (sum_subset hs (f:=fun p =>
      alpha U V p * ∑ b∈Ioc (L/p) (R/p), row N q (p*b)) ?_)
  · exact sum_congr rfl (fun _ _ => mul_comm _ _)
  · intro p hp h
    rw [mem_Ioc] at hp h
    rw [alpha_zero (show U*V<p by omega),zero_mul]

theorem alpha_le {N U V p : ℕ} (hp : 0<p) (hn : p≤N) :
    |alpha U V p| ≤ Real.log N :=
  (alpha_bound _ _ _).trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hn))

theorem missing {N q L R U V : ℕ} {X : Finset ℕ} (hl : L≤R) (he : R≤N)
    (hq : 0<q) (hn : q.Coprime N) (hx : X ⊆ Ioc 0 N) :
    |batch N q L R X (alpha U V)| ≤ 2*X.card*Real.log N := by
  unfold batch
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p∈X, Real.log N*2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hpn⟩ := mem_Ioc.mp (hx hp)
      rw [abs_mul]
      exact mul_le_mul (alpha_le hp hpn) (uniform_row _ _ _ _ _ hq hn
        (Nat.div_le_div_right hl) ((Nat.mul_div_le R p).trans he))
        (abs_nonneg _) (Real.log_natCast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem omitted_card {V₀ W : ℕ} {X : Finset ℕ} (hk : V₀≤W) (hx : X ⊆ Ioc V₀ W) :
    (Ioc 0 W \ X).card = V₀ + (Ioc V₀ W \ X).card := by
  have hs : X ⊆ Ioc 0 W := by
    intro p hp
    obtain ⟨hp,hpw⟩ := mem_Ioc.mp (hx hp)
    exact mem_Ioc.mpr ⟨by omega,hpw⟩
  have hc := card_le_card hx
  rw [card_sdiff_of_subset hs,card_sdiff_of_subset hx,Nat.card_Ioc,Nat.card_Ioc]
  rw [Nat.card_Ioc] at hc
  omega

#print axioms log_error
#print axioms extend_batch
#print axioms missing
#print axioms omitted_card
end
end ChenAqRecip
