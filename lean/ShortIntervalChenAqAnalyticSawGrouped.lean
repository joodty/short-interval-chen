/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasGram

/-! Localize the larger variable first, so that only close pairs enter the
correlation estimate. The first bound retains the actual cardinality of X. -/
namespace ChenAqSaw
open Finset Real
open scoped Classical
set_option maxHeartbeats 1600000

def bin (X : Finset ℕ) (P T j : ℕ) : Finset ℕ :=
  X.filter (fun p : ℕ => (p-P)/T=j)

variable {Q X : Finset ℕ} {F : ℕ→ℕ→ℂ} {A P T J : ℕ} {M : ℝ}

lemma bin_sum {R : Type} [AddCommMonoid R] (ht : 0<T) (hj : P≤J*T)
    (hx : X⊆Ico A (A+P)) (g : ℕ → R) :
    (∑ j∈range J, ∑ p∈bin X A T j, g p) = ∑ p∈X, g p := by
  apply sum_fiberwise_of_maps_to
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp (hx hp)
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (by omega))

lemma bin_bound (ht : 0<T) (hx : X⊆Ico A (A+P)) (j : ℕ) :
    bin X A T j ⊆ Ico (A+j*T) (A+j*T+T) := by
  intro p hp
  obtain ⟨hpx,he⟩ := mem_filter.mp hp
  have hl := (mem_Ico.mp (hx hpx)).1
  have h1 := (Nat.le_div_iff_mul_le ht).mp he.ge
  have h2 := (Nat.div_lt_iff_lt_mul ht).mp (show (p-A)/T<j+1 by omega)
  rw [Nat.succ_mul] at h2
  exact mem_Ico.mpr ⟨by omega,by omega⟩

lemma bin_card (ht : 0<T) (hx : X⊆Ico A (A+P)) (j : ℕ) :
    (bin X A T j).card ≤ T := by
  apply (card_le_card (bin_bound ht hx j)).trans
  rw [Nat.card_Ico]
  omega

lemma bin_l1 (hm : 0≤M) (ht : 0<T) (hx : X⊆Ico A (A+P))
    (hu : ∀ p∈X, ∀ q∈Q, ‖F p q‖≤1)
    (h : ∀ p∈X, ∀ s∈X, p≠s → p≤ s+T → s≤ p+T → ‖ChenAtlasWeil.pair Q F p s‖≤M)
    (j : ℕ) :
    (∑ q∈Q, ‖∑ p∈bin X A T j, F p q‖)^2 ≤
      (Q.card:ℝ)*((bin X A T j).card*(Q.card+T*M)) := by
  have hs : bin X A T j ⊆ X := filter_subset _ _
  have hh (p) (hp : p∈bin X A T j) (s) (hS : s∈bin X A T j) (hne : p≠s) :
      ‖ChenAtlasWeil.pair Q F p s‖≤M := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp (bin_bound ht hx j hp)
    obtain ⟨h3,h4⟩ := mem_Ico.mp (bin_bound ht hx j hS)
    exact h p (hs hp) s (hs hS) hne (by omega) (by omega)
  apply (ChenAtlasWeil.l1 hm (fun p hp => hu p (hs hp)) hh).trans
  have hc := bin_card ht hx j
  gcongr

lemma grouped_mass (hm : 0≤M) (ht : 0<T) (hj : P≤J*T) (hx : X⊆Ico A (A+P))
    (hu : ∀ p∈X, ∀ q∈Q, ‖F p q‖≤1)
    (h : ∀ p∈X, ∀ s∈X, p≠s → p≤ s+T → s≤ p+T → ‖ChenAtlasWeil.pair Q F p s‖≤M) :
    (∑ q∈Q, ‖∑ p∈X,F p q‖)^2 ≤
      (J:ℝ)*(Q.card*((X.card:ℝ)*(Q.card+T*M))) := by
  let G (j : ℕ) := ∑ q∈Q, ‖∑ p∈bin X A T j, F p q‖
  have h1 : (∑ q∈Q, ‖∑ p∈X,F p q‖) ≤ ∑ j∈range J,G j := by
    unfold G
    rw [sum_comm (s:=range J)]
    apply sum_le_sum
    intro q _
    rw [←bin_sum ht hj hx (fun p => F p q)]
    exact norm_sum_le _ _
  have h2 := sum_mul_sq_le_sq_mul_sq (range J) (fun _ => (1:ℝ)) G
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range] at h2
  apply ((pow_le_pow_left₀ (by positivity) h1 2).trans h2).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (sum_le_sum fun j _ => bin_l1 hm ht hx hu h j).trans_eq
  have hc := bin_sum ht hj hx (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  rw [←mul_sum,←sum_mul,hc]

theorem grouped_interval (hm : 0≤M) (ht : 0<T) (hj : P≤J*T)
    (hx : X⊆Ico A (A+P)) (hu : ∀ p∈X, ∀ q∈Q, ‖F p q‖≤1)
    (h : ∀ p∈X, ∀ s∈X, p≠s → p≤ s+T → s≤ p+T → ‖ChenAtlasWeil.pair Q F p s‖≤M) :
    (∑ q∈Q, ‖∑ p∈X,F p q‖)^2 ≤
      (J:ℝ)^2*((Q.card:ℝ)*((T:ℝ)*(Q.card+T*M))) := by
  apply (grouped_mass hm ht hj hx hu h).trans
  have hc : X.card≤P := by
    apply (card_le_card hx).trans
    rw [Nat.card_Ico]
    omega
  have hd : (X.card:ℝ) ≤ (J:ℝ)*T := by exact_mod_cast hc.trans hj
  apply le_trans _ (show (J:ℝ)*(Q.card*((J:ℝ)*T*(Q.card+T*M))) = _ by ring).le
  gcongr

theorem grouped (hm : 0≤M) (ht : 0<T) (hj : P≤J*T) (_hj' : J*T≤2*P)
    (hx : X⊆Ico P (P+P)) (hu : ∀ p∈X, ∀ q∈Q, ‖F p q‖≤1)
    (h : ∀ p∈X, ∀ s∈X, p≠s → p≤ s+T → s≤ p+T → ‖ChenAtlasWeil.pair Q F p s‖≤M) :
    (∑ q∈Q, ‖∑ p∈X,F p q‖)^2 ≤
      (J:ℝ)^2*((Q.card:ℝ)*((T:ℝ)*(Q.card+T*M))) :=
  grouped_interval hm ht hj hx hu h

theorem grouped_initial (hm : 0≤M) (ht : 0<T) (hj : P≤J*T) (_hj' : J*T≤2*P)
    (hx : X⊆Icc 1 P) (hu : ∀ p∈X, ∀ q∈Q, ‖F p q‖≤1)
    (h : ∀ p∈X, ∀ s∈X, p≠s → p≤ s+T → s≤ p+T → ‖ChenAtlasWeil.pair Q F p s‖≤M) :
    (∑ q∈Q, ‖∑ p∈X,F p q‖)^2 ≤
      (J:ℝ)^2*((Q.card:ℝ)*((T:ℝ)*(Q.card+T*M))) := by
  have hs : X⊆Ico 1 (1+P) := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hx hp)
    exact mem_Ico.mpr ⟨hl,by omega⟩
  exact grouped_interval hm ht hj hs hu h

#print axioms grouped_mass
#print axioms grouped
#print axioms grouped_initial
end ChenAqSaw
