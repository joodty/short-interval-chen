/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticSawGrouped

/-! A scale-explicit L¹ bound using subgroup widths at least S².
The number of groups is chosen inside the proof. -/
namespace ChenAqSaw
open Finset Real
open scoped Classical
set_option maxHeartbeats 1500000

lemma choose_groups {W T : ℕ} (ht : 0<T) (hw : T≤W) :
    ∃ J : ℕ, W≤J*T ∧ J*T≤2*W := by
  refine ⟨W/T+1,?_⟩
  rw [Nat.succ_mul]
  have h1 := Nat.mod_lt W ht
  have h2 := Nat.div_add_mod W T
  rw [mul_comm T] at h2
  omega

lemma normalize {Y Q J T W D S M A : ℝ} (hq : 0≤Q) (hj : 0≤J)
    (ht : 0≤T) (hm : 0≤M) (hs : 1≤S) (ha : 1≤A)
    (hd : Q≤D) (hst : S^2≤T) (hjw : J*T≤2*W)
    (hM : M≤400*A*D/S^2) (hy : Y^2 ≤ J^2*(Q*(T*(Q+T*M)))) :
    Y ≤ 100*A*W*D/S := by
  have hs0 : 0<S := by linarith
  have ha0 : 0<A := by linarith
  have hd0 := hq.trans hd
  have hw : 0≤W := by linarith [mul_nonneg hj ht]
  have h1 : Q*S^2 ≤ T*(A*D) := by
    rw [mul_comm Q]
    exact mul_le_mul hst (hd.trans (le_mul_of_one_le_left hd0 ha)) hq ht
  have h2 : (Q+T*M)*S^2 ≤ 401*T*A*D := by
    have ht' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hs0)).mp hM) ht
    linarith only [h1,ht']
  apply (le_div_iff₀ hs0).mpr
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ J^2*(D*(T*(Q+T*M)))*S^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply hy.trans
      gcongr
    _ = J^2*D*T*((Q+T*M)*S^2) := by ring
    _ ≤ J^2*D*T*(401*T*A*D) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 401*A*(J*T)^2*D^2 := by ring
    _ ≤ 401*A*(2*W)^2*D^2 := by gcongr
    _ ≤ 401*A^2*(2*W)^2*D^2 := by
      have hsq : A≤A^2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
      nlinarith only [sq_nonneg (A*W*D)]

theorem scaled {Q X : Finset ℕ} {F : ℕ→ℕ→ℂ} {N D W T : ℕ} {S M : ℝ}
    (hs : 1≤S) (hd : Q.card≤D) (hx : X⊆Icc 1 W) (ht : S^2≤T) (hw : T≤W)
    (hm : 0≤M) (hM : M≤400*(3+4*Real.log N)*D/S^2)
    (hu : ∀ p∈X, ∀ q∈Q, ‖F p q‖≤1)
    (h : ∀ p∈X, ∀ s∈X, p≠s → p≤ s+T → s≤ p+T → ‖ChenAtlasWeil.pair Q F p s‖≤M) :
    (∑ q∈Q, ‖∑ p∈X, F p q‖) ≤ 100*(3+4*Real.log N)*W*D/S := by
  have ht0 : 0<T := by
    exact_mod_cast (show (0:ℝ)<T by nlinarith)
  obtain ⟨J,hj,hj'⟩ := choose_groups ht0 hw
  exact normalize (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm hs
    (by linarith [Real.log_natCast_nonneg N]) (Nat.cast_le.mpr hd) ht (by exact_mod_cast hj')
    hM (grouped_initial hm ht0 hj hj' hx hu h)

#print axioms scaled
end ChenAqSaw
