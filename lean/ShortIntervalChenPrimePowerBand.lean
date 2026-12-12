/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenPrimePowerBand
open Finset Real
open scoped Classical

noncomputable def powers (N : ℕ) (T : ℝ) := (Icc 1 N).filter
  (fun n : ℕ => IsPrimePow n ∧ ¬n.Prime ∧ T^2≤(n:ℝ))

def rows (L R A₁ A₂ n : ℕ) := (Ioc A₁ A₂).filter (fun m => L < m*n ∧ m*n≤R)

lemma row_upper {L R n : ℕ} (hLR : L≤R) (hn : 0 < n) (A₁ A₂ : ℕ) :
    ((rows L R A₁ A₂ n).card:ℝ) ≤ ((R-L:ℕ):ℝ)/n+1 := by
  have hsub : rows L R A₁ A₂ n⊆Ioc (L/n) (R/n) := by
    intro m hm
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hm
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hn).mpr hl,(Nat.le_div_iff_mul_le hn).mpr hr⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ioc] at hc
  have hd : L/n≤R/n := Nat.div_le_div_right hLR
  have hmul := Nat.mul_le_mul_right n hc
  have hinterval := Nat.sub_add_cancel hd
  have hmult := congrArg (fun z : ℕ => z*n) hinterval
  change (R/n-L/n+L/n)*n=(R/n)*n at hmult
  rw [Nat.add_mul] at hmult
  have hll := Nat.div_add_mod L n
  have hlr := Nat.mod_lt L hn
  have hrr := Nat.div_mul_le_self R n
  rw [Nat.mul_comm n (L/n)] at hll
  have hc' : (rows L R A₁ A₂ n).card*n ≤ R-L+n := by omega
  have hcR : ((rows L R A₁ A₂ n).card:ℝ)*n ≤ ((R-L:ℕ):ℝ)+n := by exact_mod_cast hc'
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  field_simp
  linarith only [hcR]

/-- The covering rectangle is the prime/base-power argument used in the
community module B13FarInnerArithmeticCuts, restricted here to the actual tail. -/
lemma cover {N : ℕ} {T : ℝ} :
    powers N T ⊆ (((Icc 1 N.sqrt ×ˢ Icc 1 (Nat.log 2 N)).filter
      (fun v : ℕ×ℕ => 2≤v.2 ∧ T^2≤((v.1^v.2:ℕ):ℝ))).image (fun v => v.1^v.2)) := by
  intro n hn
  obtain ⟨hN,hpow,hprime,hT⟩ := mem_filter.mp hn
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff n).mp hpow
  have hk2 : 2≤k := by
    by_contra! h
    have h1 : k=1 := by omega
    exact hprime (by simpa [←he,h1] using hp)
  have hcap : p^k≤N := he ▸ (mem_Icc.mp hN).2
  have hs := Nat.le_sqrt'.mpr ((pow_le_pow_right₀ hp.one_le hk2).trans hcap)
  have he2 := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left hp.two_le _).trans hcap)
  exact mem_image.mpr ⟨(p,k),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp.one_le,hs⟩,mem_Icc.mpr ⟨hk,he2⟩⟩,hk2,by simpa [he] using hT⟩,he⟩

theorem tail (N L R A₁ A₂ : ℕ) (T : ℝ) (hT : 0<T) (hLR : L≤R) :
    (∑ n∈powers N T,((rows L R A₁ A₂ n).card:ℝ)) ≤
      (Nat.log 2 N:ℝ)*((((R-L:ℕ):ℝ)/T)*(harmonic N.sqrt:ℝ)+N.sqrt) := by
  let P := Icc 1 N.sqrt ×ˢ Icc 1 (Nat.log 2 N)
  let U := P.filter (fun v : ℕ×ℕ => 2≤v.2 ∧ T^2≤((v.1^v.2:ℕ):ℝ))
  let g (n : ℕ) := ((rows L R A₁ A₂ n).card:ℝ)
  let B (p : ℕ) := (((R-L:ℕ):ℝ)/T)*(p:ℝ)⁻¹+1
  have hpos (p : ℕ) : 0≤B p := by unfold B; positivity
  have hbound (v : ℕ×ℕ) (hv : v∈U) : g (v.1^v.2) ≤ B v.1 := by
    obtain ⟨hP,h2,ht⟩ := mem_filter.mp hv
    have hp := (mem_Icc.mp (mem_product.mp hP).1).1
    have hpp := pow_le_pow_right₀ hp h2
    have hp0 : 0 < v.1 := hp
    have hnon := pow_pos hp0 v.2
    have hppR : (v.1:ℝ)^2≤((v.1^v.2:ℕ):ℝ) := by exact_mod_cast hpp
    have ht2 := mul_le_mul hppR ht (sq_nonneg _) (Nat.cast_nonneg _)
    have hmul : (v.1:ℝ)*T≤((v.1^v.2:ℕ):ℝ) := by
      apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp
      nlinarith only [ht2]
    have hrec := div_le_div_of_nonneg_left (Nat.cast_nonneg (R-L)) (by positivity : 0<(v.1:ℝ)*T) hmul
    have hh := row_upper hLR hnon A₁ A₂
    unfold g B
    rw [show (((R-L:ℕ):ℝ)/T)*(v.1:ℝ)⁻¹=((R-L:ℕ):ℝ)/((v.1:ℝ)*T) by ring]
    linarith only [hh,hrec]
  calc
    _ ≤ ∑ n∈U.image (fun v => v.1^v.2),g n :=
      sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ v∈U,g (v.1^v.2) := sum_image_le_of_nonneg (fun _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ v∈U,B v.1 := sum_le_sum hbound
    _ ≤ ∑ v∈P,B v.1 := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun v _ _ => hpos v.1)
    _ = _ := by
      unfold P B
      rw [sum_product] at ⊢
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_one_sub_one,←mul_sum,sum_add_distrib,←mul_sum]
      simp [harmonic_eq_sum_Icc]

end ChenPrimePowerBand
#print axioms ChenPrimePowerBand.tail
