/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-!
A finite Vaughan decomposition with two independent cutoffs.  All intervals
have an open left endpoint. The algebraic step uses the same convolution
factorization as B13BilateralVaughanReductionProof.vaughan_identity_real.
The regrouping here keeps the second large factor equal to a von Mangoldt
coefficient and restricts the first factor to the exact possible range.
-/
namespace ChenNovaVaughan
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1300000

noncomputable def short (X : ℕ) (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤X then g n else 0, by simp⟩

noncomputable def long (X : ℕ) (g : ArithmeticFunction ℝ) := g - short X g

theorem short_apply (X : ℕ) (g : ArithmeticFunction ℝ) (n : ℕ) :
    short X g n = if n≤X then g n else 0 := rfl

theorem long_apply (X : ℕ) (g : ArithmeticFunction ℝ) (n : ℕ) :
    long X g n = if X<n then g n else 0 := by
  change g n - short X g n = _
  rw [short_apply]
  by_cases h : n≤X
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),sub_self]
  · rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h),sub_zero]

/-- First coefficient of the Type I sum with constant inner weight. -/
noncomputable def alpha (U V : ℕ) : ArithmeticFunction ℝ :=
  short U (μ : ArithmeticFunction ℝ) * short V vonMangoldt

/-- First coefficient of the Type II sum. -/
noncomputable def beta (U : ℕ) : ArithmeticFunction ℝ :=
  long U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)

theorem identity (U V : ℕ) :
    vonMangoldt = short V vonMangoldt + short U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log
      - alpha U V * (ζ : ArithmeticFunction ℝ) + beta U * long V vonMangoldt := by
  let M := (μ : ArithmeticFunction ℝ)
  let Z := (ζ : ArithmeticFunction ℝ)
  let u := short U M
  let v := short V vonMangoldt
  have he : M*Z = 1 := coe_moebius_mul_coe_zeta
  rw [←vonMangoldt_mul_zeta]
  change vonMangoldt = v + u*(vonMangoldt*Z) - u*v*Z +
    ((M-u)*Z)*(vonMangoldt-v)
  calc
    _ = (M*Z)*vonMangoldt + (1-M*Z)*v := by rw [he]; ring
    _ = _ := by ring

theorem pointwise (U V n : ℕ) :
    vonMangoldt n = short V vonMangoldt n +
      (short U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n -
      (alpha U V * (ζ : ArithmeticFunction ℝ)) n +
      (beta U * long V vonMangoldt) n :=
  congrArg (fun g : ArithmeticFunction ℝ => g n) (identity U V)

lemma mu_le (n : ℕ) : |(μ n:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=n))

theorem alpha_zero {U V a : ℕ} (ha : U*V<a) : alpha U V a=0 := by
  rw [alpha,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  rw [short_apply,short_apply]
  by_cases h : x.1≤U
  · have hv : ¬x.2≤V := by
      intro hv
      have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
      apply ha.not_ge
      rw [←he]
      exact Nat.mul_le_mul h hv
    rw [ite_eq_right hv,mul_zero]
  · rw [ite_eq_right h,zero_mul]

theorem alpha_bound (U V a : ℕ) : |alpha U V a| ≤ Real.log a := by
  rw [alpha,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal'
    (fun d e => short U (μ : ArithmeticFunction ℝ) d * short V vonMangoldt e),
    ←vonMangoldt_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  rw [abs_mul,short_apply,short_apply,intCoe_apply]
  split_ifs <;> simp only [abs_zero,zero_mul,mul_zero,abs_of_nonneg vonMangoldt_nonneg]
  · exact mul_le_of_le_one_left vonMangoldt_nonneg (mu_le _)
  all_goals exact vonMangoldt_nonneg

theorem beta_sum (U a : ℕ) :
    beta U a = ∑ d∈a.divisors.filter (fun d => U<d), (μ d:ℝ) := by
  rw [beta,coe_mul_zeta_apply,sum_filter]
  simp only [long_apply,intCoe_apply]

theorem beta_zero {U a : ℕ} (ha : a≤U) : beta U a=0 := by
  rw [beta_sum]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hm,h⟩ := mem_filter.mp hd
  exact (h.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2)
    (Nat.dvd_of_mem_divisors hm)).trans ha)).elim

theorem beta_count (U a : ℕ) :
    |beta U a| ≤ ((a.divisors.filter (fun d => U<d)).card:ℝ) := by
  rw [beta_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using (sum_le_sum (s:=a.divisors.filter (fun d => U<d)) (fun d _ => mu_le d))

theorem beta_bound (U a : ℕ) : |beta U a| ≤ (a.divisors.card:ℝ) :=
  (beta_count U a).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

theorem beta_right (U a : ℕ) : |beta U a| ≤ ((a/(U+1):ℕ):ℝ) := by
  let T := a.divisors.filter (fun d => U<d)
  have hi : Set.InjOn (fun d => a/d) T := by
    intro d hd e he h
    have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have he' := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
    have ha := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp hd).1).2
    have hp := Nat.div_pos (Nat.le_of_dvd ha hd') (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
    change a/d = a/e at h
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [Nat.div_mul_cancel hd',h,Nat.div_mul_cancel he']
  have hs : T.image (fun d => a/d) ⊆ Icc 1 (a/(U+1)) := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hu⟩ := mem_filter.mp hd
    have ha := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hm))
      (Nat.pos_of_mem_divisors hm), Nat.div_le_div_left (show U+1≤d from hu) (by omega)⟩
  apply (beta_count U a).trans
  have hc := card_le_card hs
  rw [card_image_of_injOn hi,Nat.card_Icc] at hc
  apply Nat.cast_le.mpr
  simpa only [Nat.add_sub_cancel] using hc

theorem beta_left {U : ℕ} (hU : 1≤U) (a : ℕ) : |beta U a| ≤ (U:ℝ) := by
  by_cases h : a≤U
  · rw [beta_zero h,abs_zero]; positivity
  have ha : a≠1 := by omega
  have he : beta U = 1 - short U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) := by
    rw [beta,long,sub_mul,coe_moebius_mul_coe_zeta]
  rw [he]
  change |(1 : ArithmeticFunction ℝ) a -
    (short U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a| ≤ _
  rw [one_apply_ne ha,zero_sub,abs_neg,coe_mul_zeta_apply]
  simp only [short_apply,intCoe_apply,← sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  let T := a.divisors.filter (fun d => d≤U)
  have hs : T ⊆ Icc 1 U := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  apply (sum_le_sum (s:=T) (fun d _ => mu_le d)).trans
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  simpa using (Nat.cast_le.mpr (show T.card≤U by omega) : (T.card:ℝ)≤U)

#print axioms identity
#print axioms pointwise
#print axioms alpha_bound
#print axioms beta_zero
#print axioms beta_bound
#print axioms beta_right
#print axioms beta_left
end ChenNovaVaughan


namespace ChenNovaVaughan
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1400000

/-- The product window L < i*j ≤ R, restricted by I < i ≤ J and K < j. -/
noncomputable def box (L R I J K : ℕ) (a b f : ℕ→ℝ) :=
  ∑ i∈Ioc I J, ∑ j∈Ioc (max K (L/i)) (R/i), f (i*j)*a i*b j

lemma row_iff (L R : ℕ) {i j : ℕ} (hi : 0 < i) :
    j∈Ioc (L/i) (R/i) ↔ i*j∈Ioc L R := by
  rw [mem_Ioc,mem_Ioc,Nat.div_lt_iff_lt_mul hi,Nat.le_div_iff_mul_le hi,Nat.mul_comm j i]

lemma box_mem {L R I J K i j : ℕ} (hi : i∈Ioc I J) (hj : j∈Ioc (max K (L/i)) (R/i)) :
    i*j∈Ioc L R := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
  exact (row_iff L R ((Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1)).mp
    (mem_Ioc.mpr ⟨(le_max_right K _).trans_lt hl,hu⟩)

lemma row_filter (L R : ℕ) {i : ℕ} (hi : 0 < i) :
    (Ioc 0 R).filter (fun j => i*j∈Ioc L R) = Ioc (L/i) (R/i) := by
  ext j
  rw [mem_filter,← row_iff L R hi]
  constructor
  · exact And.right
  · intro hj
    exact ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1,
      (mem_Ioc.mp hj).2.trans (Nat.div_le_self _ _)⟩,hj⟩

/-- Reindex a finite sum over all factorizations in a product interval. -/
theorem unpair (L R : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n∈Ioc L R, ∑ x∈n.divisorsAntidiagonal, F x.1 x.2) =
      ∑ i∈Ioc 0 R, ∑ j∈Ioc (L/i) (R/i), F i j := by
  let S := Ioc 0 R
  let T := S ×ˢ S
  have hf (n : ℕ) (hn : n∈Ioc L R) :
      n.divisorsAntidiagonal = T.filter (fun x => x.1*x.2=n) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hp : 0<n := by omega
    have hm (d : ℕ) (hd : d∈n.divisors) : d∈S :=
      mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hd)).trans hu⟩
    ext x
    constructor
    · intro hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hx),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hx)⟩,(Nat.mem_divisorsAntidiagonal.mp hx).1⟩
    · intro hx
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hx).2,hp.ne'⟩
  calc
    _ = ∑ n∈Ioc L R, ∑ x∈T.filter (fun x => x.1*x.2=n), F x.1 x.2 :=
      sum_congr rfl (fun n hn => by rw [hf n hn])
    _ = ∑ x∈T.filter (fun x => x.1*x.2∈Ioc L R), F x.1 x.2 :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro i hi
      change (∑ j∈Ioc 0 R, if i*j∈Ioc L R then F i j else 0) = _
      rw [←sum_filter,row_filter L R (mem_Ioc.mp hi).1]

theorem convolution (L R : ℕ) (A B : ArithmeticFunction ℝ) (f : ℕ→ℝ) :
    (∑ n∈Ioc L R, f n*(A*B) n) = box L R 0 R 0 A B f := by
  simp only [box,Nat.zero_max]
  rw [←unpair L R (fun i j => f (i*j)*A i*B j)]
  apply sum_congr rfl
  intro n _
  rw [ArithmeticFunction.mul_apply,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(Nat.mem_divisorsAntidiagonal.mp hx).1,mul_assoc]

theorem restrict_box (L R I J K : ℕ) (A B a b f : ℕ→ℝ) (hJ : J≤R)
    (hout : ∀ i∈Ioc 0 R, ∀ j∈Ioc (L/i) (R/i), A i*B j≠0 → i∈Ioc I J ∧ K<j)
    (hin : ∀ i∈Ioc I J, ∀ j∈Ioc (max K (L/i)) (R/i), A i*B j=a i*b j) :
    box L R 0 R 0 A B f = box L R I J K a b f := by
  simp only [box,Nat.zero_max]
  have hs : Ioc I J ⊆ Ioc 0 R := fun i hi => mem_Ioc.mpr
    ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hJ⟩
  calc
    _ = ∑ i∈Ioc I J, ∑ j∈Ioc (L/i) (R/i), f (i*j)*A i*B j := by
      symm
      apply sum_subset hs
      intro i hi hn
      apply sum_eq_zero
      intro j hj
      have h : A i*B j=0 := Classical.byContradiction fun h => hn (hout i hi j hj h).1
      rw [mul_assoc,h,mul_zero]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have hs' : Ioc (max K (L/i)) (R/i) ⊆ Ioc (L/i) (R/i) := fun j hj =>
        mem_Ioc.mpr ⟨(le_max_right _ _).trans_lt (mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2⟩
      calc
        _ = ∑ j∈Ioc (max K (L/i)) (R/i), f (i*j)*A i*B j := by
          symm
          apply sum_subset hs'
          intro j hj hn
          have h : A i*B j=0 := by
            by_contra h
            exact hn (mem_Ioc.mpr ⟨max_lt (hout i (hs hi) j hj h).2 (mem_Ioc.mp hj).1,
              (mem_Ioc.mp hj).2⟩)
          rw [mul_assoc,h,mul_zero]
        _ = _ := by
          apply sum_congr rfl
          intro j hj
          rw [mul_assoc,hin i hi j hj,mul_assoc]

#print axioms unpair
#print axioms convolution
#print axioms restrict_box
end ChenNovaVaughan


namespace ChenNovaVaughan
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1500000

theorem small_main (L R V : ℕ) (f : ℕ→ℝ) :
    (∑ n∈Ioc L R, f n*short V vonMangoldt n) =
      ∑ n∈Ioc L (min V R), f n*vonMangoldt n := by
  have he : (Ioc L R).filter (fun n => n≤V) = Ioc L (min V R) := by
    ext n
    simp only [mem_filter,mem_Ioc,le_min_iff]
    tauto
  rw [←he,sum_filter]
  apply sum_congr rfl
  intro n _
  rw [short_apply]
  split <;> simp

theorem typeI_log (L R U : ℕ) (f : ℕ→ℝ) :
    (∑ n∈Ioc L R, f n*(short U (μ : ArithmeticFunction ℝ)*ArithmeticFunction.log) n) =
      box L R 0 (min U R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) f := by
  rw [convolution]
  apply restrict_box _ _ _ _ _ _ _ _ _ _ (min_le_right U R)
  · intro i hi j hj h
    have hu : i≤U := by
      by_contra hn
      simp [short_apply,hn] at h
    exact ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,le_min hu (mem_Ioc.mp hi).2⟩,
      (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1⟩
  · intro i hi j _
    have hu := (mem_Ioc.mp hi).2.trans (min_le_left U R)
    rw [short_apply,ite_eq_left hu,intCoe_apply,log_apply]

theorem typeI_unit (L R U V : ℕ) (f : ℕ→ℝ) :
    (∑ n∈Ioc L R, f n*(alpha U V*(ζ : ArithmeticFunction ℝ)) n) =
      box L R 0 (min (U*V) R) 0 (alpha U V) (fun _ => 1) f := by
  rw [convolution]
  apply restrict_box _ _ _ _ _ _ _ _ _ _ (min_le_right (U*V) R)
  · intro i hi j hj h
    have hu : i≤U*V := by
      by_contra! hn
      exact h (by rw [alpha_zero hn,zero_mul])
    exact ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,le_min hu (mem_Ioc.mp hi).2⟩,
      (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1⟩
  · intro i _ j hj
    have hj0 : 0<j := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
    rw [natCoe_apply,zeta_apply_ne hj0.ne',Nat.cast_one]

theorem typeII (L R U V : ℕ) (f : ℕ→ℝ) :
    (∑ n∈Ioc L R, f n*(beta U*long V vonMangoldt) n) =
      box L R U (R/(V+1)) V (beta U) vonMangoldt f := by
  rw [convolution]
  apply restrict_box _ _ _ _ _ _ _ _ _ _ (Nat.div_le_self R (V+1))
  · intro i hi j hj h
    have hu : U < i := by
      by_contra! hn
      exact h (by rw [beta_zero hn,zero_mul])
    have hv : V<j := by
      by_contra hn
      simp [long_apply,hn] at h
    have hij := (mem_Ioc.mp ((row_iff L R (mem_Ioc.mp hi).1).mp hj)).2
    have hm : i≤R/(V+1) :=
      (Nat.le_div_iff_mul_le (by omega : 0<V+1)).mpr ((Nat.mul_le_mul_left i hv).trans hij)
    exact ⟨mem_Ioc.mpr ⟨hu,hm⟩,hv⟩
  · intro i _ j hj
    have hv : V<j := (le_max_left _ _).trans_lt (mem_Ioc.mp hj).1
    rw [long_apply,ite_eq_left hv]

/-- Vaughan's identity in an arbitrary half-open interval, tested against
    any real sequence. This includes the cases of empty intervals and
    cutoffs above the right endpoint. -/
theorem decompose (L R U V : ℕ) (f : ℕ→ℝ) :
    (∑ n∈Ioc L R, f n*vonMangoldt n) =
    (∑ n∈Ioc L (min V R), f n*vonMangoldt n) +
      box L R 0 (min U R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) f -
      box L R 0 (min (U*V) R) 0 (alpha U V) (fun _ => 1) f +
      box L R U (R/(V+1)) V (beta U) vonMangoldt f := by
  rw [←small_main L R V f,←typeI_log L R U f,←typeI_unit L R U V f,←typeII L R U V f,
    ←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [←mul_add,←mul_sub,←mul_add]
  exact congrArg (fun x => f n * x) (pointwise U V n)

theorem decompose_of_le (L R U V : ℕ) (f : ℕ→ℝ) (h : V≤L) :
    (∑ n∈Ioc L R, f n*vonMangoldt n) =
      box L R 0 (min U R) 0 (fun i => (μ i:ℝ)) (fun j => Real.log j) f -
      box L R 0 (min (U*V) R) 0 (alpha U V) (fun _ => 1) f +
      box L R U (R/(V+1)) V (beta U) vonMangoldt f := by
  rw [decompose L R U V f,Ioc_eq_empty_of_le ((min_le_left V R).trans h),sum_empty,zero_add]

#print axioms typeI_log
#print axioms typeI_unit
#print axioms typeII
#print axioms decompose
#print axioms decompose_of_le
end ChenNovaVaughan
