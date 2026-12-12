/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqAnalyticLayer

namespace ChenNarrowColor
open Finset
open scoped Classical
set_option maxHeartbeats 200000


def tintCost (r : ℕ) := 2^r.primeFactors.card

noncomputable def crossTest (X : Finset ℕ) (f : (ℕ→ℕ→ℝ)) :=
  ∑ r∈X, ∑ s∈X, if Disjoint r.primeFactors s.primeFactors then f r s else 0

noncomputable def colored (X U : Finset ℕ) (f : (ℕ→ℕ→ℝ)) :=
  ∑ r∈X, ∑ s∈X, if r.primeFactors⊆U ∧ Disjoint s.primeFactors U
    then (tintCost r:ℝ)*(tintCost s:ℝ)*f r s else 0

def colorLaw : Prop := ∀ {P R S : Finset ℕ}, R⊆P → S⊆P →
    (((P.powerset.filter (fun U => R⊆U ∧ Disjoint S U)).card:ℝ) * (2:ℝ)^R.card * (2:ℝ)^S.card) =
      if Disjoint R S then (P.powerset.card:ℝ) else 0

lemma average_color (h : colorLaw) (X P : Finset ℕ) (f : (ℕ→ℕ→ℝ))
    (hp : ∀ r∈X, r.primeFactors⊆P) :
    ∑ U∈P.powerset, colored X U f = (P.powerset.card:ℝ)*crossTest X f := by
  unfold colored crossTest
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have h₁ := congrArg (fun a : ℝ => a*f r s) (h (hp r hr) (hp s hs))
  unfold tintCost
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  split_ifs at h₁ ⊢ <;> first | linarith only [h₁] | tauto

lemma select_color (h : colorLaw) (X : Finset ℕ) (f : (ℕ→ℕ→ℝ)) :
    ∃ R⊆X, ∃ S⊆X, (∀ r∈R, ∀ s∈S,Disjoint r.primeFactors s.primeFactors) ∧
      crossTest X f ≤ ∑ r∈R, ∑ s∈S, (tintCost r:ℝ)*(tintCost s:ℝ)*f r s := by
  let P := X.biUnion Nat.primeFactors
  have hp (r : ℕ) (hr : r∈X) : r.primeFactors⊆P :=
    fun _ ha => mem_biUnion.mpr ⟨r,hr,ha⟩
  have hne : P.powerset.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨U,hU,hu⟩ := exists_max_image P.powerset (fun U => colored X U f) hne
  have hmax : crossTest X f ≤ colored X U f := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (card_pos.mpr hne) : (0:ℝ)<P.powerset.card)).mp
    rw [←average_color h X P f hp]
    exact (sum_le_sum hu).trans_eq (by rw [sum_const,nsmul_eq_mul])
  refine ⟨X.filter (fun r => r.primeFactors⊆U),filter_subset _ _,
    X.filter (fun s => Disjoint s.primeFactors U),filter_subset _ _,?_,?_⟩
  · intro r hr s hs
    exact (Disjoint.mono_right (mem_filter.mp hr).2 (mem_filter.mp hs).2).symm
  apply hmax.trans_eq
  unfold colored
  rw [sum_filter]
  apply sum_congr rfl
  intro r _
  rw [sum_filter]
  by_cases h₁ : r.primeFactors⊆U <;> simp [h₁]


lemma red_blue (hcc : colorLaw) {X : Finset ℕ} {K : ℕ} (f : (ℕ→ℕ→ℝ)) (hk : 0<K)
    (hw : ∀ r∈X,tintCost r≤K) :
    ∃ U⊆X, ∃ V⊆X, (∀ r∈U, ∀ s∈V,Disjoint r.primeFactors s.primeFactors) ∧
      crossTest X f ≤ (K:ℝ)^2 * ∑ r∈U,∑ s∈V, f r s := by
  obtain ⟨R,hr,S,hs,hd,h₂⟩ := select_color hcc X f
  have hwr : ∀ r∈R, tintCost r≤K := fun r h => hw r (hr h)
  have hws : ∀ s∈S, tintCost s≤K := fun s h => hw s (hs h)
  obtain ⟨U,hu,V,hv,h₃⟩ := ChenAqUnit.unweight (X:=R) (Y:=S) (K:=K) tintCost f hk hwr hws
  exact ⟨U,hu.trans hr,V,hv.trans hs,fun r hx s hy => hd r (hu hx) s (hv hy), h₂.trans h₃⟩

#print axioms red_blue

end ChenNarrowColor
