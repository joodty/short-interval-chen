/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenDivisorRetention
open Finset Real
open scoped Classical

noncomputable def mass (w : ℕ→ℝ) (s : Finset ℕ) := ∏ p∈s, w p
noncomputable def score (g : ℕ→ℝ) (s : Finset ℕ) := ∑ p∈s, g p
noncomputable def total (w : ℕ→ℝ) (G : Finset ℕ) := ∏ p∈G, (1+w p)

theorem mass_total (w : ℕ→ℝ) (G : Finset ℕ) :
    (∑ s∈G.powerset,mass w s)=total w G := (prod_one_add G).symm

/-- The exact log-size moment in the Euler product on divisors. -/
theorem first_moment (w g : ℕ→ℝ) (G : Finset ℕ) (hw : ∀ p∈G, 0 ≤ w p) :
    (∑ s∈G.powerset,mass w s*score g s) =
      total w G * ∑ p∈G, (w p/(1+w p))*g p := by
  induction G using Finset.induction_on with
  | empty => simp [mass,score,total]
  | @insert p G hp ih =>
    have hw0 := hw p (mem_insert_self ..)
    have hwG : ∀ a∈G, 0 ≤ w a := fun a ha => hw a (mem_insert_of_mem ha)
    have hz : 1+w p≠0 := by linarith
    have arm : ∀ s∈G.powerset, mass w (insert p s)*score g (insert p s) =
        (w p*g p)*mass w s + w p*(mass w s*score g s) := by
      intro s hs
      have hps : p∉s := fun h => hp (mem_powerset.mp hs h)
      simp only [mass,score,prod_insert hps,sum_insert hps]; ring
    rw [sum_powerset_insert hp,sum_congr rfl arm,sum_add_distrib,←mul_sum,←mul_sum,
      mass_total,ih hwG,sum_insert hp]
    simp only [total,prod_insert hp]
    field_simp
    <;> ring

theorem retained (w g : ℕ→ℝ) (G : Finset ℕ) (B : ℝ) (hB : 0<B)
    (hw : ∀ p∈G,0 ≤ w p) (hg : ∀ p∈G,0 ≤ g p)
    (hmean : ∑ p∈G,(w p/(1+w p))*g p ≤ B/2) :
    total w G/2 ≤ ∑ s∈G.powerset with score g s ≤ B, mass w s := by
  let good := G.powerset.filter fun s => score g s ≤ B
  let bad := G.powerset.filter fun s => ¬score g s ≤ B
  have hm (s : Finset ℕ) (hs : s∈G.powerset) : 0 ≤ mass w s :=
    prod_nonneg (fun p hp => hw p (mem_powerset.mp hs hp))
  have hs (s : Finset ℕ) (hs : s∈G.powerset) : 0 ≤ score g s :=
    sum_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
  have ht : 0 ≤ total w G := prod_nonneg (fun p hp => by linarith [hw p hp])
  have htail : B*(∑ s∈bad,mass w s) ≤ total w G*(B/2) := calc
    _ = ∑ s∈bad,mass w s*B := by rw [mul_comm,sum_mul]
    _ ≤ ∑ s∈bad,mass w s*score g s := sum_le_sum fun s h => mul_le_mul_of_nonneg_left
      (le_of_not_ge (mem_filter.mp h).2) (hm s (mem_filter.mp h).1)
    _ ≤ ∑ s∈G.powerset,mass w s*score g s := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun s h _ => mul_nonneg (hm s h) (hs s h))
    _ ≤ _ := (first_moment w g G hw).le.trans (mul_le_mul_of_nonneg_left hmean ht)
  have hpartition : (∑ s∈good,mass w s)+(∑ s∈bad,mass w s)=total w G :=
    (sum_filter_add_sum_filter_not ..).trans (mass_total w G)
  have hhalf : (∑ s∈bad,mass w s) ≤ total w G/2 :=
    le_of_mul_le_mul_left (by linarith only [htail]) hB
  change _ ≤ ∑ s∈good,mass w s
  linarith only [hpartition,hhalf]

end ChenDivisorRetention
#print axioms ChenDivisorRetention.retained
