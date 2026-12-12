/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAtlasAbel
import ShortIntervalChenAtlasBend

namespace ChenAtlasWeil
open Filter Finset Real ChenAqSaw
open scoped Classical Topology ComplexConjugate
set_option maxHeartbeats 900000

noncomputable def rem (a b : ℝ) (x : ℝ) := e (a/x-b*x)

theorem slow {d B A : ℕ} {a : ℝ} (hb : 0<B) (hd : B≤d) (hp : 0<A)
    (ha : |a| * (B:ℝ)^2 ≤ (A:ℝ)^3) :
    ∃ b : ℤ, ∀ j<B, ‖rem a ((b:ℝ)/d) ((A:ℝ)+↑(j+1:ℕ)) -
      rem a ((b:ℝ)/d) ((A:ℝ)+j)‖ ≤ 48/B := by
  have hb' : (0:ℝ)<B := by positivity
  have hp' : (0:ℝ)<A := by positivity
  obtain ⟨b,he⟩ := rounded hb' (Nat.cast_le.mpr hd) (-a/(A:ℝ)^2)
  refine ⟨b,?_⟩
  intro j hj
  let x : ℝ := A+j
  have hx : (A:ℝ)≤x := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hj' : x+1≤(A:ℝ)+B := by dsimp [x]; exact_mod_cast (show A+j+1≤A+B by omega)
  have hr := bend hp' hb' hx hj' ha
  rw [Nat.cast_succ,←add_assoc]
  unfold rem
  apply (lip_e _ _).trans
  have he' : (a/(x+1)-b/(d:ℝ)*(x+1)) - (a/x-b/(d:ℝ)*x) =
      (a/(x+1)-a/x-(-a/(A:ℝ)^2)) + (-a/(A:ℝ)^2-b/(d:ℝ)) := by ring
  change 16*|(a/(x+1)-b/(d:ℝ)*(x+1)) - (a/x-b/(d:ℝ)*x)| ≤ _
  rw [he']
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hr he))
    (by norm_num : (0:ℝ)≤16)).trans_eq (by ring)

#print axioms slow
end ChenAtlasWeil
