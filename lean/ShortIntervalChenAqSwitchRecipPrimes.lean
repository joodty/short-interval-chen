/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import ShortIntervalChenAqSwitchRecipTranspose

/-! Eliminate nonprime powers and the primes of N after taking the
difference of the reciprocal phases. The difference is bounded by one. -/
namespace ChenAqRecip
open Finset ArithmeticFunction ChenAtlasV
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

def primeBand (N q L R V W : ℕ) :=
  ∑ p∈(Ioc V W).filter (fun p => p.Prime ∧ p.Coprime q ∧ ¬p∣N),
    Real.log p * (Int.fract (phase N L p q) - Int.fract (phase N R p q))

end
end ChenAqRecip
