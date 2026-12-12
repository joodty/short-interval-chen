/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

/-! The unit-centered von Mangoldt row for the exact quarter-window. -/
namespace ChenAqUnit
open Finset
open scoped Classical

noncomputable def row (N q n : ℕ) : ℝ :=
  (if q ∣ N-n then (1:ℝ) else 0) - (if n.Coprime q then (1:ℝ)/q.totient else 0)

noncomputable def vm (N A H q : ℕ) :=
  ∑ n∈Ioc (A+H/4) (A+H/2), row N q n * ArithmeticFunction.vonMangoldt n

end ChenAqUnit
