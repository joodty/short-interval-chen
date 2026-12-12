/-
Copyright (c) 2026 joodty (https://github.com/joodty)
SPDX-License-Identifier: MIT
Project: https://github.com/joodty/short-interval-chen
-/
import Mathlib

namespace ChenAqSaw

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp ((2*Real.pi*x:ℝ) * Complex.I)

end ChenAqSaw
