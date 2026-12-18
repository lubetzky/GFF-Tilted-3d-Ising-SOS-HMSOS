-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.V2

/-- The open square of side length `ℓ`, centred at the origin. -/
@[expose] def fejerBox (ℓ : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-(ℓ / 2)) (ℓ / 2) ×ˢ Ioo (-(ℓ / 2)) (ℓ / 2)

/-- The integer modes with both coordinate magnitudes at most `N`. -/
@[expose] def fejerBoxModes (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- The real phase of a periodic mode on a square of side length `ℓ`. -/
@[expose] def fejerBoxPhase (ℓ : ℝ) (m : ℤ × ℤ) (u : ℝ × ℝ) : ℝ :=
  (2 * Real.pi / ℓ) * ((m.1 : ℝ) * u.1 + (m.2 : ℝ) * u.2)

/-- The cosine (`false`) or sine (`true`) component of a periodic mode. -/
@[expose] def fejerBoxMode (ℓ : ℝ) (m : ℤ × ℤ) (d : Bool) (u : ℝ × ℝ) : ℝ :=
  if d then Real.sin (fejerBoxPhase ℓ m u) else Real.cos (fejerBoxPhase ℓ m u)

/-- The logarithmic majorant for the Euclidean distance. -/
@[expose] def fejerBoxLog (z : ℝ × ℝ) : ℝ :=
  1 + max 0 (Real.log ((Real.sqrt (z.1 ^ 2 + z.2 ^ 2))⁻¹))

/-- The quadratic form of a kernel restricted to the open square. -/
@[expose] noncomputable def fejerBoxForm (ℓ : ℝ) (K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ u in fejerBox ℓ, ∫ v in fejerBox ℓ, f u * f v * K (u, v)

end TiltedIsing.V2
