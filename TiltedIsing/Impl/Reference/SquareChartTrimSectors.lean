-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartFirstTrimMasked
public import TiltedIsing.Impl.Reference.SquareChartQuadraticSlopeTrim
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Positive-degree trim sectors at fixed square-chart weights -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Every positive even output with at most one source either is already
irrelevant or belongs to one of the four Taylor subtraction cases. -/
theorem nativeSquare_positiveTrim_cases
    {f m k : ℕ} (hf : Even f) (hpos : 0 < f) (hm : m ≤ 1) :
    3 ≤ f/2 + (k+m) ∨
      (f = 2 ∧ m = 0 ∧ k = 0) ∨
      (f = 2 ∧ m = 0 ∧ k = 1) ∨
      (f = 4 ∧ m = 0 ∧ k = 0) ∨
      (f = 2 ∧ m = 1 ∧ k = 0) := by
  obtain ⟨q, hq⟩ := hf
  omega

/-- A row that already has irrelevant labels keeps its measure and
its masked coordinate when the outgoing spatial radius halves.
The estimate applies to an input, its comparison input, or their signed
difference with the same labels. -/
theorem nativeSquare_irrelevantFamily_halfSpatial_le
    {I : Type*} {m : ℕ} (f : I → ℕ) (T κ ρ r : ℝ)
    (hT : 0 < T) (hr : 0 < r) (hκ : 0 ≤ κ)
    [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hslots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMass f T κ ρ (r/2) (r/2) dirs U ≤
      nativeJetFamilyMass f T κ ρ (r/2) r dirs U := by
  apply ENNReal.tsum_le_tsum
  intro i
  let _ := hslots i
  apply mul_le_mul' le_rfl
  exact lintegral_mono (referencePlanar_scaledTorusSteinerWeight_mono T (r/2) r κ hT
    (half_pos hr) hr (by linarith) hκ)

end TiltedIsing.Impl.Reference.Packet7R1
