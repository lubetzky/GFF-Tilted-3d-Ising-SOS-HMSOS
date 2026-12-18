-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureCoefficients
import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalSelection
import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalEnvelopes

/-! # Real coefficient envelopes on the generic SOS carriers

The bounds are the native history estimates, transferred without counting
reference choices and with one unit of size per physical dimer.
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Filter
open scoped ENNReal

private theorem realParts_bounds (p : ENNReal × ENNReal × ENNReal) (a b : ℝ)
    (hsplit : p.1 = p.2.1 + p.2.2)
    (ha : p.2.1 ≤ ENNReal.ofReal (Real.exp a))
    (hb : p.2.2 ≤ ENNReal.ofReal (Real.exp b)) :
    p.1.toReal = p.2.1.toReal + p.2.2.toReal ∧
      p.2.1.toReal ≤ Real.exp a ∧ p.2.2.toReal ≤ Real.exp b := by
  have hf₁ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hf₂ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit, ENNReal.toReal_add hf₁ hf₂]
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_nonneg _))

/-- The actual planar parts admit the real thin and fat estimates on all
generic patterns. The zero branch handles nonextendable patterns. -/
theorem sosRgTemperaturePlanarParts_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ P : RGPlanarPattern,
      let p := sosRGPlanarParts β P
      let m := (rgPlanarPatternSize P : ℝ)
      p.1.toReal = p.2.1.toReal + p.2.2.toReal ∧
      p.2.1.toReal ≤ Real.exp (-(1/4 : ℝ) * β^(2/5 : ℝ) * m) ∧
      p.2.2.toReal ≤ Real.exp (C * Real.exp (-β/64) * m) := by
  classical
  obtain ⟨C, β₀, hC, henv⟩ := sosPlanarEnlargedParts_envelopes
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop β₀, sosEnlargedScales_eventually_uniform] with β hβ hscales
  intro P p m
  obtain ⟨N, hN⟩ := hscales
  let n : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  obtain ⟨B⟩ := hN n 1 1 (Nat.le_succ N)
  by_cases h : ∃ φ : PlanarFootprintReference, (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling
  · let Q : SosPlanarHistoryPattern := ⟨hmsosRgPlanarEdges P, h, hmsosRgPlanarEdges_connected P⟩
    have hp : p = sosPlanarEnlargedParts β Q := by
      simp only [p, sosRGPlanarParts, dite_eq_left h, Q]
    have hm : m = (Q.tiles.card : ℝ) := by rw [show Q.tiles = _ from rfl, hmsosRgPlanarEdges_card]
    have hb := henv β hβ n 1 1 B Q
    rw [hp, hm]
    exact realParts_bounds _ _ _
      (sosPlanarEnlargedCoefficientAt_eq_thin_add_fat _ _ _) hb.2.1 hb.2.2
  · simp only [p, sosRGPlanarParts, dite_eq_right h, ENNReal.toReal_zero, zero_add,
      le_refl, Real.exp_nonneg, and_self]

/-- The native torus coefficient bounds transport through the actual
oriented-edge carrier at every admitted period and cutoff. -/
theorem sosRgTemperatureTorusParts_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (cutoff : ℕ)
        (T : RGTorusShape) (hT : T ∈ sosRgTemperatureTori K β cutoff) (P : RGTorusPattern T),
      let p := sosRgTemperatureTorusParts K hK β cutoff T hT P
      let m := (rgTorusPatternSize P : ℝ)
      p.1.toReal = p.2.1.toReal + p.2.2.toReal ∧
      p.2.1.toReal ≤ Real.exp (-(1/4 : ℝ) * β^(2/5 : ℝ) * m) ∧
      p.2.2.toReal ≤ Real.exp (C * Real.exp (-β/64) * m) := by
  classical
  obtain ⟨C, β₀, hC, henv⟩ := sosCanonicalCoefficients_envelopes
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  intro K hK cutoff T hT P p m
  let q := Classical.choose hT
  have hq := Classical.choose_spec hT
  let B := Classical.choice hq.1.2.2
  let hL := (congrArg (rgPeriodLattice ∘ RGTorusShape.basis) hq.2).symm.trans
    (hmsosRgPeriodBasis_lattice q.1 q.2.1 q.2.2)
  let Q := hmsosRgPattern T q.1 q.2.1 q.2.2 hL P.1
  have hp : p = sosCanonicalCoefficients K hK B Q := rfl
  have hm : m = (Q.card : ℝ) := by
    dsimp only [m, Q]
    rw [hmsosRgPattern_card]
    rfl
  have hb := henv β hβ K hK q.1 q.2.1 q.2.2 B Q
  rw [hp, hm]
  exact realParts_bounds _ _ _
    (sosCanonicalCoefficients_eq_thin_add_fat K hK B Q) hb.2.1 hb.2.2

end TiltedIsing.Impl.RG
