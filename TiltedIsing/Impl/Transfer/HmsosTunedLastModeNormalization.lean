-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import Mathlib.Tactic

/-! # The canonical normalization at the tuned pressure -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter Set
open scoped Classical

private theorem tunedCanonicalPartition_eq_witnessSum
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) :
    coefficientRgCanonicalPartitionSum F hb hξ T hT w =
      ∑' M : RGTorusPerfectEdgeMatching T, interactingWitnessCanonicalWeight
        (F.torusCoefficient β ξ T hT) w M := by
  rw [coefficientRgCanonicalPartitionSum, tsum_fintype]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro M _
  have hp (i : Fin 3) : 0 ≤ coefficientRgLiquidEdgeWeight w i := by
    fin_cases i
    · exact w.c_pos.le
    · exact w.b_pos.le
    · exact w.a_pos.le
  simp only [coefficientRgCanonicalWeight, interactingWitnessCanonicalWeight,
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_ofReal
      (F.torusWeight_positive β hb ξ hξ T hT M).le, ENNReal.toReal_ofReal (hp _)]
  rfl

/-- Statement — Lemma 5.38 [`lem:deleted-determinant-comparison`]; eq. (5.51) [`eq:canonical-normalization-bound`]. The realized
sampled selection gives a single native canonical pressure over the compact
weight set. Expressing this pressure as `p_D + Re Δ` gives the first clause
of the tuned last-mode input, with the constants and temperature threshold
before the source set. The scalar retains the sampled scalar's imaginary
part, and its real part is the canonical pressure minus the pressure of
the displayed dispersion. -/
theorem hmsosTunedBulkNormalization_of_realizedSampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hRealized : HmsosRealizedSampledPhysicalSelection hexistence hparity)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) :
    ∃ (Δ : ℝ → (ℝ × ℝ) → OpenDensitySimplex →
          LiquidHoneycombWeights → PhysicalDispersionSetup → ℂ)
      (cl Cu β₀ : ℝ), 0 < cl ∧ 0 < Cu ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
          (ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
          (∃ v ∈ W, v.toLiquidHoneycombWeights = w) →
          let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
          let p := hmsosTunedDressedPressure P + (Δ β ξ ρ w P).re
          HmsosTunedBulkNormalizationAt hb hξβ w N cl Cu p := by
  obtain ⟨D, S, cl, Cu, hcl, hCu, hβ⟩ :=
    hmsosCanonicalNormalizationBound_of_realizedSampledPhysicalSelection
      hexistence hparity hRealized K hK W hW
  obtain ⟨b, hb⟩ := eventually_atTop.mp hβ
  let Δ (β : ℝ) (ξ : ℝ × ℝ) (_ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights)
      (P : PhysicalDispersionSetup) : ℂ :=
    S β ξ w + (hmsosCanonicalBulkExponent (D β ξ w) (S β ξ w) -
      (hmsosTunedDressedPressure P + (S β ξ w).re) : ℝ)
  refine ⟨Δ, cl, Cu, max 1 b, hcl, hCu, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro β hβ hb'
  obtain ⟨N, hN⟩ := hb β ((le_max_right _ _).trans hβ) hb'
  refine ⟨N, ?_⟩
  intro ξ hξ ρ w P hw hξβ p T hT hsize
  obtain ⟨v, hv, rfl⟩ := hw
  have hp : p = hmsosCanonicalBulkExponent (D β ξ v.toLiquidHoneycombWeights)
      (S β ξ v.toLiquidHoneycombWeights) := by
    dsimp only [p, Δ, Complex.add_re, Complex.ofReal_re]
    ring
  dsimp only
  rw [hp, tunedCanonicalPartition_eq_witnessSum, coefficientRgCanonicalVolume_eq_periodDet]
  exact hN ξ hξ T hT hsize v hv

end TiltedIsing.Impl.Transfer
