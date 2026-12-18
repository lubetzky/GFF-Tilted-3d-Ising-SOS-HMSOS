-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data

import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalizationTransport
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalization

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

local instance stoppedDenominatorOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem stoppedCanonicalPartition_eq_witnessSum
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) :
    coefficientRgCanonicalPartitionSum F hb hξ T hT w =
      ∑' M : RGTorusPerfectEdgeMatching T, interactingWitnessCanonicalWeight
        (F.torusCoefficient β ξ T hT) w M := by
  classical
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

/-- Read the all-torus canonical denominator at the dispersion and vacuum
density of the selected T3 comparison. The empty-support floor may include
any further size requirements of the stopped source proof. -/
theorem s8Stopped_denominator_of_nativeComparison
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {ξ : F.K} {i : W.weights} {z : DressedSourceParameter S.s.val S.b}
    {sites : ℕ ≃ HexCoord} {hw : S8MarkedAt hβ ξ i z sites}
    {lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ} {N₀ Nempty : ℕ}
    (hSize : N₀ ≤ Nempty)
    (hCompare : S8NativeComparisonAt S hβ ξ i z sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀) :
    let V := s8NativeKernel hβ ξ i z sites hw
    let u := PhysicalT2BulkHistory.state (movingNativeChart (S.P.O i z)) V
    let cg := lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ
    let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i z V u S.ρ cg
    let P := sourceFastSetup (S.P.fast i) z
    let c := (Cdet * Real.exp 1)⁻¹ * (g ^ 2 / 8)
    0 < c ∧ ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori),
      Nempty ≤ (T.scale : ℕ) →
      c * hmsosCanonicalSourceNormalization T (rgDressedFourierDispersion P) Δ ≤
        ∑' M : RGTorusPerfectEdgeMatching T,
          interactingWitnessCanonicalWeight ((F.D.slice β).torusCoefficient β ξ.val T hT) i.val M := by
  intro V u cg Δ P c
  obtain ⟨_, hPos, hNorm, _⟩ := hCompare
  refine ⟨hPos, fun T hT hN => ?_⟩
  rw [coefficientRgCanonicalSourceNormalization_eq_exp_volume,
    hmsosCanonicalBulkExponent_eq_of_tunedDispersion P _ Δ
      (fun k _ => rgDressedFourierDispersion_projection P k),
    ← stoppedCanonicalPartition_eq_witnessSum hβ (coefficientRgSlopeMemSlice F.range ξ.property β) hT i.val]
  exact (hNorm T hT (hSize.trans hN)).1

end TiltedIsing.Impl.RG.Packet3
