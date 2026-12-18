-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorSectorMass
public import TiltedIsing.Impl.RG.CriticalFlowTunedDeterminants
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalizationCoverage
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeGrid
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The count-sector denominator from the tuned zero-source boundary comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer UnitAddTorus

/-- On a tuned member, the zero-source boundary product supplies the literal
T3 sector denominator. The KSW16 Theorem 1 input pays for the free central coefficient. The
Fourier Jacobian is retained when moving to the signed character sum, and
projection applies to the resulting absolute estimate at every twist
(Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem physicalPacketFive_tunedSectorMass_of_boundaryProduct
    (hksw : KSWDraft.Theorem1Statement)
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (H L : ℝ) (hL : 0 ≤ L)
    {Cd cd B : ℝ} (hCd : 0 < Cd) (hcd : 0 < cd) (hB : 0 < B) :
    ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
        {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → PhysicalPacketFiveTunedDispersionAt ρ w P (B * coefficientRgMovingScale Cd cd β) →
        ∀ (Δ : ℂ) (Nb : ℕ),
          HmsosTunedBoundaryProductAt hb hξ w P Nb L Cd cd Δ (hmsosTunedDressedPressure P + Δ.re) →
        ∀ (T : RGTorusShape) (hT : T ∈ F.tori),
          max N Nb ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ counts : Fin 3 → ℕ,
          (∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) →
          (∀ i : Fin 3, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
          b * hmsosCanonicalSourceNormalization T (rgDressedFourierDispersion P) Δ ≤
            hmsosTunedSectorPartition hb hξ hT w counts := by
  classical
  obtain ⟨b, hb, Nfree, hfree⟩ := freeSectorPartitionLower hksw Q hQ H
  obtain ⟨C, hC, Ncmp, hcmp⟩ := physicalPacketFive_tunedCharacterComparison_of_lastMode Q hQ H L hL hCd hcd hB
  obtain ⟨Ninj, hinj⟩ := freeSectorQuotientNeighbor_injective_of_shape H
  obtain ⟨Nerr, herrSize⟩ := eventually_atTop.mp
    (eventually_scaleError_mul_lt (C := C) (show 0 < b / 4 by positivity))
  have hdecay : Tendsto (fun β => C * coefficientRgMovingScale Cd cd β) atTop (nhds 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero Cd cd hcd).const_mul C
  have hcold := hdecay.eventually_lt_const (show 0 < b / 4 by positivity)
  refine ⟨b / 2, by positivity, max (max Nfree Ninj) (max Ncmp Nerr), ?_⟩
  filter_upwards [hcmp, hcold] with β hcmpβ hcoldβ
  intro F hbF ξ hξ ρ w P hρ ht Δ Nb hboundary T hT hsize hshape counts hk hd
  have hN : max (max Nfree Ninj) (max Ncmp Nerr) ≤ (T.scale : ℕ) :=
    (le_max_left ..).trans hsize
  have hNb : Nb ≤ (T.scale : ℕ) := (le_max_right ..).trans hsize
  obtain ⟨hNfree, hNinj, hNcmp, hNerr⟩ :
      Nfree ≤ (T.scale : ℕ) ∧ Ninj ≤ (T.scale : ℕ) ∧ Ncmp ≤ (T.scale : ℕ) ∧ Nerr ≤ (T.scale : ℕ) := by
    simpa only [max_le_iff, and_assoc] using hN
  let V := coefficientRgCanonicalVolume T
  let bulk := hmsosCanonicalSourceNormalization T (rgDressedFourierDispersion P) Δ
  let p := hmsosTunedDressedPressure P + Δ.re
  have hbulk : bulk = Real.exp (V * p) := by
    unfold bulk hmsosCanonicalSourceNormalization
    rw [hmsosCanonicalBulkExponent_eq_of_tunedDispersion P _ Δ
      (fun k _ => rgDressedFourierDispersion_projection P k)]
    rw [show V = _ from coefficientRgCanonicalVolume_eq_periodDet T]
  let a := (coefficientRgOrientedFreeWeights ρ).a
  let correction := hmsosTunedDeterminantCorrection ρ P
  let scalar := Complex.exp ((V : ℂ) * (Δ + correction + (Real.log a : ℂ)))
  have hscalar : ‖scalar‖ * Real.exp (V * freeSectorPressure (openDensitySimplexReverse ρ)) = bulk := by
    dsimp only [scalar]
    rw [hbulk, Complex.norm_exp, ← Real.exp_add]
    congr 1
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re]
    dsimp only [p, a, correction]
    rw [packetFive_dressedPressure_eq_free_add_correction ht]
    ring
  let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
  let δ := coefficientRgMovingScale Cd cd β
  have herror : C * (δ + d) * bulk ≤ b / 2 * bulk := by
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ bulk by rw [hbulk]; positivity)
    rw [mul_add]
    exact (add_le_add hcoldβ.le (herrSize _ hNerr).le).trans_eq (by ring)
  refine physicalSectorPartition_halfLower_of_characterComparison hbF hξ hT
    (hinj T hNinj hshape) w ρ counts hk scalar (hfree T hNfree hshape counts hk ρ hρ hd)
    hscalar herror ?_
  intro x
  let θ := (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
  let z := freeSectorReciprocalCellCenter T θ 1
  have hz : z ∈ freeSectorCharacterGrid T θ := freeSectorReciprocalCellCenter_mem _ _ _
  have hperiod := mem_freeSectorCharacterGrid.mp hz
  have hgauge := hmsosTunedSignedCharacterPartition_eq_of_berezin hbF hξ hT w x z hz _
    (hmsosCanonicalBerezin_eq_sourceMatchingSum F β hbF ξ hξ T hT w
      (hmsosTunedBoundaryEdgePhases z) (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0))
  simp only [Finset.sum_const_zero, Complex.exp_zero, ← hmsosTunedBoundaryFourierJacobian_eq] at hgauge
  have hbound := hboundary T hT hNb z
  dsimp only at hbound
  rw [hperiod] at hbound
  have hcomparison := hcmpβ hρ ht T hT hNcmp hshape Δ x (by
    rw [hgauge, hmsosTunedBoundaryGauge_norm_sub]
    exact hbound)
  change ‖_ - scalar * _‖ ≤ C * (δ + d) * bulk
  rw [hbulk]
  dsimp only [scalar, V, p, δ, d]
  rw [← freeSectorVolume_eq_canonicalVolume T]
  exact hcomparison

end TiltedIsing.Impl.RG.Packet3
