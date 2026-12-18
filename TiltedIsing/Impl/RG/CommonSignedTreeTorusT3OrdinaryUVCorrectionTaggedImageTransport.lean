-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVImageWords
import Mathlib.Tactic

/-! # Compensator tags on the original torus UV image columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The physical denominator with the compensator marked before absorption. -/
@[expose] noncomputable def uvTaggedImageDenominator {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (z : ℂ) (i : Fin G.modes) : ℂ :=
  1 + physicalTorusUVIntegratedDiagonal G O 0 i *
    (z * witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹))

/-- The native zeroth-shell outgoing transport, including both physical mode
projections and the same compensator tag on each colour. -/
@[expose] noncomputable def uvTaggedImageTransport {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (z : ℂ) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace G.modes :=
  let A := movingNativeChart O
  let R := physicalTorusFieldDiagonalScaling fun i => (uvTaggedImageDenominator G S O z i)⁻¹
  let f := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid A.shell.p)
  (G.projection (physicalNativeShellChart A) 0).comp ((R.comp (G.projection O 0)).comp f)

/-- The tagged absorbed site covariance uses the dressed slow diagonal and
keeps the full physical bare fast covariance. -/
@[expose] noncomputable def uvTaggedSiteCovariance {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (z : ℂ) :
    Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
  let E := physicalTorusUVSiteLift cut G.twist r out
  let f := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
  let colour := torusFirstStepGeneratorColorEquiv G.modes
  let b i := (colour (f (E (blackVector i)))).1
  let w i := (colour (f (E (whiteVector i)))).2
  let c i := physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i
  witnessMovingPhysicalSiteCovariance T S.family S.member G.twist +
    Matrix.of (fun i j => ∑ u, ∑ v, b i u * Matrix.diagonal c u v * w j v)

/-- The tagged data at one recover the original native covariance and transport. -/
theorem uvTaggedImageData_one {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    uvTaggedSiteCovariance G S O cut r out 1 = physicalTorusUVEffectiveSiteCovariance G S O cut r out 0 ∧
    uvTaggedImageTransport G S O cut r out 1 = uvRetainedImageTransport G S O cut r out 0 := by
  have h (i : Fin G.modes) : uvTaggedImageDenominator G S O 1 i = physicalTorusUVJetFactor G S O 0 i := by
    simp only [uvTaggedImageDenominator, physicalTorusUVJetFactor, one_mul]
  constructor
  · simp only [uvTaggedSiteCovariance, physicalTorusUVEffectiveSiteCovariance, h]
  · simp only [uvTaggedImageTransport, uvRetainedImageTransport, h, ite_true]

/-- One ordered site and image carries its original line times the tagged
receiving column. -/
@[expose] noncomputable def uvTaggedImageEntry {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (z : ℂ)
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    (p : Fin (Fintype.card X[T]) × Fin 2) (u : Fin (2*G.modes))
    (a : UVOutgoingImageAddress images) : ℂ :=
  physicalTorusOuterOutgoingImage cut G.twist r p.2
    (o (rgBerezinCoordinateIndex T p.1)) (o (out a.1).1, (out a.1).2) a.2.val *
    uvTaggedImageTransport G S O cut r out z (Pi.single a.1 1) u

/-- The tagged collection expands one actual outgoing generator on its original
ordered site and image indices. The diagonal acts inside the mode readout. -/
theorem uvTaggedImageTransport_wordVector {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (z : ℂ)
    (o : X[T] → HexCoord) (images : Fin (2*d) → Finset Γ[T])
    (p : Fin (Fintype.card X[T]) × Fin 2) (u : Fin (2*G.modes)) :
    ((uvTaggedImageTransport G S O cut r out z).comp
        (uvOutgoingImageLift cut G.twist r out o images)) (physicalTorusOuterWordVector p) u =
      ∑ a : UVOutgoingImageAddress images, uvTaggedImageEntry G S O cut r out z o p u a := by
  let v := uvOutgoingImageLift cut G.twist r out o images (physicalTorusOuterWordVector p)
  let P := uvTaggedImageTransport G S O cut r out z
  have hv : v = ∑ j : Fin (2*d), v j • (Pi.single j 1 : GeneratorSpace d) := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      ((Pi.basisFun ℂ (Fin (2*d))).sum_repr v).symm
  change P v u = _
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, v, uvOutgoingImageLift_wordVector,
    Finset.sum_mul, ← Finset.sum_coe_sort (images j)]
  rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
