-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # Physical outer connected input before the native covariance correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The actual outer interacting UV polynomial before compensation and
before integrating the outer-to-native covariance correction. It is
written in the reflected shifted Fourier coordinates of the native chart. -/
@[expose] noncomputable def physicalTorusOuterUVPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) : Algebra G.modes :=
  let D := physicalNativeShellChart (movingNativeChart O)
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out J
    (torusFirstStepProjectSources T E X)
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out G.grid D.shell.p
  let topologicalRing := @NonUnitalSeminormedRing.toIsTopologicalRing
    (GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) inferInstance
  ExteriorAlgebra.map ((G.projection O 0).comp ((firstBulkDualGeneratorMap G.modes).comp φ))
    (externalCovarianceFunctional C (@NormedSpace.exp _ _ _ topologicalRing V))

/-- The projected compensating bilinear on the same shifted Fourier
coordinates, in the physical field units of the outer polynomial. -/
@[expose] noncomputable def physicalTorusOuterUVCompensatingForm {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) : Algebra G.modes :=
  let a := fun i => witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
    (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  ExteriorAlgebra.map (G.projection O 0) (bilinearForm G.modes (Matrix.diagonal a))

private theorem physicalTorusOuterUVPolynomial_even
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    GrassmannEven (physicalTorusOuterUVPolynomial F β ξ hT G S O cut r out E X) := by
  unfold physicalTorusOuterUVPolynomial
  dsimp only
  apply map_even
  apply externalCovarianceFunctional_even
  apply jointExteriorExp_parity
  rw [lastModeSampledSourceSpatialInput, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => torusFirstTreesPhysicalSiteInput_parity _ _ _ _ _ _ _)

/-- Replace the independently specified physical UV polynomial by the
 outer connected input and projected compensation inside the native
 correction. The outer vacuum is the exact prefactor. The native
 correction integrates on the full incoming grid and projects only the
 surviving variables. §5.4.1 [`sec:infrared-scales`]; Lemma 5.26 [`lem:dressed-dispersion-family`]. -/
theorem physicalTorusUVPolynomial_eq_outerConnected_of_vacuum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    let Z := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r out E X
    let z := grassmannScalarPart G.modes Z
    let V := finiteVolumeConnectedInteraction (z⁻¹ • Z)
    let J := physicalTorusOuterUVCompensatingForm G S O
    let C := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
    let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
    z ≠ 0 → IsNilpotent (V + J) ∧
      physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X =
        z • finiteVolumeShellMoment C LinearMap.id P (IsNilpotent.exp (V + J)) := by
  intro Z z V J C P hz
  let K := Matrix.diagonal fun i : Fin G.modes =>
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  let Q := ExteriorAlgebra.map (G.projection O 0)
  have hJ : J = Q (bilinearForm G.modes K) := rfl
  have hK : IsNilpotent (bilinearForm G.modes K) := ⟨_, bilinearForm_pow_eq_zero K⟩
  have hnil : IsNilpotent J := hJ.symm ▸ hK.map Q
  have hcomm : Commute V J := by
    rw [hJ]
    have hJ' : GrassmannEven (Q (bilinearForm G.modes K)) := map_even _ (bilinearForm_even K)
    exact (hJ'.commute V).symm
  have hZ := physicalTorusOuterUVPolynomial_even F β ξ hT G S O cut r out E X
  have hnorm : grassmannScalarPart G.modes (z⁻¹ • Z) = 1 := by
    rw [map_smul, smul_eq_mul, show grassmannScalarPart G.modes Z = z from rfl, inv_mul_cancel₀ hz]
  obtain ⟨hV, hExp⟩ := finiteVolume_exp_connectedInteraction (z⁻¹ • Z) (hZ.smul z⁻¹) hnorm
  have heZ : Z = z • IsNilpotent.exp V := by
    change Z = z • IsNilpotent.exp (finiteVolumeConnectedInteraction (z⁻¹ • Z))
    rw [hExp, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have heJ : Q (bilinearExp G.modes K) = IsNilpotent.exp J := by
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    exact (IsNilpotent.map_exp hK Q).trans (congrArg IsNilpotent.exp hJ.symm)
  refine ⟨hcomm.isNilpotent_add hV hnil, ?_⟩
  change finiteVolumeShellMoment C LinearMap.id P (Z * Q (bilinearExp G.modes K)) = _
  rw [heZ, heJ, smul_mul_assoc, ← IsNilpotent.exp_add_of_commute hcomm hV hnil]
  simp only [finiteVolumeShellMoment, map_smul]

end TiltedIsing.Impl.RG.Packet3

