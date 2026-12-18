-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import TiltedIsing.Impl.RG.TorusFirstStepImageForest

/-! # Selected and residual correction occurrences in the torus UV factor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- With the original forest, distinguish corrections on selected
lines from corrections in the residual determinant. Every summand
keeps the original endpoint activities and both native signs. -/
theorem outerBBFProduct_add_eq_correctionRows
    {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (sign : ℂ) (endpoint : Fin ne → ℂ) (A Δ : Matrix (Fin q) (Fin q) ℂ) :
    let line (M : Matrix (Fin q) (Fin q) ℂ) (j : Fin S.toList.length) :=
      M (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)
    outerBBFProduct S b w h sign endpoint (A + Δ) =
      ∑ L : Finset (Fin S.toList.length), ∑ U : Finset (Fin (q - S.toList.length)),
        sign * (∏ v, endpoint v) * ((∏ j ∈ L, line Δ j) * ∏ j ∈ Lᶜ, line A j) *
          uvResidualCorrectionIntegral S b w h A Δ U := by
  intro line
  have hline (M : Matrix (Fin q) (Fin q) ℂ) :
      contractionCovarianceProduct M h = ∏ j, line M j :=
    torusFirstStep_contractionCovarianceProduct_eq_selectedLines M h
  rw [outerBBFProduct, outerResidualIntegral_add_eq_correctionRows S hS, hline]
  have hadd (j : Fin S.toList.length) : line (A + Δ) j = line Δ j + line A j :=
    add_comm _ _
  simp_rw [hadd]
  rw [Fintype.prod_add]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The cutoff-zero correction on the original fast site indices, with
a scalar tagging the compensator. Its value at one is the correction in
the physical effective covariance. -/
@[expose] noncomputable def physicalT3UVSiteCorrectionAt
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (z : ℂ) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  let L := physicalTorusUVSiteLift cut G.twist r out
  let f := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
  let color := torusFirstStepGeneratorColorEquiv G.modes
  let B i := (color (f (L (blackVector i)))).1
  let W i := (color (f (L (whiteVector i)))).2
  let C := physicalTorusUVIntegratedDiagonal G O 0
  let J a := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
    (torusFirstStepActualModeMomentum G.twist (G.grid a).2⁻¹)
  Matrix.of fun i j => ∑ a, ∑ b,
    B i a * Matrix.diagonal (fun k => C k / (1 + z * (C k * J k))) a b * W j b

/-- Split the actual physical covariance before restricting it to
the original contracted occurrences. -/
theorem physicalT3_uvEffectiveSiteCovariance_zero_eq_fast_add_correction
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    physicalTorusUVEffectiveSiteCovariance G S O cut r out 0 =
      witnessMovingPhysicalSiteCovariance T S.family S.member G.twist +
        physicalT3UVSiteCorrectionAt G S O cut r out 1 := by
  simp only [physicalTorusUVEffectiveSiteCovariance, physicalT3UVSiteCorrectionAt,
    physicalTorusUVJetFactor, one_mul]

/-- At zero compensator the original two site lifts contract the bare
cutoff-zero diagonal. -/
theorem physicalT3_uvSiteCorrectionAt_zero_apply
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i j : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let L := physicalTorusUVSiteLift cut G.twist r out
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
    let color := torusFirstStepGeneratorColorEquiv G.modes
    physicalT3UVSiteCorrectionAt G S O cut r out 0 i j =
      ∑ a, (color (f (L (blackVector i)))).1 a *
        physicalTorusUVIntegratedDiagonal G O 0 a * (color (f (L (whiteVector j)))).2 a := by
  intro L f color
  simp only [physicalT3UVSiteCorrectionAt, zero_mul, add_zero, div_one, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [Matrix.diagonal_apply_eq]
  · intro b _ hba
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hba), mul_zero, zero_mul]
  · simp

end TiltedIsing.Impl.RG.Packet3
