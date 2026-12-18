-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedPathFold
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedCovarianceFourier
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingQuotientMass
import Mathlib.Tactic

/-! # Weighted mass of the native tagged covariance on the quotient -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

/-- The bare fast line and the two absorbed flavours share the original inverse
volume. The absorbed path estimate holds at every point of the compensator disc
with the conversion from the product distance to the Euclidean distance. -/
theorem uvTaggedNativeLine_weightedMass_le_of_control
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = 2*s)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4*Ci*(sourceFastSetup S.family S.member).s0.val ≤ 1/2)
    (z : ℂ) (hz : ‖z‖ ≤ 3/2) :
    let Γ := torusFirstStepModePeriodLattice T
    let Q := HexCoord ⧸ Γ
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let a := (κ / Real.sqrt (Real.sqrt 2)) * Real.sqrt s
    let b := dressedSourceFastSpatialMatrixElement S.family S.member
    Summable (fun x => firstIntegrationSpatialWeight a x * ‖b x‖) →
    firstStepTorusWeightedNorm Γ a (fun x : Q =>
      N⁻¹ * ∑ χ : AddChar Q ℂ, uvTaggedNativeFastSample G S O z χ * χ (-x)) ≤
        firstStepPlanarWeightedNorm a b + 8 * (Ci/s) := by
  intro Γ Q N a b hb
  let bare (χ : AddChar Q ℂ) := movingFastCovarianceSymbol (sourceFastSetup S.family S.member)
    (torusFirstStepActualModeMomentum G.twist χ)
  let B (x : Q) := N⁻¹ * ∑ χ, bare χ * χ (-x)
  let f (w : Fin 2) (χ : AddChar Q ℂ) :=
    let i := G.grid.symm (w,χ)
    physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i
  let k (w : Fin 2) (x : Q) := N⁻¹ * ∑ χ, f w χ * χ x
  let W (x : Q) := Real.exp (a * Real.sqrt (infraredTorusDistance Γ x))
  have hW (x : Q) : 0 ≤ W x := Real.exp_nonneg _
  have hW' (x : Q) : W x = Real.exp ((κ / Real.sqrt (Real.sqrt 2)) *
      Real.sqrt (s * infraredTorusDistance Γ x)) := by
    simp only [W, a, Real.sqrt_mul C.scale_pos.le, mul_assoc]
  have hK (w : Fin 2) : (∑ x, W x * ‖k w x‖) ≤ 4*(Ci/s) := by
    simp only [hW']
    exact (uvTaggedIntegratedLine_fold_and_weightedMass_of_control G S O hO hM C
      hscale hpar hsmall w z hz).2
  have hB : (∑ x, W x * ‖B x‖) ≤ firstStepPlanarWeightedNorm a b := by
    exact torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier b _
      (fun p _ => movingFastSpatialMatrixElement_latticeFourier S.family S.member p)
      (mul_nonneg (div_nonneg C.kappa_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      hb G.twist
  have hline (x : Q) : N⁻¹ * (∑ χ, uvTaggedNativeFastSample G S O z χ * χ (-x)) =
      B x + ∑ w, k w x := by
    change N⁻¹ * (∑ χ, (bare χ + ∑ w, f w χ⁻¹) * χ (-x)) = _
    simp only [add_mul, Finset.sum_add_distrib, mul_add, B]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, k]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Fintype.sum_equiv (Equiv.inv _)
    intro χ
    simp only [Equiv.inv_apply, AddChar.inv_apply', AddChar.map_neg_eq_inv]
  change (∑ x, W x * ‖N⁻¹ * ∑ χ, uvTaggedNativeFastSample G S O z χ * χ (-x)‖) ≤ _
  simp only [hline]
  calc
    _ ≤ ∑ x, W x * ‖B x‖ + ∑ x, ∑ w, W x * ‖k w x‖ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      have hnorm : ‖∑ w : Fin 2, k w x‖ ≤ ∑ w : Fin 2, ‖k w x‖ :=
        norm_sum_le Finset.univ fun w : Fin 2 => k w x
      have h : ‖B x + ∑ w : Fin 2, k w x‖ ≤ ‖B x‖ + ∑ w : Fin 2, ‖k w x‖ :=
        (norm_add_le (B x) (∑ w : Fin 2, k w x)).trans (add_le_add_right hnorm _)
      exact (mul_le_mul_of_nonneg_left h (hW x)).trans_eq (by rw [mul_add, Finset.mul_sum])
    _ ≤ _ := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset Q)) (t := (Finset.univ : Finset (Fin 2)))]
      rw [Fin.sum_univ_two]
      linarith [hK 0, hK 1]

/-- At the original Berezin indices the absorbed part is the sum of the
two quotient fibres of ordered paths, with the native site gauge.
Each path contributes its own flavour character at its actual displacement. -/
theorem uvTaggedSiteCovariance_eq_bare_add_foldedPaths_of_control
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = 2*s)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4*Ci*(sourceFastSetup S.family S.member).s0.val ≤ 1/2)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ) (hz : ‖z‖ ≤ 3/2)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let Γ := torusFirstStepModePeriodLattice T
    let x := torusFirstStepModeQuotientEquiv T
      (rgBerezinCoordinateIndex T b - rgBerezinCoordinateIndex T w)
    let row (f : Fin 2) (a : UVTaggedIntegratedPath) :=
      if (uvTaggedPathDisplacement a : Pt ⧸ Γ) = x then
        uvTaggedIntegratedPathWeight (sourceFastSetup S.family S.member) O f z a *
          G.flavorTwist O f (uvTaggedPathDisplacement a)
      else 0
    uvTaggedSiteCovariance G S O cut r G.sites z b w =
      witnessMovingPhysicalSiteCovariance T S.family S.member G.twist b w +
        torusFirstStepModeGauge G.twist * ∑ f : Fin 2, ∑' a, row f a := by
  intro Γ x row
  rw [uvTaggedSiteCovariance_eq_fourier_of_plateau G S O cut r hr hsep z hslow b w]
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let g (i : Fin G.modes) :=
    physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i
  have hf (f : Fin 2) : (∑' a, row f a) =
      N⁻¹ * ∑ χ : AddChar (Pt ⧸ Γ) ℂ, g (G.grid.symm (f,χ)) * χ x :=
    ((uvTaggedIntegratedLine_fold_and_weightedMass_of_control G S O hO hM C
      hscale hpar hsmall f z hz).1 x).tsum_eq
  have hgrid : (∑ i, g i * (G.grid i).2 x) =
      ∑ f : Fin 2, ∑ χ : AddChar (Pt ⧸ Γ) ℂ, g (G.grid.symm (f,χ)) * χ x := by
    rw [← G.grid.symm.sum_comp (fun i => g i * (G.grid i).2 x)]
    simp only [Equiv.apply_symm_apply]
    exact Fintype.sum_prod_type (fun u : FiniteVolumeBBFGrid Γ => g (G.grid.symm u) * u.2 x)
  have hfold : N⁻¹ * (∑ i, g i * (G.grid i).2 x) = ∑ f : Fin 2, ∑' a, row f a := by
    rw [hgrid, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => (hf f).symm
  change _ + torusFirstStepModeGauge G.twist * N⁻¹ * (∑ i, g i * (G.grid i).2 x) = _
  rw [mul_assoc, hfold]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
