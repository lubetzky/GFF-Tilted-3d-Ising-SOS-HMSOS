-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalPolynomial
public import TiltedIsing.Impl.Transfer.WitnessEndpointMovingInitialReadout
import TiltedIsing.Impl.Grassmann.Even

/-! # The actual marked pencil on the sampled outer grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 5.46 [`prop:witness-first-integration`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The first-step marked
quotient on the physical cutoff gives the same anchored representative
on the outer grid of the sampled zero-source polynomial. The deleted
product, ultraviolet scalar and kinetic term are shared by the entire
affine pencil. The field normalization at the common stop is explicit
so it can be supplied by the sampled matched member. -/
theorem LastModeMovingCoordinates.sampledMarkedPencil_eq_outerGridMoment_of_balancedRepresentative
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (P₀ : AdaptedInfraredCutoffData) (Z : ℝ) (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (ω : Fin S.discarded → Fin 2)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hCenter : ∀ ν, P₀.shell.p ν = physicalDispersionPointCoordinates
      (sourceFastSetup S.family S.member) ν)
    (hCut : adaptedInfraredCutoff P₀ 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hSymbol : P₀.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (hActive : ∀ i, 0 < adaptedInfraredCutoff P₀ 0
      (physicalTorusChartDifference (S.discardedMomentum i) (P₀.shell.p (ω i))))
    (hp : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hscale : S.scale ^ 2 = (T.scale : ℂ) / (Z : ℂ))
    {a₀ ρQ q₀ : ℝ} (hρQ : 0 ≤ ρQ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : WitnessMovingRetainedAlgebra T y S.family S.member)
    (hQ : HasBalancedMovingInsertionRepresentative cut y S.family S.member a₀ ρQ x Q q₀) :
    let P := sourceFastSetup S.family S.member
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (S.mode 0) (S.mode 1)
    ΔD ≠ 0 →
    let V := witnessSpatialInteraction D β ξ hT cut y c out
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (firstSourceOrdinaryLogCoefficient moment j)‖)) →
    let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
    let C₀ := grassmannScalarPart n W
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid P₀.shell.p
    let a (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let X := NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
      bilinearForm d (Matrix.diagonal a))
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist P₀.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let e := grid.symm ∘ S.discardedGridEmbedding ω
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let b i := localDispersion P₀.shell (grid i).1 (q i)
    let g i := if i ∈ Finset.univ.image e then
      (adaptedInfraredCutoff P₀ 0 (q i) : ℂ) / b i else 0
    let K₀ := bilinearForm d (Matrix.diagonal b)
    let selected := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let ψ := S.scale • lastModeGridRestriction selected
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    ∃ (k : ℕ) (outQ : Fin (2 * k) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k),
      SpatialKernelColourBalanced outQ Y ∧ singleInsertionNorm outQ a₀ ρQ x Y ≤ q₀ ∧
      let Qgrid := ExteriorAlgebra.map
        (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) outQ grid P₀.shell.p) Y
      ∀ t : ℂ,
        lastModeMovingStoppedPolynomial T y S.family S.member h
          (lastModeMovingFieldChange T perm S.scale S.scale_ne)
          (S.firstPolynomial D β ξ hT cut.cutoff.weights F 0 * (1 + t • Q)) =
          ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
            ((Z : ℂ) / (T.scale : ℂ)) ^ 2 * ΔD) •
          (Complex.exp C₀ • (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ (X * (1 + t • Qgrid)) *
            IsNilpotent.exp (ExteriorAlgebra.map ψ K₀))) := by
  intro P ΔD hΔ V C moment hsum W C₀ φ a X Γ τ e q b g K₀ selected ψ h perm
  have hEven : GrassmannEven Q :=
    (witnessMovingEndpoint_initialReadout_of_balancedRepresentative cut y S.family S.member
      hρQ x Q hQ).1
  obtain ⟨k, outQ, Y, hread, hbal, hnorm⟩ := hQ
  refine ⟨k, outQ, Y, hbal, hnorm, ?_⟩
  intro Qgrid t
  let transform := lastModeMovingFieldChange T perm S.scale S.scale_ne
  let E := (S.terminalGridEmbedding ω (Function.Embedding.refl _)).trans grid.symm.toEmbedding
  let proj := ExteriorAlgebra.map (S.scale • lastModeGridRestriction E)
  let B := bilinearExp _ (movingSlowJetKernel fun j => witnessMovingCompensatingJet P (S.momentum j))
  let U := S.firstPolynomial D β ξ hT cut.cutoff.weights F 0
  have hcomm : Commute (1 + t • Q) B := (Commute.one_left B).add_left ((hEven.smul t).commute B)
  have hzero : ExteriorAlgebra.map transform.toLinearMap (lastModeCarrierCast h (U * B)) =
      Complex.exp C₀ • proj X :=
    S.orderedFirstPolynomial_eq_gridLog_of_summable F cut c hc out grid P₀.shell.p
      ω hplateau hsum
  have hmark : ExteriorAlgebra.map transform.toLinearMap (lastModeCarrierCast h Q) = proj Qgrid := by
    rw [← hread]
    exact S.orderedSpatialOutput_eq_grid (1 / Real.sqrt cut.cutoff.d.1)
      (Real.sqrt cut.cutoff.d.1) outQ grid P₀.shell.p ω Y
  refine S.sampledStoppedPolynomial_eq_outerGridMoment_of_inputReadout P₀ Z grid ω hCenter hCut hSymbol
    hActive hp hscale
    (U * (1 + t • Q)) (X * (1 + t • Qgrid)) C₀ hΔ ?_
  change ExteriorAlgebra.map transform.toLinearMap
    (lastModeCarrierCast h ((U * (1 + t • Q)) * B)) = Complex.exp C₀ • proj (X * (1 + t • Qgrid))
  rw [mul_assoc, hcomm.eq, ← mul_assoc, map_mul, map_mul, hzero, map_add, map_one,
    map_smul, map_add, map_one, map_smul, hmark, map_mul, map_add, map_one, map_smul,
    smul_mul_assoc]

end TiltedIsing.Impl.Transfer
