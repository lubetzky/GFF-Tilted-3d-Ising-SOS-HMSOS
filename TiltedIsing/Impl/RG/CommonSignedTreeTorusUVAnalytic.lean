-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Analytic source readouts on the physical torus -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped Topology FirstSourceGaussianBanach

noncomputable local instance uvJointTopologicalAdd (n d : ℕ) :
    IsTopologicalAddGroup (GaussianExternalAlgebra n d) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _
    (@NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance)

noncomputable local instance uvExternalTopologicalAdd (n : ℕ) :
    IsTopologicalAddGroup (Algebra n) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _
    (@NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance)

noncomputable local instance uvJointBoundedSMul (n d : ℕ) :
    IsBoundedSMul ℂ (GaussianExternalAlgebra n d) :=
  IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.jointAlgebra n d).norm_smul_le

noncomputable local instance uvExternalBoundedSMul (n : ℕ) :
    IsBoundedSMul ℂ (Algebra n) :=
  IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le

noncomputable local instance uvJointContinuousSMul (n d : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra n d) := IsBoundedSMul.continuousSMul

noncomputable local instance uvExternalContinuousSMul (n : ℕ) :
    ContinuousSMul ℂ (Algebra n) := IsBoundedSMul.continuousSMul

private theorem projectedSource_analyticAt {T : RGTorusShape}
    {E : Finset CoefficientRgEdge} (a : RGTorusEdgeOrbit T)
    (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (fun Y : CoefficientRgFiniteSource E => torusFirstStepProjectSources T E Y a) X := by
  unfold torusFirstStepProjectSources
  apply Finset.analyticAt_fun_sum
  intro e _
  split_ifs
  · let p : CoefficientRgFiniteSource E →ₗ[ℂ] ℂ := LinearMap.proj e
    exact p.toContinuousLinearMap.analyticAt X
  · exact analyticAt_const

private theorem spatialSourceInput_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (J : Finset (RGTorusEdgeOrbit T))
    (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (fun Y => lastModeSampledSourceSpatialInput F β ξ hT cut y r out J
      (torusFirstStepProjectSources T E Y)) X := by
  unfold lastModeSampledSourceSpatialInput
  apply Finset.analyticAt_fun_sum
  intro p _
  let A := GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d
  let W : A := torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out (torusFirstTreesInputPattern p) 1
  let L : ℂ →L[ℂ] A := (LinearMap.id.smulRight W).toContinuousLinearMap
  have hfactor : AnalyticAt ℂ (fun Y : CoefficientRgFiniteSource E =>
      torusFirstTreesInputSourceFactor (torusFirstStepProjectSources T E Y) p) X := by
    cases p with
    | inl P =>
      simp only [torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier]
      exact P.val.analyticAt_fun_prod fun a _ => (projectedSource_analyticAt a X).cexp'
    | inr e =>
      exact (projectedSource_analyticAt e.val X).cexp'.sub analyticAt_const
  have hcoef := (analyticAt_const
    (v := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p))).fun_mul
    ((analyticAt_const (v := torusFirstTreesInputBaseScalar F β ξ hT cut.cutoff.weights y p)).fun_mul hfactor)
  refine ((L.analyticAt _).comp hcoef).congr (Eventually.of_forall fun Y => ?_)
  change (_ : ℂ) • W = _
  rw [show W = (List.map (fun q => ExteriorAlgebra.ι ℂ
    (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out q))
    (torusFirstTreesPatternWord (torusFirstTreesInputPattern p))).prod by
      simp only [W, torusFirstTreesPhysicalSiteInput, one_smul]]
  rfl

/-- The direct compensated polynomial is entire in the original physical
source coordinates, before any exterior or complex logarithm is taken. -/
theorem physicalTorusCompensatedUVPolynomial_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E) X := by
  let D := physicalNativeShellChart (movingNativeChart O)
  let project := G.projection O 0
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out G.grid D.shell.p
  let J := Matrix.diagonal fun i =>
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  let A : Algebra d →L[ℂ] Algebra G.modes :=
    (ExteriorAlgebra.map (project.comp ((firstBulkDualGeneratorMap G.modes).comp φ))).toLinearMap.toContinuousLinearMap
  let B : Algebra G.modes →L[ℂ] GaussianExternalAlgebra G.modes G.modes :=
    (ExteriorAlgebra.map (LinearMap.id.prod (G.projection D 0))).toLinearMap.toContinuousLinearMap
  let C := firstSourceGaussianContinuous (d := d)
    (witnessMovingPhysicalSiteCovariance T S.family S.member G.twist)
  let L := firstSourceGaussianContinuous (d := G.modes)
    (finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O))
  let V := fun Y : CoefficientRgFiniteSource E =>
    lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E Y)
  have hV : AnalyticAt ℂ V X := spatialSourceInput_analyticAt F β ξ hT cut G.twist r out _ X
  have he := (NormedSpace.exp_analytic (𝕂 := ℂ) (V X)).comp hV
  have hA := (A.analyticAt _).comp ((C.analyticAt _).comp he)
  have hmul := hA.fun_mul
    (analyticAt_const (v := ExteriorAlgebra.map project (bilinearExp G.modes J)))
  exact (L.analyticAt _).comp ((B.analyticAt _).comp hmul)

/-- The regular shell uses a finite continuous linear contraction, so
its full moment, including the vacuum, remains analytic. -/
theorem physicalTorusFirstShellMoment_analyticAt {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge}
    {Z : CoefficientRgFiniteSource E → Algebra G.modes} {X : CoefficientRgFiniteSource E}
    (hZ : AnalyticAt ℂ Z X) :
    AnalyticAt ℂ (fun Y => physicalTorusFirstShellMoment G A v (Z Y)) X := by
  let P : Algebra G.modes →L[ℂ] GaussianExternalAlgebra G.modes G.modes :=
    (ExteriorAlgebra.map (LinearMap.id.prod (G.projection (physicalNativeShellChart A) 1))).toLinearMap.toContinuousLinearMap
  let C := firstSourceGaussianContinuous (d := G.modes)
    (physicalTorusGridMatrix G A 0 (fun _ => (v, 0)))
  exact (C.analyticAt _).comp ((P.analyticAt _).comp hZ)

private theorem finiteVolumeConnectedInteraction_analyticAt
    {E : Finset CoefficientRgEdge} {n : ℕ}
    {W : CoefficientRgFiniteSource E → Algebra n} {X : CoefficientRgFiniteSource E}
    (hW : AnalyticAt ℂ W X) :
    AnalyticAt ℂ (fun Y => finiteVolumeConnectedInteraction (W Y)) X := by
  unfold finiteVolumeConnectedInteraction
  apply Finset.analyticAt_fun_sum
  intro k _
  let c : ℂ := (-1) ^ (k - 1) / (k : ℂ)
  have h := (analyticAt_const (v := algebraMap ℂ (Algebra n) c)).fun_mul
    ((hW.fun_sub (analyticAt_const (v := (1 : Algebra n)))).fun_pow k)
  exact h.congr (Eventually.of_forall fun Y => by
    change (algebraMap ℂ (Algebra n) c) * (W Y - 1) ^ k = c • (W Y - 1) ^ k
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul])

/-- Nonzero empty-source vacua give a common regular neighborhood and
analytic connected-field and incremental scalar readouts. The latter
takes the logarithm based at the empty-source value, so its argument
equals one there. -/
theorem physicalTorusRegularReadouts_of_vacua {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge}
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (hZ : AnalyticAt ℂ Z 0) :
    let s := grassmannScalarPart G.modes
    let M := fun X => physicalTorusFirstShellMoment G A v (Z X)
    let u := fun X => s (M X) / s (Z X)
    s (Z 0) ≠ 0 → s (M 0) ≠ 0 →
      (∀ᶠ X in 𝓝 0, s (Z X) ≠ 0 ∧ s (M X) ≠ 0) ∧
      (∀ b, AnalyticAt ℂ (fun X => (monomialBasis G.modes).coord b
        (finiteVolumeConnectedInteraction ((s (M X))⁻¹ • M X))) 0) ∧
      AnalyticAt ℂ (fun X => Complex.log (u X / u 0)) 0 := by
  intro s M u hUV hShell
  have hM : AnalyticAt ℂ M 0 := physicalTorusFirstShellMoment_analyticAt G A v hZ
  have h₀ : AnalyticAt ℂ (fun X => s (Z X)) 0 := (s.toContinuousLinearMap.analyticAt _).comp hZ
  have h₁ : AnalyticAt ℂ (fun X => s (M X)) 0 := (s.toContinuousLinearMap.analyticAt _).comp hM
  have hu : AnalyticAt ℂ u 0 := h₁.div h₀ hUV
  have hunz : u 0 ≠ 0 := div_ne_zero hShell hUV
  refine ⟨(h₀.continuousAt.eventually_ne hUV).and (h₁.continuousAt.eventually_ne hShell), ?_, ?_⟩
  · intro b
    let lift : ℂ →L[ℂ] Algebra G.modes := (Algebra.linearMap ℂ (Algebra G.modes)).toContinuousLinearMap
    have hp := ((lift.analyticAt _).comp (h₁.inv hShell)).fun_mul hM
    have hnorm : AnalyticAt ℂ (fun X => (s (M X))⁻¹ • M X) 0 := by
      refine hp.congr (Eventually.of_forall fun Y => ?_)
      change (algebraMap ℂ (Algebra G.modes) (s (M Y))⁻¹) * M Y = _
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact ((monomialBasis G.modes).coord b).toContinuousLinearMap.analyticAt _ |>.comp
      (finiteVolumeConnectedInteraction_analyticAt hnorm)
  · exact (hu.div_const (c := u 0)).clog (by simp [div_self hunz])

end TiltedIsing.Impl.RG.Packet3
