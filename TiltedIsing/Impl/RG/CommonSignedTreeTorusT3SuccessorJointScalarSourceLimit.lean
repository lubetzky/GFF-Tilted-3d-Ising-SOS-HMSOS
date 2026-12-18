-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitiveReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ScalarKineticOnsite
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVJointReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientTaylorBinding
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorScalarExhaustion
import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import Mathlib.Analysis.Complex.TaylorSeries

/-! # Source-order exhaustion at fixed native scalar cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- At each fixed pointwise coefficient, the entire source functions
can be exhausted in source degree. The summand at each degree is over
all ordered words of that length with the Taylor factorial paid once. -/
theorem hasSum_sourceTaylorWords_of_entire
    {E : Finset CoefficientRgEdge} (f : CoefficientRgFiniteSource E → ℂ)
    (hf : ∀ X, AnalyticAt ℂ f X) (X : CoefficientRgFiniteSource E) :
    HasSum (fun m : ℕ => ∑ w : Fin m → E,
      (∏ i, X (w i)) * coefficientRgSourceTaylorReadout f w) (f X) := by
  let L : ℂ →L[ℂ] CoefficientRgFiniteSource E :=
    (1 : ℂ →L[ℂ] ℂ).smulRight X
  have hdiff : Differentiable ℂ f := fun x => (hf x).differentiableAt
  have hline : Differentiable ℂ (f ∘ L) := hdiff.comp L.differentiable
  have hs := Complex.hasSum_taylorSeries_of_entire hline 0 1
  have hc : ContDiff ℂ ⊤ f := contDiff_iff_contDiffAt.mpr (fun x => (hf x).contDiffAt)
  have hsum : HasSum (fun m : ℕ =>
      (m.factorial : ℂ)⁻¹ * iteratedDeriv m (f ∘ L) 0) (f X) := by
    simpa [L, Function.comp_apply] using hs
  refine hsum.congr_fun ?_
  intro m
  symm
  have hWords : (∑ w : Fin m → E, (∏ i, X (w i)) * coefficientRgSourceTaylorReadout f w) =
      coefficientRgSourceTaylorSum m (coefficientRgSourceTaylorReadout f) X :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hWords]
  rw [coefficientRgSourceTaylorSum_eq_diagonalDerivative,
    iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hc 0 le_top]
  simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- All admitted ordered source words with lengths in the source
window. Length zero contributes the single empty word. -/
@[expose] noncomputable def jointScalarSourceWindow (E : Finset CoefficientRgEdge) (M : Finset ℕ) :
    Finset SourceWord :=
  M.biUnion fun m => (Finset.univ : Finset (Fin m → E)).image
    (fun w => List.ofFn (Subtype.val ∘ w))

/-- The weight in the finite scalar readout at a source point, with
the source field extended by zero outside its supplied edge set. -/
@[expose] noncomputable def jointScalarSourceWeight {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (w : SourceWord) : ℂ :=
  (w.map fun e => if he : e ∈ E then X ⟨e, he⟩ else 0).prod

@[simp] theorem jointScalarSourceWeight_nil {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) : jointScalarSourceWeight X [] = 1 := rfl

theorem nil_mem_jointScalarSourceWindow (E : Finset CoefficientRgEdge) {M : Finset ℕ}
    (hM : 0 ∈ M) : [] ∈ jointScalarSourceWindow E M := by
  refine Finset.mem_biUnion.mpr ⟨0, hM, Finset.mem_image.mpr ⟨Fin.elim0, Finset.mem_univ _, ?_⟩⟩
  exact List.ofFn_zero

private theorem sum_jointScalarSourceWindow {E : Finset CoefficientRgEdge} (M : Finset ℕ)
    (X : CoefficientRgFiniteSource E) (f : SourceWord → ℂ) :
    (∑ w ∈ jointScalarSourceWindow E M, jointScalarSourceWeight X w * f w) =
      ∑ m ∈ M, ∑ w : Fin m → E, (∏ i, X (w i)) * f (List.ofFn (Subtype.val ∘ w)) := by
  let s (m : ℕ) := (Finset.univ : Finset (Fin m → E)).image
    (fun w => List.ofFn (Subtype.val ∘ w))
  change (∑ w ∈ M.biUnion s, _) = _
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hInj : Function.Injective (fun w : Fin m → E => List.ofFn (Subtype.val ∘ w)) :=
      fun _ _ h => funext fun i => Subtype.ext (congrFun (List.ofFn_injective h) i)
    unfold s
    rw [Finset.sum_image hInj.injOn]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [jointScalarSourceWeight, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => dite_eq_left (w i).property)
  · intro m hm n hn hne
    refine Finset.disjoint_left.mpr fun w hwm hwn => hne ?_
    have hlen {l} (h : w ∈ s l) : w.length = l := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      exact List.length_ofFn
    exact (hlen hwm).symm.trans (hlen hwn)

section JointSeed

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
variable {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
variable (G : CoefficientRgSampledPhysicalGrid T)
variable (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
variable {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
variable (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
variable {images : Fin (2 * d) → Finset Γ[T]}
variable {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E) (W : UVJointImageWindow E images)

private theorem jointPointwise_entire (X : CoefficientRgFiniteSource E) (v : QuotientWord T) :
    AnalyticAt ℂ (fun Y => F.jointPointwise D β ξ hT cut G S O r out o
      (physicalTorusUVEffectiveSiteCovariance G S O cut r out 0) W
      (preparedUVResidualDiagonal G S O 0) Y v) X := by
  unfold UVQuotientCutoff.jointPointwise
  apply AnalyticAt.add _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro a _
  unfold uvJointEmission physicalT3OuterEmissionAmplitude outerBBFProduct
  dsimp only
  refine analyticAt_const.mul ((((analyticAt_const.mul ?_).mul analyticAt_const).mul
    analyticAt_const).mul analyticAt_const)
  exact Finset.univ.analyticAt_fun_prod (fun i _ =>
    outerSourceAmplitude_analyticAt D β ξ hT cut G.twist E (a.2.val.1.val.1 i) X)

/-- Fix every UV image and regular site mask. On that fixed carrier
the Taylor words exhaust the independently masked Gaussian evaluator.
Only source orders vary in this limit. -/
theorem hasSum_jointMaskedGaussianTaylor_sourceOrders
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (v : QuotientWord T) (X : CoefficientRgFiniteSource E) :
    let input := maskedGaussianPreparation G (movingNativeChart O) V R
      (F.jointPointwise D β ξ hT cut G S O r out o
        (physicalTorusUVEffectiveSiteCovariance G S O cut r out 0) W
        (preparedUVResidualDiagonal G S O 0)) k
    HasSum (fun m : ℕ => ∑ w : Fin m → E, (∏ i, X (w i)) *
      physicalT3QuotientTaylorChild input 0 (quotientSourceDirection E)
        (List.ofFn (Subtype.val ∘ w)) v) (input X v) := by
  intro input
  have ha (Y : CoefficientRgFiniteSource E) : AnalyticAt ℂ (fun Z => input Z v) Y := by
    simpa only [input, maskedGaussianPreparation_eq_quotientPointwise] using
      (preparedQuotientPointwise_analytic G (movingNativeChart O) V R _
        (jointPointwise_entire D β ξ hT cut G S O r out o F W Y) k v)
  refine (hasSum_sourceTaylorWords_of_entire (fun Z => input Z v) ha X).congr_fun ?_
  intro m
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  have hDir : quotientSourceDirection E ∘ Subtype.val ∘ w =
      fun i => Pi.single (w i) 1 := by
    funext i
    exact dite_eq_left (w i).property
  unfold physicalT3QuotientTaylorChild
  rw [List.map_ofFn, sourceDirectionalDerivative_ofFn (ha 0), hDir]
  simp only [coefficientRgSourceTaylorReadout, List.length_ofFn]

/-- Exhaust only the labelled source degrees at fixed UV and regular
masks, then take the scalar log coefficient at the same positive
physical order. This limit needs no estimate uniform in the masks. -/
theorem tendsto_jointMaskedGaussianScalar_of_sourceOrders
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (degrees : Finset ℕ) (a : ℕ) (X : CoefficientRgFiniteSource E) :
    let A := movingNativeChart O
    let input := maskedGaussianPreparation G A V R
      (F.jointPointwise D β ξ hT cut G S O r out o
        (physicalTorusUVEffectiveSiteCovariance G S O cut r out 0) W
        (preparedUVResidualDiagonal G S O 0)) k
    let sourceCut (M : Finset ℕ) (v : QuotientWord T) :=
      ∑ w ∈ jointScalarSourceWindow E M, jointScalarSourceWeight X w *
        physicalT3QuotientTaylorChild input 0 (quotientSourceDirection E) w v
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let logOrder (U : Algebra G.modes) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) U) (a + 1)
    Tendsto (fun M => logOrder (quotientExteriorEvaluation G A degrees (sourceCut M)))
      atTop (𝓝 (logOrder (quotientExteriorEvaluation G A degrees (input X)))) := by
  intro A input sourceCut C logOrder
  have hTaylor (v : QuotientWord T) :
      Tendsto (fun M => sourceCut M v) atTop (𝓝 (input X v)) := by
    simpa only [sourceCut, sum_jointScalarSourceWindow, HasSum, SummationFilter.unconditional_filter] using
      (hasSum_jointMaskedGaussianTaylor_sourceOrders D β ξ hT cut G S O r out o F W V R k v X)
  have hExterior : Tendsto (fun M => quotientExteriorEvaluation G A degrees (sourceCut M))
      atTop (𝓝 (quotientExteriorEvaluation G A degrees (input X))) := by
    unfold quotientExteriorEvaluation
    apply tendsto_finsetSum
    intro n _
    apply tendsto_finsetSum
    intro u _
    exact ((hTaylor ⟨n, u⟩).const_mul _).smul tendsto_const_nhds
  exact ((scalarLog_continuous C (a + 1)).tendsto _).comp hExterior

end JointSeed

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
