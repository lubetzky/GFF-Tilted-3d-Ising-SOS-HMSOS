-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUnaryPointSum
public import TiltedIsing.Impl.RG.WardUnarySubsetReadout
import TiltedIsing.Impl.Reference.SquareChartUnaryDensity
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The unscaled positive-degree native unary contraction of a rooted
coefficient reads out as the sum of its absolute rooted subset rows. -/
theorem rootedUnary_coord_eq_subsetSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {f m : ℕ} (hf : Even f) (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (Fin 2)) (hDirs : ∀ l, (dirs l).length ≤ 2)
    (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L)))
    (h0 : (basis _).coord u 1 = 0) :
    let X := rootedJetWord D L β dirs U
    (∑ K : NativePositionProperUnarySubset β,
      (basis _).coord u (rootedJetWord D L K.val.colors (K.val.directions (fun _ => dirs))
        (K.val.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
          (fun l : Fin m => ⟨0,l⟩) (fun _ => U) (fun _ => 1) 1))) =
      (basis _).coord u (partialWick (nativeReceivingCovariance D g L j) (substitute X) - X) := by
  classical
  intro X
  let c := packet7InitialRadius D
  let T := c/2*L
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let C := nativeReceivingCovariance D g L j
  let test := (basis (irDim c L)).coord u
  let v (y : Slots f m) (l : Fin f) :=
    nativeOrdinaryOccurrenceJet c L T a (β l) ((dirs l).map E) (y (.inl l))
  let w (y : Slots f m) (l : Fin f) :=
    nativeOrdinaryFastJet c L T a (β l) ((dirs l).map E) (y (.inl l))
  let Y (y : Slots f m) := ExteriorAlgebra.ιMulti ℂ f (v y)
  let S (K : NativePositionProperUnarySubset β) (y : Slots f m) :=
    test (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
        (fun l => if l ∈ K.val.slots 0 then (0, phiGen (v y l)) else (w y l, 0)))))
  have hPair (K : NativePositionProperUnarySubset β) :
      test (rootedJetWord D L K.val.colors (K.val.directions (fun _ => dirs))
        (K.val.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
          (fun l : Fin m => ⟨0,l⟩) (fun _ => U) (fun _ => 1) 1)) =
      ∫ᵛ y, S K y ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    have h := wardAbsoluteUnaryCoefficient_coord D g j hL hz hf K.val dirs hDirs U 1 u
    simpa only [one_pow, one_mul] using h
  have hI (K : NativePositionProperUnarySubset β) : U.Integrable (S K) := by
    let B (i : Fin K.val.pairs) := (K.val.pick (.inl i)).2
    let W (i : Fin K.val.pairs) := (K.val.pick (.inr (.inl i))).2
    let ret (i : Fin K.val.degree) := (K.val.pick (.inr (.inr i))).2
    let den (y : Slots f m) := K.val.occurrences.wickSign *
      (nativeOrdinaryLabelledPlacementCovariance D g j L
        (fun i => (β (B i)).1) (fun i => (β (W i)).1)
        (fun i => y (.inl (B i))) (fun i => y (.inl (W i))) (dirs ∘ B) (dirs ∘ W)).det
    let F := nativeOrdinaryLabelledRetainedRead c L T a test K.val.colors
      (fun l => ((K.val.directions (fun _ => dirs)) l).map E)
    have hDen : U.Integrable den :=
      (nativeSquareUnaryDensity_integrable_and_le (m := m) D g j hL hz B W
        (fun i => (β (B i)).1) (fun i => (β (W i)).1) (dirs ∘ B) (dirs ∘ W)
        (fun i => hDirs (B i)) (fun i => hDirs (W i)) K.val.occurrences.wickSign).2 U
    obtain ⟨hm, Bd, hBd⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a test
      K.val.colors (fun l => ((K.val.directions (fun _ => dirs)) l).map E)
    let pos (y : Slots f m) (i : Fin K.val.degree) := y (.inl (ret i))
    have hPos : Measurable pos := Measurable.of_eval fun l => measurable_pi_apply (Sum.inl (ret l))
    have hFun : S K = fun y => F (pos y) * den y := by
      funext y
      unfold S
      rw [wardUnarySubset_cumulant_eq_density D g j L hf K.val dirs y,
        map_smul, map_smul, smul_eq_mul, mul_comm]
      congr 1
      unfold F nativeOrdinaryLabelledRetainedRead
      rw [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
      congr 2
      funext i
      exact (labelled_phiEmbedGen_occurrenceJet c L T a (K.val.colors i)
        (((K.val.directions (fun _ => dirs)) i).map E) (pos y i))
    rw [hFun]
    exact hDen.bdd_mul (c := Bd) (hm.comp hPos).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hBd (pos y))
  let k (y : Slots f m) := test (Y y)
  let p (y : Slots f m) := test (partialWick C (substitute (Y y)))
  have hPoint (y : Slots f m) : (∑ K, S K y) = p y - k y := by
    have h := wardUnaryProperSubset_pointSum D g j L hf β dirs (y ∘ Sum.inl) test h0
    change (∑ K, S K y) = test (partialWick C (substitute (Y y)) - Y y) at h
    rw [h, map_sub]
  have hk : U.Integrable k := by
    obtain ⟨hm, Bd, hBd⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a test
      β (fun l => (dirs l).map E)
    exact Integrable.of_bound (hm.comp (Measurable.of_eval fun l =>
      measurable_pi_apply (Sum.inl l : Fin f ⊕ Fin m))).aestronglyMeasurable Bd
      (Filter.Eventually.of_forall fun y => hBd (y ∘ Sum.inl))
  have hp : U.Integrable p := by
    have h := (VectorMeasure.Integrable.fun_finsetSum Finset.univ
      fun K _ => hI K).add hk
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    change (∑ K, S K y) + k y = p y
    rw [hPoint, sub_add_cancel]
  have hSingle (A : Field D L) :
      phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun _ : Fin 1 => splitAlg (substitute A))) = partialWick C (substitute A) := by
    rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
    exact (LinearMap.congr_fun (partialWick_eq_external C) (substitute A)).symm
  have hWick : test (partialWick C (substitute X)) =
      ∫ᵛ y, p y ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    have h := rootedJetWord_cumulant_eq_integral (b := 1) D L
      (fun _ => β) (fun _ => dirs) (fun _ => U) (Matrix.diagonal C) test
    dsimp only at h
    simp only [Fin.eq_zero, hSingle] at h
    change test (partialWick C (substitute X)) =
      ∫ᵛ y, p (y 0) ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (fun _ : Fin 1 => U)] at h
    refine h.trans ?_
    simpa only [Fin.prod_univ_one] using
      (referenceUV_coefficientProduct_pair (fun _ : Fin 1 => U) (fun _ => p) (fun _ => hp))
  calc
    _ = ∑ K : NativePositionProperUnarySubset β, ∫ᵛ y, S K y ∂[ContinuousLinearMap.mul ℝ ℂ; U] :=
      Finset.sum_congr rfl (fun K _ => hPair K)
    _ = _ := by
      rw [← VectorMeasure.integral_finsetSum _ (fun K _ => hI K)]
      simp_rw [hPoint]
      rw [VectorMeasure.integral_fun_sub hp hk, map_sub, hWick]
      exact congrArg (_ - ·) (coord_rootedJetWord D L β dirs U u).symm

end TiltedIsing.Impl.RG.Weak51.WardMerger
