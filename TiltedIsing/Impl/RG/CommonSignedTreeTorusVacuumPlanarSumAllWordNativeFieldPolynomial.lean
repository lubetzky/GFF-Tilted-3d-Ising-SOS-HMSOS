-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeFieldRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeField
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCorrectionDictionary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNativeOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTaylorList
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionDegreeRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeEvaluation
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Evaluate the projected native field on the same spatial section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped FirstSourceGaussianBanach

noncomputable local instance allWordNativePolynomialRing (d : ℕ) : IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance allWordNativePolynomialSMul (d : ℕ) : ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

private noncomputable def allWordNativeFieldTop {B : Type*}
    [NormedRing B] [NormedAlgebra ℂ B] : (m : ℕ) → AllWordLabelledJet B m →L[ℂ] B
  | 0 => ContinuousLinearMap.id ℂ B
  | m+1 =>
    let snd : AllWordLabelledJet B (m+1) →ₗ[ℂ] AllWordLabelledJet B m :=
      { toFun := fun a => a.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    (allWordNativeFieldTop m).comp (snd.mkContinuous 1 (fun a => by
      let z : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := a
      change ‖z.snd‖ ≤ 1 * ‖z‖
      rw [one_mul, TrivSqZeroExt.norm_def z]
      exact le_add_of_nonneg_left (norm_nonneg _)))

private theorem allWordNativeFieldTop_apply {B : Type*}
    [NormedRing B] [NormedAlgebra ℂ B] (m : ℕ) (a : AllWordLabelledJet B m) :
    allWordNativeFieldTop m a = AllWordLabelledJet.coeff m (fun _ => true) a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [allWordNativeFieldTop]
    exact ih a.snd

/-- The projected connected field Taylor coefficient is the exterior
polynomial of the signed ordered field on the original restricted input. -/
theorem allWord_nativeProjectedField_eq_raw_of_subwordMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData)
    {n : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin n ≃ JetLeg × V)
    (hSize : Fintype.card (JetLeg × V) ≤ 2*cut)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes)
    (m : ℕ) (U : SourceWord → Raw) (w labels : Fin (m+1) → CoefficientRgEdge)
    (h : Function.Injective labels) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hf : f ∘ labels = w)
    (hU : vacuumPlanarSpatialRestrict V U = U)
    (hCut : ∀ u n (a : Fin n → JetLeg) (x : Fin n → Pt), 2*cut < n → U u n a x = 0)
    (hAlt : ∀ n a x, jetKernelOneStepAlternating (U (List.ofFn w) n) a x = U (List.ofFn w) n a x)
    (hRoot : ∀ k a (x : Fin (k+2) → V),
      Summable (fun i => ‖orderedFieldRoot g U (List.ofFn w) i (k+2) a (Subtype.val ∘ x)‖))
    (hMass : ∀ mask, let e := List.ofFn (allWordSubword (m+1) mask w)
      Summable (fun i => ‖bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e i‖)) :
    let C : Matrix (Fin n) (Fin n) ℂ := fun i j => g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let P := (G.projection (physicalNativeShellChart O) 1).comp emit
    let F := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id P
    let X (t : Fin (m+1) → ℂ) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (allWordRawGerm U w t)
    let Z t := F (NormedSpace.exp (X t))
    let Q t := finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes (Z t))⁻¹ • Z t)
    let v := allWordCoordinateDirection (m+1)
    grassmannScalarPart G.modes (Z 0) ≠ 0 ∧
      ((m+1).factorial : ℂ)⁻¹ • iteratedFDeriv ℂ (m+1) Q 0 v =
        ExteriorAlgebra.map P (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
          (orderedField g U (List.ofFn w))) := by
  classical
  intro C P F X Z Q v
  let e := List.ofFn labels
  let d := allWordRawGermDirection labels
  let germ := allWordRawGerm U w
  let K := vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput germ d 0)
  have hGerm := allWordRawGerm_analyticAt U w (0 : Fin (m+1) → ℂ)
  have hKCut (u n a x) (hn : 2*cut < n) : K u n a x = 0 := by
    have he : (fun t : Fin (m+1) → ℂ => germ t n a x) = fun _ => 0 :=
      funext (allWordRawGerm_eq_zero_of_coordinates U w n a x (fun b => hCut b n a x hn))
    unfold K vacuumPlanarSpatialRestrict vacuumPlanarSpatialTaylorInput
    have hD (ds : List (Fin (m+1) → ℂ)) :
        sourceDirectionalDerivative ds (fun _ : Fin (m+1) → ℂ => (0 : ℂ)) 0 = 0 := by
      cases ds with
      | nil => rfl
      | cons y ys => exact congrFun (sourceDirectionalDerivative_const_of_ne_nil
          (y :: ys) (List.cons_ne_nil y ys) 0) 0
    simp only [he,hD,mul_zero,ite_self]
  have he : e.map f = List.ofFn w := by
    unfold e
    rw [List.map_ofFn]
    exact congrArg List.ofFn hf
  have hRows (i : OrderedFieldRoot) : orderedFieldRoot g K e i = orderedFieldRoot g U (List.ofFn w) i := by
    have hEq := allWord_nativeFieldRoot_eq_of_labelMap g V U w labels h f hf e (List.Sublist.refl _) i
    dsimp only at hEq
    rw [he,hU] at hEq
    exact hEq
  have hKE : K e = U (List.ofFn w) := hRows (.inl ())
  have hAltK n a x : jetKernelOneStepAlternating (K e n) a x = K e n a x := by
    rw [hKE]
    exact hAlt n a x
  have hRootK (k : ℕ) (a : Fin (k+2) → JetLeg) (x : Fin (k+2) → V) :
      Summable (fun i => ‖orderedFieldRoot g K e i (k+2) a (Subtype.val ∘ x)‖) :=
    (hRoot k a x).congr (fun i => congrArg (fun U : Raw => ‖U (k+2) a (Subtype.val ∘ x)‖) (hRows i).symm)
  have hRaw := allWord_correctionDictionary_hasSum_of_rootMass g V cut ix hSize e germ 0
    d hGerm hKCut hAltK hRootK
  dsimp only at hRaw
  let Pₐ := (ExteriorAlgebra.map P).toLinearMap.toContinuousLinearMap
  have hS := hRaw.map Pₐ.toLinearMap Pₐ.continuous
  let E₀ := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
  let log₀ (r : ℕ) t := vacuumPlanarSpatial_positivePart n
    (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E₀ (X t)) (r+1))
  have hRawEq (r : ℕ) : ((e.length.factorial : ℂ)⁻¹) •
      iteratedFDeriv ℂ e.length (log₀ r) 0 (d ∘ e.get) = vacuumPlanarSpatial_rawPolynomial V
        (2*cut) ix (vacuumPlanarSpatial_correctionOrderRaw g K e r) :=
    vacuumPlanarSpatial_orderTaylor_eq_correctionOrderRaw_of_cutoff g V cut ix r hSize e germ 0
      d hGerm hKCut
  have hS' : HasSum (fun r => Pₐ (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
      (vacuumPlanarSpatial_correctionOrderRaw g K e r))) (Pₐ (vacuumPlanarSpatial_rawPolynomial V
        (2*cut) ix (vacuumPlanarSpatialRestrict V (orderedField g K) e))) :=
    hS.congr_fun (fun r => congrArg Pₐ (hRawEq r).symm)
  let log (r : ℕ) t := vacuumPlanarSpatial_positivePart G.modes
    (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t)) (r+1))
  have hEq (r : ℕ) : ((e.length.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ e.length (log r) 0 (d ∘ e.get) =
      Pₐ (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (vacuumPlanarSpatial_correctionOrderRaw g K e r)) :=
    vacuumPlanarSpatial_projectedNativeOrderTaylor_eq_raw G O g V cut ix hSize emit r e germ 0 d hGerm hKCut
  have hPhysical := allWord_nativeFieldActivity_hasSum_of_subwordMass g V cut ix P m U w labels h f hf hCut hMass
  have hDir : d ∘ labels = v := funext (allWordRawGermDirection_apply_label labels h)
  have hLog (r : ℕ) : AnalyticAt ℂ (log r) 0 :=
    ((vacuumPlanarSpatial_positivePart G.modes).toContinuousLinearMap.analyticAt _).comp
      (vacuumPlanarSpatial_logOrder_analyticAt F
        (vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix germ 0 hGerm) (r+1))
  -- The order map is continuous on the finite exterior section.
  let L := allWordNativeFieldTop (B := Algebra G.modes) (m+1)
  let scale := ((m+1).factorial : ℂ)⁻¹
  have hP : HasSum (fun r => allWordLabelledJet 0 (m+1) v (log r))
      (allWordLabelledJet 0 (m+1) v Q) := hPhysical.2
  have hQ := (hP.map L.toLinearMap.toAddMonoidHom L.continuous).const_smul scale
  have hCoeff (r : ℕ) : scale • L (allWordLabelledJet 0 (m+1) v (log r)) =
      ((e.length.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ e.length (log r) 0 (d ∘ e.get) := by
    simp only [L,scale,allWordNativeFieldTop_apply,
      allWordLabelledJet_top_eq_iteratedFDeriv _ _ _ _ (hLog r)]
    have he := allWord_iteratedTaylor_of_listOfFn (log r) 0 d labels
    rw [hDir] at he
    exact he.symm
  have hEnd := hQ.unique (hS'.congr_fun (fun r => (hCoeff r).trans (hEq r)))
  -- Replace the synthetic subwords pointwise before the exterior map.
  have hOrder : orderedField g K e = orderedField g U (List.ofFn w) := by
    funext n a x
    unfold orderedField
    rw [hKE]
    congr 1
    apply tsum_congr
    intro j
    apply tsum_congr
    intro i
    exact congrFun (congrFun (congrFun (hRows (.inr (.inr ⟨j,i⟩))) n) a) x
  have hX : AnalyticAt ℂ X 0 := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix germ 0 hGerm
  have hZ : AnalyticAt ℂ Z 0 := (F.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) (X 0)).comp hX)
  have hNorm := allWord_fieldNormalized_analyticAt Z 0 hZ hPhysical.1
  have hAnalytic : AnalyticAt ℂ Q 0 := by
    exact allWord_connected_analyticAt_of_normalized _ _ hNorm
  refine ⟨hPhysical.1,?_⟩
  change scale • L (allWordLabelledJet 0 (m+1) v Q) = _ at hEnd
  simp only [L,scale,allWordNativeFieldTop_apply,
    allWordLabelledJet_top_eq_iteratedFDeriv _ _ _ _ hAnalytic] at hEnd
  have hPoly := (vacuumPlanarSpatial_rawPolynomial_restrict V (2*cut) ix (orderedField g K) e).trans
    (congrArg (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix) hOrder)
  exact hEnd.trans (congrArg Pₐ hPoly)

end TiltedIsing.Impl.RG.Packet3

