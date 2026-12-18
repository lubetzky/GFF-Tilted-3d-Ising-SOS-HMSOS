-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowNativeMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordActivitySubwords
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTaylorList
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCutoff
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionActivity
import Mathlib.Tactic

/-! # The signed cutoff-zero correction scalar on the original source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance correctionRowsRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance correctionRowsSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The finite correction factor of the cutoff-zero ultraviolet window
is the signed BBF scalar over the unshifted labelled word. The cutoff
limits only the finite section of the outer input and the quadratic
compensator enters in the empty subword. -/
theorem physicalT3_nativeUV_correctionWindow_hasSum_of_subwordMass
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (hV : ∀ x : Fin 2 × V, vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites d)
    (P : PhysicalDispersionSetup) {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p)
    (cut : ℕ) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut) (hcut₀ : Fintype.card (Fin 2 × V) ≤ 2*cut) (hcut₂ : 2 ≤ 2*cut)
    (a c : {x : ℝ // 0 < x}) (U : ℝ≥0∞) (hU : U ≠ ⊤)
    (hbound : ∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 c.val
          (firstTreeWindowSite sites f) i) (firstTreeWindowOutput sites f) a.val root) ≤ U)
    {R : ℝ} (hR : 0 < R) (hsum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J)
    (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm
      (fun S b => movingFirstStepMarkedWindowCoefficient Q K L M sites z S b
        (W.image firstTreePatchVertexEquiv)) a c ρ < ⊤)
    (q : ℕ) (marks : Fin (q+1) → CoefficientRgEdge) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let project := (vacuumPlanarSpatial_outerSubstitution V p (vacuumPlanarSpatial_jetGenerator ix)).comp
      (initialEndpoint_windowGeneratorMap sites d)
    let lift := project.comp (firstStepGaussianLinearGeneratorMap B A)
    let C₀ : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      gc.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let J₀ := vacuumPlanarSpatial_windowCompensator P V ix
    let Z (t : Fin (q+1) → ℂ) := allWordPlanarWindowPolynomial D β ξ K.weights marks W loc t
    let Y t := finiteVolumeShellMoment fast LinearMap.id lift (Z t)
    let Cfun t := gaussianCovarianceFunctional C₀ (IsNilpotent.exp
      (finiteVolumeConnectedInteraction ((grassmannScalarPart m (Y t))⁻¹ • Y t) + bilinearForm m J₀))
    let W' := W.image firstTreePatchVertexEquiv
    let ordinary S := vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W'
    let marked S b := movingFirstStepMarkedWindowCoefficient Q K L M sites z S b W'
    let J := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
    let Uwin := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    (∀ mask, let e := List.ofFn (allWordSubword (q+1) mask marks)
      Summable (fun i => ‖bulkVacuumBBFRow gc (vacuumPlanarSpatialRestrict V Uwin) e i‖)) →
    grassmannScalarPart m (Y 0) ≠ 0 →
    HasSum (bulkVacuumBBFRow gc (vacuumPlanarSpatialRestrict V Uwin) (List.ofFn marks))
      (((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
        (fun t => Complex.log (Cfun t / Cfun 0)) 0 (allWordCoordinateDirection (q+1))) := by
  classical
  intro site fast B A project lift C₀ J₀ Z Y Cfun W' ordinary marked J Uwin hMass hBase
  let v := allWordCoordinateDirection (q+1)
  let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
  let X₀ (t : Fin (q+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs W,
    vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights marks t) P
  let Rwin := vacuumPlanarSpatialRestrict V Uwin
  let f := allWordRawGerm Rwin marks
  let X₁ t := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)
  let L₀ (r : ℕ) (t : Fin (q+1) → ℂ) := vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries F₀.toLinearMap (X₀ t)) (r+1))
  have hX₀ := allWord_outerInsertion_analyticAt D β ξ K.weights marks W loc 0
  have hf := allWordRawGerm_analyticAt Rwin marks (0 : Fin (q+1) → ℂ)
  have hX₁ := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f 0 hf
  have hL₀ (r : ℕ) : AnalyticAt ℂ (L₀ r) 0 :=
    ((vacuumPlanarSpatial_positivePart m).toContinuousLinearMap.analyticAt _).comp
      (vacuumPlanarSpatial_logOrder_analyticAt F₀ hX₀ (r+1))
  let labels (i : Fin (q+1)) : CoefficientRgEdge := ((i.val,0),0)
  have hLabels : Function.Injective labels := by
    intro i j he
    exact Fin.ext (Int.ofNat_inj.mp (congrArg (fun v : CoefficientRgEdge => v.1.1) he))
  let decode : CoefficientRgEdge → CoefficientRgEdge := marks ∘ Function.invFun labels
  have hDecode : decode ∘ labels = marks :=
    funext fun i => congrArg marks (Function.leftInverse_invFun hLabels i)
  let d₁ := allWordRawGermDirection labels
  let length (mask : Fin (q+1) → Bool) := allWordSubwordLength (q+1) mask
  let slots (mask : Fin (q+1) → Bool) := allWordSubword (q+1) mask id
  let u (mask : Fin (q+1) → Bool) := allWordSubword (q+1) mask marks
  let word (mask : Fin (q+1) → Bool) := List.ofFn (u mask)
  have hInput (mask : Fin (q+1) → Bool) :
      ((length mask).factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ (length mask) X₁ 0 (allWordSubword (q+1) mask v) =
        vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (Uwin (word mask)) := by
    let i := allWordSubword (q+1) mask labels
    have hDir : d₁ ∘ i = allWordSubword (q+1) mask v := by
      unfold i
      rw [← allWordSubword_comp]
      congr 1
      exact funext (allWordRawGermDirection_apply_label labels hLabels)
    have h := vacuumPlanarSpatial_rawPolynomial_taylor V (2*cut) ix f 0 hf d₁ (List.ofFn i)
    dsimp only at h
    rw [allWordRawGerm_taylor_subword Rwin marks labels hLabels mask,
      vacuumPlanarSpatial_rawPolynomial_restrict] at h
    have he := allWord_iteratedTaylor_of_listOfFn X₁ 0 d₁ i
    rw [hDir] at he
    exact he.symm.trans h
  have hOut : HasSum (fun r => allWordLabelledJet 0 (q+1) v (L₀ r))
      (allWordLabelledJet 0 (q+1) v X₁ - allWordLabelledJet 0 (q+1) v (fun _ => bilinearForm m J₀)) := by
    apply allWordLabelledJet_hasSum_sub_compensator_of_taylor_hasSum _ _ _ _ hL₀ _ hX₁
    intro mask
    let w := word mask
    let k := length mask
    have hLen : w.length = k := List.length_ofFn
    let inds : Fin w.length → Fin (q+1) := slots mask ∘ Fin.cast hLen
    have hslots : u mask = marks ∘ slots mask := by
      rw [← allWordSubword_comp]
      rfl
    have hInds (i : Fin w.length) : marks (inds i) = w.get i :=
      (congrFun hslots (Fin.cast hLen i)).symm.trans (List.get_ofFn (u mask) i).symm
    have hs := allWord_outerActivity_hasSum_of_outputBounds Q K z heven L M marks sites W loc s
      hsite V ix hV P p (2*cut) hcut₀ hcut₂ a c U hU hbound hR hsum ρ hρ hw w inds hInds
    have hDirections : v ∘ inds = (allWordSubword (q+1) mask v) ∘ Fin.cast hLen :=
      congrArg (fun t => t ∘ Fin.cast hLen) (allWordSubword_comp v (q+1) mask id).symm
    have hTaylor (r : ℕ) :
        (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length (L₀ r) 0 (v ∘ inds) =
          (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (L₀ r) 0 (allWordSubword (q+1) mask v) := by
      rw [hDirections]
      exact allWord_iteratedTaylor_cast hLen (L₀ r) 0 _
    have h₀ : w = [] ↔ k = 0 :=
      List.eq_nil_iff_length_eq_zero.trans (iff_of_eq (congrArg (· = 0) hLen))
    dsimp only at hs
    unfold allWordCoordinateDirection at v
    change HasSum (fun r => (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length
      (L₀ r) 0 (v ∘ inds) + if w = [] ∧ r = 0 then bilinearForm m J₀ else 0)
      (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (vacuumPlanarSpatialRestrict V Uwin w)) at hs
    rw [vacuumPlanarSpatial_rawPolynomial_restrict] at hs
    change HasSum _ (((length mask).factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ (length mask) X₁ 0 (allWordSubword (q+1) mask v))
    rw [hInput mask]
    refine hs.congr_fun (fun r => ?_)
    rw [hTaylor]
    congr 1
    exact if_congr (and_congr h₀.symm Iff.rfl) rfl rfl
  have hCut w n (a₀ : Fin n → JetLeg) x hn : Rwin w n a₀ x = 0 :=
    vacuumPlanarSpatial_restrictedOuter_eq_zero_of_card_lt ordinary marked a c ρ hρ hw J V
      w n (hcut.trans_lt hn) a₀ x
  have hSupport := vacuumPlanarSpatial_restrict_restrict V Uwin
  have hNative := allWord_nativeVacuumSignedReadout_hasSum_of_subwordMass
    gc V cut ix q Rwin marks labels hLabels decode hDecode hCut (fun mask => hSupport.symm ▸ hMass mask)
  have hLog := physicalT3_nativeUV_correctionWindowTaylor_eq_of_outerActivity
    fast C₀ J₀ lift X₀ X₁ 0 (q+1) v hX₀ hX₁
    ((grassmannEvenPositiveSupports n).card+1) ((grassmannEvenPositiveSupports m).card+1)
    (fun t => vacuumPlanarSpatial_outerInsertion_pow_eq_zero W loc _)
    (fun t => vacuumPlanarSpatial_rawPolynomial_pow_eq_zero V (2*cut) ix (f t))
    (allWordPlanarWindowPolynomial_even D β ξ K.weights marks W loc)
    hOut hBase hNative.1
  change iteratedFDeriv ℂ (q+1) (fun t => Complex.log (Cfun t / Cfun 0)) 0
    (allWordCoordinateDirection (q+1)) = _ at hLog
  rw [hLog]
  exact hNative.2.1.congr_fun (fun i => congrArg
    (fun K => bulkVacuumBBFRow gc K (List.ofFn marks) i) hSupport.symm)

end TiltedIsing.Impl.RG.Packet3
