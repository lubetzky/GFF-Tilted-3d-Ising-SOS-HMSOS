-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFiniteMoment
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCorrectionWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordActivitySubwords
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTaylorList
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowNativeMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # The finite outer and correction activities at every labelled order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

noncomputable local instance allWordFiniteActivitiesRing (m : ℕ) : IsTopologicalRing (Algebra m) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra m) inferInstance

noncomputable local instance allWordFiniteActivitiesSMul (m : ℕ) : ContinuousSMul ℂ (Algebra m) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra m).norm_smul_le).continuousSMul

/-- The outer signed activities and the correction use the same
labelled source coordinates and the actual spatially restricted kernels.
The compensator occurs only in the empty source coefficient. -/
theorem allWord_finiteActivities_of_subwordMass
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (hV : ∀ x : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites d)
    (P : PhysicalDispersionSetup) {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p)
    (cut : ℕ) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (hcut₀ : Fintype.card (Fin 2 × V) ≤ 2*cut) (hcut₂ : 2 ≤ 2*cut)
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
    {κ s₀ Ci Cg Cp ρ₁ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing gc s₀) κ s₀ Ci Cg Cp) (hρ₁ : 0 < ρ₁)
    (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ₁ s₀))
    (q : ℕ) (marks : Fin (q+1) → CoefficientRgEdge) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B₀ (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A₀ (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let project := (vacuumPlanarSpatial_outerSubstitution V p (vacuumPlanarSpatial_jetGenerator ix)).comp
      (initialEndpoint_windowGeneratorMap sites d)
    let lift := project.comp (firstStepGaussianLinearGeneratorMap B₀ A₀)
    let C₀ : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      gc.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let J₀ := vacuumPlanarSpatial_windowCompensator P V ix
    let W' := W.image firstTreePatchVertexEquiv
    let ordinary S := vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W'
    let marked S b := movingFirstStepMarkedWindowCoefficient Q K L M sites z S b W'
    let J := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
    let Uwin := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    let U' := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V Uwin))

    let E := Finset.univ.image marks
    let evt (i : Fin (q+1)) : E := ⟨marks i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let v := allWordCoordinateDirection (q+1)
    let S := vacuumPlanarSpatialSourceScatter evt
    let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let F₁ := vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id LinearMap.id
    let X₀ (t : Fin (q+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights marks t) P
    let f₁ := vacuumPlanarSpatial_outerWindowGerm ordinary marked J E
    let X₁' (t : CoefficientRgFiniteSource E) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f₁ t)
    let X₁ := X₁' ∘ S
    let f₂ := allWordRawGerm U' marks
    let X₂ (t : Fin (q+1) → ℂ) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f₂ t)
    let d₁ := vacuumPlanarSpatial_outerWindowDirection E
    let j := bilinearForm m J₀
    let L₀ (r : ℕ) (t : Fin (q+1) → ℂ) := vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₀.toLinearMap (X₀ t)) (r+1))
    let L₁' (r : ℕ) (t : CoefficientRgFiniteSource E) := vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F₁.toLinearMap (X₁' t)) (r+1))
    let L₁ (r : ℕ) := L₁' r ∘ S
    (∀ w n α x, ‖Uwin w n α x‖ ≤ ‖B w n α x‖) →
    (∀ mask k a (x : Fin (k+2) → V), let w := List.ofFn (allWordSubword (q+1) mask marks)
      Summable (vacuumPlanarCorrectionRootEnvelope gc B w (k+2) a (Subtype.val ∘ x))) →
    AnalyticAt ℂ X₀ 0 ∧ AnalyticAt ℂ X₁ 0 ∧ AnalyticAt ℂ X₂ 0 ∧
    HasSum (fun r => allWordLabelledJet 0 (q+1) v (L₀ r))
      (allWordLabelledJet 0 (q+1) v X₁ - allWordLabelledJet 0 (q+1) v (fun _ => j)) ∧
    HasSum (fun r => allWordLabelledJet 0 (q+1) v (L₁ r)) (allWordLabelledJet 0 (q+1) v X₂) ∧
    (∀ t, X₀ t^((grassmannEvenPositiveSupports n).card+1) = 0) ∧
    (∀ t, X₁ t^((grassmannEvenPositiveSupports m).card+1) = 0) ∧
    (∀ t, X₂ t^((grassmannEvenPositiveSupports m).card+1) = 0) ∧
    allWordLabelledJetAlgebraMap (ExteriorAlgebra.algebraMapInv : Algebra m →ₐ[ℂ] ℂ) (q+1)
      (allWordLabelledJet 0 (q+1) v X₂) = 0 := by
  classical
  intro site fast B₀ A₀ project lift C₀ J₀ W' ordinary marked J Uwin U'
    E evt v S F₀ F₁ X₀ f₁ X₁' X₁ f₂ X₂ d₁ j L₀ L₁' L₁ hdom hRoots
  have hX₀ : AnalyticAt ℂ X₀ 0 := allWord_outerInsertion_analyticAt D β ξ K.weights marks W loc 0
  have hf₁ := vacuumPlanarSpatial_outerWindowGerm_analyticAt ordinary marked J E a c ρ hρ hw
  have hf₂ := allWordRawGerm_analyticAt U' marks (0 : Fin (q+1) → ℂ)
  have hX₁' : AnalyticAt ℂ X₁' 0 := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f₁ 0 hf₁
  have hX₁ : AnalyticAt ℂ X₁ 0 := hX₁'.comp_of_eq (S.analyticAt _) (map_zero S)
  have hX₂ : AnalyticAt ℂ X₂ 0 := vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f₂ 0 hf₂
  have hL₀ (r : ℕ) : AnalyticAt ℂ (L₀ r) 0 :=
    ((vacuumPlanarSpatial_positivePart m).toContinuousLinearMap.analyticAt _).comp
      (vacuumPlanarSpatial_logOrder_analyticAt F₀ hX₀ (r+1))
  have hL₁' (r : ℕ) : AnalyticAt ℂ (L₁' r) 0 :=
    ((vacuumPlanarSpatial_positivePart m).toContinuousLinearMap.analyticAt _).comp
      (vacuumPlanarSpatial_logOrder_analyticAt F₁ hX₁' (r+1))
  have hL₁ (r : ℕ) : AnalyticAt ℂ (L₁ r) 0 := (hL₁' r).comp_of_eq (S.analyticAt _) (map_zero S)
  let length (mask : Fin (q+1) → Bool) := allWordSubwordLength (q+1) mask
  let slots (mask : Fin (q+1) → Bool) := allWordSubword (q+1) mask id
  let u (mask : Fin (q+1) → Bool) := allWordSubword (q+1) mask marks
  let word (mask : Fin (q+1) → Bool) := List.ofFn (u mask)
  have hslots (mask : Fin (q+1) → Bool) : u mask = marks ∘ slots mask := by
    rw [← allWordSubword_comp]
    rfl
  have hpos (mask : Fin (q+1) → Bool) : ∀ a ∈ word mask, a ∈ E := by
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    rw [hslots mask]
    exact (evt (slots mask i)).property
  have hD₁ (i : Fin (q+1)) : d₁ (marks i) = Pi.single (evt i) 1 :=
    dite_eq_left (evt i).property
  have hScatter (mask : Fin (q+1) → Bool) (P : CoefficientRgFiniteSource E → Algebra m)
      (hP : AnalyticAt ℂ P 0) :
      iteratedFDeriv ℂ (length mask) (P ∘ S) 0 (allWordSubword (q+1) mask v) =
        iteratedFDeriv ℂ (length mask) P 0 (d₁ ∘ u mask) := by
    have he : allWordSubword (q+1) mask v = v ∘ slots mask := by
      rw [← allWordSubword_comp]
      rfl
    rw [he]
    refine (allWord_scatter_iteratedFDeriv evt P hP (slots mask)).trans ?_
    apply congrArg (iteratedFDeriv ℂ (length mask) P 0)
    funext i
    exact (hD₁ (slots mask i)).symm.trans (congrArg d₁ (congrFun (hslots mask) i).symm)
  have hInput₁ (mask : Fin (q+1) → Bool) :
      ((length mask).factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ (length mask) X₁ 0 (allWordSubword (q+1) mask v) =
        vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (Uwin (word mask)) := by
    have h := vacuumPlanarSpatial_rawPolynomial_taylor V (2*cut) ix f₁ 0 hf₁ d₁ (word mask)
    dsimp only at h
    rw [vacuumPlanarSpatial_outerWindowGerm_taylor ordinary marked J E a c ρ hρ hw,
      ite_eq_left (hpos mask)] at h
    rw [hScatter mask X₁' hX₁']
    exact (allWord_iteratedTaylor_of_listOfFn X₁' 0 d₁ (u mask)).symm.trans h
  have hOut : HasSum (fun r => allWordLabelledJet 0 (q+1) v (L₀ r))
      (allWordLabelledJet 0 (q+1) v X₁ - allWordLabelledJet 0 (q+1) v (fun _ => j)) := by
    apply allWordLabelledJet_hasSum_sub_compensator_of_taylor_hasSum _ _ _ _ hL₀ _ hX₁
    intro mask
    let k := length mask
    let w := word mask
    have hLen : w.length = k := List.length_ofFn
    let inds : Fin w.length → Fin (q+1) := slots mask ∘ Fin.cast hLen
    have hInds (i : Fin w.length) : marks (inds i) = w.get i := by
      exact (congrFun (hslots mask) (Fin.cast hLen i)).symm.trans (List.get_ofFn (u mask) i).symm
    have hs := allWord_outerActivity_hasSum_of_outputBounds Q K z heven L M marks sites
      W loc s hsite V ix hV P p (2*cut) hcut₀ hcut₂ a c U hU hbound hR hsum ρ hρ hw w inds hInds
    have hDirections : v ∘ inds = (allWordSubword (q+1) mask v) ∘ Fin.cast hLen := by
      exact congrArg (fun t => t ∘ Fin.cast hLen) (allWordSubword_comp v (q+1) mask id).symm
    have hTaylor (r : ℕ) :
        (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length (L₀ r) 0 (v ∘ inds) =
          (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (L₀ r) 0 (allWordSubword (q+1) mask v) := by
      rw [hDirections]
      exact allWord_iteratedTaylor_cast hLen (L₀ r) 0 _
    have h₀ : w = [] ↔ k = 0 :=
      List.eq_nil_iff_length_eq_zero.trans (iff_of_eq (congrArg (· = 0) hLen))
    dsimp only at hs
    change HasSum (fun r => (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length
      (L₀ r) 0 (fun i => Pi.single (inds i) 1) + if w = [] ∧ r = 0 then j else 0) _ at hs
    have hd : (fun i => Pi.single (inds i) (1 : ℂ)) = v ∘ inds := rfl
    simp only [hd] at hs
    rw [vacuumPlanarSpatial_rawPolynomial_restrict] at hs
    change HasSum _ (((length mask).factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ (length mask) X₁ 0 (allWordSubword (q+1) mask v))
    rw [hInput₁ mask]
    simp only [hTaylor,h₀] at hs
    exact hs
  let labels (i : Fin (q+1)) : CoefficientRgEdge := ((i.val,0),0)
  have hLabels : Function.Injective labels := by
    intro i j he
    apply Fin.ext
    exact Int.ofNat_inj.mp (congrArg (fun v : CoefficientRgEdge => v.1.1) he)
  let d₂ := allWordRawGermDirection labels
  have hInput₂ (mask : Fin (q+1) → Bool) :
      ((length mask).factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ (length mask) X₂ 0 (allWordSubword (q+1) mask v) =
        vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (U' (word mask)) := by
    let x := allWordSubword (q+1) mask labels
    have hDir : d₂ ∘ x = allWordSubword (q+1) mask v := by
      unfold x
      rw [← allWordSubword_comp]
      congr 1
      exact funext (allWordRawGermDirection_apply_label labels hLabels)
    have h := vacuumPlanarSpatial_rawPolynomial_taylor V (2*cut) ix f₂ 0 hf₂ d₂ (List.ofFn x)
    dsimp only at h
    rw [allWordRawGerm_taylor_subword U' marks labels hLabels mask] at h
    have he := allWord_iteratedTaylor_of_listOfFn X₂ 0 d₂ x
    rw [hDir] at he
    exact he.symm.trans h
  have hCorr : HasSum (fun r => allWordLabelledJet 0 (q+1) v (L₁ r))
      (allWordLabelledJet 0 (q+1) v X₂) := by
    rw [allWordLabelledJet_eq_table_of_taylor _ _ _ _ hX₂ _ hInput₂]
    apply allWordLabelledJet_hasSum_of_taylor_hasSum _ _ _ _ hL₁
    intro mask
    have hs := allWord_correctionWindow_hasSum_of_rootEnvelope gc V cut ix hcut
      ordinary marked J E a c ρ hρ hw G hρ₁ B hB hSector (word mask) (hpos mask) (hRoots mask) hdom
    change HasSum (fun r => ((word mask).length.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ (word mask).length (L₁' r) 0 (d₁ ∘ (word mask).get)) _ at hs
    refine hs.congr_fun (fun r => ?_)
    exact (congrArg (((length mask).factorial : ℂ)⁻¹ • ·) (hScatter mask (L₁' r) (hL₁' r))).trans
      (allWord_iteratedTaylor_of_listOfFn (L₁' r) 0 d₁ (u mask)).symm
  let N := (grassmannEvenPositiveSupports m).card+1
  have hN (t : Fin (q+1) → ℂ) : X₂ t^N = 0 :=
    vacuumPlanarSpatial_rawPolynomial_pow_eq_zero V (2*cut) ix (f₂ t)
  let ε : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hAug : allWordLabelledJetAlgebraMap ε (q+1) (allWordLabelledJet 0 (q+1) v X₂) = 0 := by
    have hZero (t : Fin (q+1) → ℂ) : ε (X₂ t) = 0 := by
      apply eq_zero_of_pow_eq_zero (n := N)
      rw [← map_pow,hN,map_zero]
    have he : ε ∘ X₂ = fun _ => 0 := funext hZero
    have h := allWordLabelledJet_mapAlgebra ε hε 0 (q+1) v X₂ hX₂
    exact h.symm.trans ((congrArg (allWordLabelledJet 0 (q+1) v) he).trans
      (allWordLabelledJet_zero 0 (q+1) v))
  exact ⟨hX₀,hX₁,hX₂,hOut,hCorr,
    (fun t => vacuumPlanarSpatial_outerInsertion_pow_eq_zero W loc _),
    (fun t => vacuumPlanarSpatial_rawPolynomial_pow_eq_zero V (2*cut) ix (f₁ (S t))),hN,hAug⟩

end TiltedIsing.Impl.RG.Packet3

