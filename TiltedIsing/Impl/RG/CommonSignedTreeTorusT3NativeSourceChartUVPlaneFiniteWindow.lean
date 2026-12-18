-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFiniteActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneCompensatedJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordNativeFieldPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionWindowDictionary
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowNativeMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import Mathlib.Tactic

import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTaylorList
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawGerm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell

/-! # The actual normalized finite field window at arbitrary labelled order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

noncomputable local instance allWordFiniteFieldWindowRing (m : ℕ) : IsTopologicalRing (Algebra m) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra m) inferInstance

noncomputable local instance allWordFiniteFieldWindowSMul (m : ℕ) : ContinuousSMul ℂ (Algebra m) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra m).norm_smul_le).continuousSMul

/-- The normalized finite compensated window produces the ordered UV
correction on each labelled word, after the cutoff-zero emission. -/
theorem allWord_finiteCorrectionWindow_eq_raw_of_subwordMass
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
    {T : RGTorusShape} (Ggrid : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace Ggrid.modes)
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
    let Z (t : Fin (q+1) → ℂ) := allWordPlanarWindowPolynomial D β ξ K.weights marks W loc t
    let Y₀ t := finiteVolumeShellMoment fast LinearMap.id lift (Z t)
    let Y₁ t := finiteVolumeShellMoment C₀ LinearMap.id LinearMap.id (Y₀ t * bilinearExp m J₀)
    let pr := (Ggrid.projection (physicalNativeShellChart A) 0).comp emit
    let Y t := ExteriorAlgebra.map pr (Y₁ t)
    let read t := finiteVolumeConnectedInteraction ((grassmannScalarPart Ggrid.modes (Y t))⁻¹ • Y t)
    let W' := W.image firstTreePatchVertexEquiv
    let ordinary S := vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W'
    let marked S b := movingFirstStepMarkedWindowCoefficient Q K L M sites z S b W'
    let J := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
    let Uwin := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    let U' := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V Uwin))

    (∀ w n α x, ‖Uwin w n α x‖ ≤ ‖B w n α x‖) →
    (∀ mask k a (x : Fin (k+2) → V), let w := List.ofFn (allWordSubword (q+1) mask marks)
      Summable (vacuumPlanarCorrectionRootEnvelope gc B w (k+2) a (Subtype.val ∘ x))) →
    grassmannScalarPart m (Y₁ 0) ≠ 0 →
    AnalyticAt ℂ read 0 ∧
    ((q+1).factorial : ℂ)⁻¹ • iteratedFDeriv ℂ (q+1) read 0 (allWordCoordinateDirection (q+1)) =
      ExteriorAlgebra.map pr (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
        (U' (List.ofFn marks))) := by
  classical
  intro site fast B₀ A₀ project lift C₀ J₀ Z Y₀ Y₁ pr Y read W' ordinary marked J Uwin U'
    hdom hRoots hBase
  let E := Finset.univ.image marks
  let evt (i : Fin (q+1)) : E := ⟨marks i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let v := allWordCoordinateDirection (q+1)
  let S := vacuumPlanarSpatialSourceScatter evt
  let X₀ (t : Fin (q+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs W,
    vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights marks t) P
  let f₁ := vacuumPlanarSpatial_outerWindowGerm ordinary marked J E
  let X₁' (t : CoefficientRgFiniteSource E) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f₁ t)
  let X₁ := X₁' ∘ S
  let f₂ := allWordRawGerm U' marks
  let X₂ (t : Fin (q+1) → ℂ) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f₂ t)
  obtain ⟨hX₀,hX₁,hX₂,hOut,hCorr,hN₀,hN₁,hN₂,hAug⟩ :=
    allWord_finiteActivities_of_subwordMass Q K z heven L M sites W loc s hsite V ix hV P gc
      cut hcut hcut₀ hcut₂ a c U hU hbound hR hsum ρ hρ hw G hρ₁ B hB hSector q marks hdom hRoots
  let labels (i : Fin (q+1)) : CoefficientRgEdge := ((i.val,0),0)
  have hLabels : Function.Injective labels := by
    intro i j he
    apply Fin.ext
    exact Int.ofNat_inj.mp (congrArg (fun v : CoefficientRgEdge => v.1.1) he)
  let N₀ := (grassmannEvenPositiveSupports n).card+1
  let N := (grassmannEvenPositiveSupports m).card+1
  have hJet := allWord_finiteCorrection_logJet_eq_of_activitySums fast C₀ J₀ lift
    X₀ X₁ X₂ 0 (q+1) v hX₀ hX₁ hX₂ N₀ N N hN₀ hN₁ hN₂ hOut hCorr hAug hBase
  let conn t := finiteVolumeConnectedInteraction ((grassmannScalarPart m (Y₁ t))⁻¹ • Y₁ t)
  have hAnalytic : AnalyticAt ℂ conn 0 := hJet.1
  let L := (ExteriorAlgebra.map pr).toLinearMap.toContinuousLinearMap
  let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
  let F₁ := vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id LinearMap.id
  have hY₁ : AnalyticAt ℂ Y₁ 0 :=
    (F₁.analyticAt _).comp (((F₀.analyticAt _).comp
      ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₀ 0)).comp hX₀)).mul analyticAt_const)
  have hBaseN : ∀ᶠ t in nhds (0 : Fin (q+1) → ℂ), grassmannScalarPart m (Y₁ t) ≠ 0 :=
    ((grassmannScalarPart m).continuous_of_finiteDimensional.continuousAt.comp
      hY₁.continuousAt).eventually_ne hBase
  have hRead : read =ᶠ[nhds (0 : Fin (q+1) → ℂ)] L ∘ conn := by
    filter_upwards [hBaseN] with t ht
    let U := (grassmannScalarPart m (Y₁ t))⁻¹ • Y₁ t
    have hEven : GrassmannEven (Y₁ t) :=
      shellMoment_even C₀ LinearMap.id LinearMap.id
        ((shellMoment_even fast LinearMap.id lift
          (allWordPlanarWindowPolynomial_even D β ξ K.weights marks W loc t)).mul
          (by
            rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
              grassmannEven_iff_parityMap,
              IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero J₀⟩,
              (grassmannEven_iff_parityMap _).mp (bilinearForm_even J₀)]))
    have hu : grassmannScalarPart m U = 1 := by
      dsimp only [U]
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht]
    obtain ⟨hn, he⟩ := finiteVolume_exp_connectedInteraction U (hEven.smul _) hu
    change finiteVolumeConnectedInteraction
      ((grassmannScalarPart Ggrid.modes (ExteriorAlgebra.map pr (Y₁ t)))⁻¹ •
        ExteriorAlgebra.map pr (Y₁ t)) =
      ExteriorAlgebra.map pr (finiteVolumeConnectedInteraction U)
    rw [grassmannScalarPart_exteriorMap, ← map_smul]
    change finiteVolumeConnectedInteraction (ExteriorAlgebra.map pr U) = _
    conv_lhs => rw [← he, IsNilpotent.map_exp hn (ExteriorAlgebra.map pr)]
    exact finiteVolumeConnectedInteraction_nilpotentExp _ (hn.map (ExteriorAlgebra.map pr))
  have hTop := congrArg (AllWordLabelledJet.coeff (q+1) (fun _ => true)) hJet.2
  change AllWordLabelledJet.coeff (q+1) (fun _ => true) (allWordLabelledJet 0 (q+1) v conn) =
    AllWordLabelledJet.coeff (q+1) (fun _ => true) (allWordLabelledJet 0 (q+1) v X₂) at hTop
  rw [allWordLabelledJet_top_eq_iteratedFDeriv _ _ _ _ hAnalytic,
    allWordLabelledJet_top_eq_iteratedFDeriv _ _ _ _ hX₂] at hTop
  let d := allWordRawGermDirection labels
  have hd : d ∘ labels = v := funext (allWordRawGermDirection_apply_label labels hLabels)
  have hInput := allWordRawGerm_taylor_subword U' marks labels hLabels (fun _ => true)
  simp only [allWordSubword_all] at hInput
  have hTaylor := vacuumPlanarSpatial_rawPolynomial_taylor V (2*cut) ix
    f₂ 0 (allWordRawGerm_analyticAt U' marks 0) d (List.ofFn labels)
  rw [hInput] at hTaylor
  have hScaled := (allWord_iteratedTaylor_of_listOfFn X₂ 0 d labels).symm.trans hTaylor
  rw [hd] at hScaled
  refine ⟨((L.analyticAt _).comp hAnalytic).congr hRead.symm, ?_⟩
  rw [(hRead.iteratedFDeriv ℂ (q+1)).eq_of_nhds]
  have hMap := DFunLike.congr_fun (L.iteratedFDeriv_comp_left (i := q+1) (n := ⊤)
    hAnalytic.contDiffAt le_top) v
  change ((q+1).factorial : ℂ)⁻¹ • iteratedFDeriv ℂ (q+1) (L ∘ conn) 0 v = _
  let c := ((q+1).factorial : ℂ)⁻¹
  calc
    _ = c • L (iteratedFDeriv ℂ (q+1) conn 0 v) :=
      congrArg (c • ·) hMap
    _ = L (c • iteratedFDeriv ℂ (q+1) X₂ 0 v) := by
      rw [hTop, map_smul]
    _ = _ := congrArg L hScaled

end TiltedIsing.Impl.RG.Packet3

