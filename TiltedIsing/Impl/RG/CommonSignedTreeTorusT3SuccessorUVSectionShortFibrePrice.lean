-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortCarrier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixReceiver
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalReceiverGauge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowPinned
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortMarks
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionPlaneWhite
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionKernelResolvent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVChartMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalDiameter
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTorusChartAbsorb
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReceivingProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalWindow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionForestTaylor
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarFamily
import Mathlib.Tactic

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer
open scoped ENNReal Topology Matrix

namespace TiltedIsing.Impl.RG.Packet3

open PhysicalT3Successor

attribute [local instance] Classical.propDecidable

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

variable {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
  {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
  {P : VacuumPacketOneMember W support s b} {β : ℝ}

/-- The actual short-row covariance converges to the gauged plane entry at the
two root-centred owners, with the same section inverse used by the row. -/
theorem uvSectionS8PrincipalMatrix_covariance_tendsto
    (d : UVSectionS8PhysicalDatum F P β) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (a b : Fin (Fintype.card X[d.T])) :
    let owner := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
    Tendsto (fun t : Window => (uvSectionS8PrincipalMatrixData d t).1 a b) 𝓕
      (𝓝 (torusFirstTreesWhiteSiteGauge d.G.twist (owner a) *
        physicalVacuumNativeLatticeRow (P.fast d.i) d.y (P.O d.i d.y) 0
          (torusFirstStepModeCoordinates (owner a) - torusFirstStepModeCoordinates (owner b)) *
        torusFirstTreesBlackSiteGauge d.G.twist (owner b))) := by
  classical
  intro owner
  let x := torusFirstStepModeCoordinates ∘ owner
  let ix := fun V : Finset Pt => (Fintype.equivFin (JetLeg × V)).symm
  have hFamily : (P.fast d.i).source.chart = kasteleynFamilyChart (P.K d.i).weights := by
    rw [P.weight_eq d.i]; rfl
  have hScale : firstStepFamilyMovingSupportConstant (P.fast d.i).source * (P.fast d.i).s₀.val ≤
      P.C.scale := by
    have hSupport : firstStepFamilyMovingSupportConstant (P.fast d.i).source = support :=
      P.support_eq d.i
    rw [hSupport, P.scale_eq, P.d_eq]
    exact le_rfl
  have hBoundary : 2 * P.C.scale < firstIntegrationBoundaryScale (P.K d.i).weights := by
    rw [P.scale_eq, P.weight_eq d.i]; exact P.small d.i
  have hSep : 6 * P.C.scale < ‖liquidRootPlus (P.K d.i).weights - liquidRootMinus (P.K d.i).weights‖ := by
    rw [P.scale_eq, P.weight_eq d.i]; exact P.sep d.i
  have hProfile q : (P.K d.i).externalMultiplier d.y q =
      firstStepFamilyPeriodicExternal (P.K d.i).weights firstParametersProfile.toFun (2 * P.C.scale) q := by
    rw [P.weight_eq d.i]; exact P.external_eq d.i d.y q
  have hSite := (vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves (P.fast d.i) d.y
    (P.O d.i d.y) (P.chart d.i d.y) (P.K d.i) hFamily hScale hBoundary hSep hProfile
    (P.covariance_eq d.i d.y) M hM₀ hM x _ ix).2 0 a b
  have hSection : Tendsto (fun t : Window => uvFieldPlanarSectionSites d.sites t.1) 𝓕 atTop :=
    tendsto_atTop.2 (uvFieldPlanarSectionSites_eventually_contains d.sites)
  have hWhite : Tendsto (fun _ : Window => torusFirstTreesWhiteSiteGauge d.G.twist (owner a)) 𝓕
      (𝓝 (torusFirstTreesWhiteSiteGauge d.G.twist (owner a))) := tendsto_const_nhds
  have hBlack : Tendsto (fun _ : Window => torusFirstTreesBlackSiteGauge d.G.twist (owner b)) 𝓕
      (𝓝 (torusFirstTreesBlackSiteGauge d.G.twist (owner b))) := tendsto_const_nhds
  have hGauged := (hWhite.mul (hSite.comp hSection)).mul hBlack
  refine hGauged.congr' ?_
  filter_upwards [uvSectionS8PhysicalWindow_eventually_ownerPositions d.T d.sites] with t ht
  let V := uvFieldPlanarSectionSites d.sites t.1
  let L := uvSectionS8WindowLayoutOfPatch d.sites t
  let u := L.loc (whiteVertex (owner a))
  let v := L.loc (blackVertex (owner b))
  have hu : L.x u = x a := ht (rgBerezinCoordinateIndex d.T a) _
  have hv : L.x v = x b := ht (rgBerezinCoordinateIndex d.T b) _
  let O := P.O d.i d.y
  let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
  let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V (ix V)
  let K := C * (1 + J.transpose * C)⁻¹
  let B (p : Pt) := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
    (fun (_ : Fin 1) z => (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (p - z.val)) 0
  let W₀ (p : Pt) := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
    (fun (_ : Fin 1) z => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (z.val - p)) 0
  change torusFirstTreesWhiteSiteGauge d.G.twist (owner a) *
      ((P.K d.i).covariance.kernel d.y (x a - x b) +
        ∑ j, ∑ l, B (x a) j * K j l * W₀ (x b) l) *
      torusFirstTreesBlackSiteGauge d.G.twist (owner b) =
    torusFirstTreesWhiteSiteGauge d.G.twist (owner a) *
      ((P.K d.i).covariance.kernel d.y (L.x u - L.x v) +
        ∑ j, ∑ l, B (L.x u) j * K j l * W₀ (L.x v) l) *
      torusFirstTreesBlackSiteGauge d.G.twist (owner b)
  rw [hu, hv]

/-- On a short owner pair, the actual finite-section covariance difference spends
the quotient-fibre image price and an arbitrarily small section error. -/
theorem uvSectionS8ShortCovarianceDifference_eventually_le
    (d : UVSectionS8PhysicalDatum F P β) {M a ε : ℝ} (hM₀ : 0 ≤ M)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (ha : 0 ≤ a) (hε : 0 < ε)
    (hf : Summable (fun x : HexCoord => firstIntegrationSpatialWeight a x *
      ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member (P.O d.i d.y) 0 x‖))
    (j k : Fin (Fintype.card X[d.T])) :
    let owner := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
    let x := torusFirstStepModeCoordinates (owner j) - torusFirstStepModeCoordinates (owner k)
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
      d.receivingRadius d.G.sites 0 j k
    momentumNorm (rgIntegerDisplacement x) ≤ vacuumTreeSystole d.T / 4 →
    HasSum (physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 (owner j) (owner k)) C →
    ∀ᶠ t in 𝓕,
      ‖C - (uvSectionS8PrincipalMatrixData d t).1 j k‖ ≤
        Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole d.T / 4)) *
          vacuumShortLineMajorant Γ[d.T] (fun z => firstIntegrationSpatialWeight a z *
            ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member (P.O d.i d.y) 0 z‖) x + ε := by
  intro owner x C hShort hSum
  have eqRow (z : Pt) :
      physicalVacuumNativeLatticeRow d.frame.family d.frame.member (P.O d.i d.y) 0 z =
        physicalVacuumNativeLatticeRow (P.fast d.i) d.y (P.O d.i d.y) 0 z := by
    have hTransport (A B : DressedDispersionSourceFastFamily) (h : A = B)
        (u : DressedSourceParameter A.s₀.val A.bStar) (v : DressedSourceParameter B.s₀.val B.bStar)
        (hv : Eq.mp (congrArg (fun f : DressedDispersionSourceFastFamily =>
          DressedSourceParameter f.s₀.val f.bStar) h) u = v) :
        physicalVacuumNativeLatticeRow A u (P.O d.i d.y) 0 z =
          physicalVacuumNativeLatticeRow B v (P.O d.i d.y) 0 z := by
      subst B
      subst v
      rfl
    exact hTransport d.frame.family (P.fast d.i) d.hFrameFamily d.frame.member d.y d.hFrameMember
  let I := physicalVacuumNativeSiteImage d.frame (P.O d.i d.y) 0 (owner j) (owner k)
  have hZero : I 0 = torusFirstTreesWhiteSiteGauge d.G.twist (owner j) *
      physicalVacuumNativeLatticeRow (P.fast d.i) d.y (P.O d.i d.y) 0 x *
      torusFirstTreesBlackSiteGauge d.G.twist (owner k) := by
    simp only [I, physicalVacuumNativeSiteImage, AddSubgroup.coe_zero, AddChar.map_zero_eq_one,
      add_zero, one_mul, eqRow, x]
    ring
  have hLim := uvSectionS8PrincipalMatrix_covariance_tendsto d hM₀ hM j k
  change Tendsto (fun t : Window => (uvSectionS8PrincipalMatrixData d t).1 j k) 𝓕
    (𝓝 (torusFirstTreesWhiteSiteGauge d.G.twist (owner j) *
      physicalVacuumNativeLatticeRow (P.fast d.i) d.y (P.O d.i d.y) 0 x *
      torusFirstTreesBlackSiteGauge d.G.twist (owner k))) at hLim
  rw [← hZero] at hLim
  have hBound := (physicalVacuumNativeSite_shortLine_le_of_fibreMass d.frame (P.O d.i d.y)
    0 (owner j) (owner k) C ha hShort hf hSum).2.2
  filter_upwards [Metric.tendsto_nhds.mp hLim ε hε] with t ht
  rw [dist_eq_norm] at ht
  calc
    ‖C - (uvSectionS8PrincipalMatrixData d t).1 j k‖ ≤
        ‖C - I 0‖ + ‖(uvSectionS8PrincipalMatrixData d t).1 j k - I 0‖ := by
      rw [← norm_neg ((uvSectionS8PrincipalMatrixData d t).1 j k - I 0), neg_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hBound ht.le

/-- The actual finite-section receiver with the pinned root and the phased
period translates on the nonroot slots. -/
@[expose] noncomputable def uvSectionS8ShortImageReceiver
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (j : FiniteVolumeJetIndex Γ[d.T]) :
    (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ :=
  let V := uvFieldPlanarSectionSites d.sites t.1
  let shellChart := physicalNativeShellChart (movingNativeChart (P.O d.i d.y))
  uvFieldSectionImageReceiving d.G shellChart V (by simp [V, uvFieldPlanarSectionSites])
    j.2.1 j.2.2 (uvSectionS8PrincipalMatrixData d t).2

/-- On eventual patches the actual principal receiver is the exterior lift at
the chosen owner followed by the original finite inverse for its colour. -/
theorem uvSectionS8PrincipalReceiver_eventually_eq_colourConvolution
    (d : UVSectionS8PhysicalDatum F P β) (p : Fin (Fintype.card X[d.T]) × Fin 2) :
    ∀ᶠ t : Window in 𝓕,
      let V := uvFieldPlanarSectionSites d.sites t.1
      let ix := (Fintype.equivFin (JetLeg × V)).symm
      let O := P.O d.i d.y
      let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
      let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
      let owner := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1)
      let x := torusFirstStepModeCoordinates owner
      let B : Matrix (Fin 1) (Fin (Fintype.card (JetLeg × V))) ℂ :=
        vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun (_ : Fin 1) z => (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (x - z.val))
      let W₀ : Matrix (Fin 1) (Fin (Fintype.card (JetLeg × V))) ℂ :=
        vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun (_ : Fin 1) z => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (z.val - x))
      ∀ u : JetLeg × V, (uvSectionS8PrincipalMatrixData d t).2 p u =
        if (p.2 = 0 ↔ u.1.1.val % 2 ≠ 0) then
          if p.2 = 0 then
            torusFirstTreesBlackSiteGauge d.G.twist owner *
              (W₀ * ((1 + J.transpose * C).transpose)⁻¹) 0 (ix.symm u)
          else
            torusFirstTreesWhiteSiteGauge d.G.twist owner *
              (B * (1 + C * J.transpose)⁻¹) 0 (ix.symm u)
        else 0 := by
  classical
  filter_upwards [uvSectionS8PhysicalWindow_eventually_ownerPositions d.T d.sites] with t ht
  intro V ix O J C owner x B W₀ u
  let layout := uvSectionS8WindowLayoutOfPatch d.sites t
  let lift := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
  let jB := layout.loc (whiteVertex owner)
  let jW := layout.loc (blackVertex owner)
  let B₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin layout.n) ℂ := fun i l =>
    if l = layout.loc (whiteVertex (lift i)) then torusFirstTreesWhiteSiteGauge d.G.twist (lift i) else 0
  let W₁ : Matrix (Fin (Fintype.card X[d.T])) (Fin layout.n) ℂ := fun i l =>
    if l = layout.loc (blackVertex (lift i)) then torusFirstTreesBlackSiteGauge d.G.twist (lift i) else 0
  let B₁ : Matrix (Fin layout.n) (Fin (Fintype.card (JetLeg × V))) ℂ :=
    vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
    (fun (i : Fin layout.n) z =>
      (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (layout.x i - z.val))
  let W₂ : Matrix (Fin layout.n) (Fin (Fintype.card (JetLeg × V))) ℂ :=
    vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
    (fun (i : Fin layout.n) z =>
      (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (z.val - layout.x i))
  let RB := (1 + C * J.transpose)⁻¹
  let RW := ((1 + J.transpose * C).transpose)⁻¹
  have hb : layout.x jB = x := ht (rgBerezinCoordinateIndex d.T p.1) _
  have hw : layout.x jW = x := ht (rgBerezinCoordinateIndex d.T p.1) _
  have hRead := uvFieldSection_slottedReceiver_eq_colourProducts ix B₀ W₁ B₁ W₂ RB RW p u
  change (uvSectionS8PrincipalMatrixData d t).2 p u = _ at hRead
  rw [hRead, Matrix.mul_assoc W₁ W₂ RW, Matrix.mul_assoc B₀ B₁ RB,
    Matrix.mul_apply (M := W₁), Matrix.mul_apply (M := B₀)]
  simp only [B₀, W₁, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (if (p.2 = 0 ↔ u.1.1.val % 2 ≠ 0) then
    if p.2 = 0 then torusFirstTreesBlackSiteGauge d.G.twist owner * (W₂ * RW) jW (ix.symm u)
    else torusFirstTreesWhiteSiteGauge d.G.twist owner * (B₁ * RB) jB (ix.symm u) else 0) = _
  have hB (i) : B₁ jB i = B 0 i := by
    simp only [B₁, B, vacuumPlanarSpatial_sectionLiftWeights, hb]
  have hW (i) : W₂ jW i = W₀ 0 i := by
    simp only [W₂, W₀, vacuumPlanarSpatial_sectionLiftWeights, hw]
  simp only [Matrix.mul_apply, hB, hW, RB, RW]

/-- A summable bound on the phased image entries transfers the pointwise
section limits to the actual short receiver. The root retains its single lift. -/
theorem uvSectionS8ShortImageReceiver_tendsto_of_pointwise
    (d : UVSectionS8PhysicalDatum F P β) (j : FiniteVolumeJetIndex Γ[d.T])
    (p : Fin (Fintype.card X[d.T]) × Fin 2) (R : JetLeg → Pt → ℂ)
    (bound : JetLeg → Pt → ℝ) :
    let V (t : Window) := uvFieldPlanarSectionSites d.sites t.1
    let entry (t : Window) (a : JetLeg) (x : Pt) :=
      if hx : x ∈ V t then (uvSectionS8PrincipalMatrixData d t).2 p (a, ⟨x, hx⟩) else 0
    let image (i : Fin (j.1 + 1)) (u : Γ[d.T]) :=
      infraredTorusImageEquiv Γ[d.T] (j.2.2 i, u)
    let phase (i : Fin (j.1 + 1)) (u : Γ[d.T]) :=
      finiteVolumeBBFGridRowPhase Γ[d.T]
        (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
        (j.2.1 i.succ).1 u
    (∀ a x, Tendsto (fun t => entry t a x) 𝓕 (𝓝 (R a x))) →
    (∀ a, Summable (bound a)) →
    (∀ a, ∀ᶠ t in 𝓕, ∀ x, ‖entry t a x‖ ≤ bound a x) →
    let limit : Fin (j.1 + 2) → ℂ := Fin.cons (R (j.2.1 0) 0)
      (fun i => ∑' u, phase i u * R (j.2.1 i.succ) (image i u))
    ∀ q, Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕 (𝓝 (limit q)) := by
  classical
  intro V entry image phase hPoint hSum hBound limit q
  refine Fin.cases ?_ (fun i => ?_) q
  · have hRoot (t : Window) : 0 ∈ V t := by simp [V, uvFieldPlanarSectionSites]
    simpa only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_zero,
      limit, entry, dite_eq_left (hRoot _)] using hPoint (j.2.1 0) 0
  · simp only [limit, Fin.cons_succ]
    let term (t : Window) (u : Γ[d.T]) := phase i u * entry t (j.2.1 i.succ) (image i u)
    have hInjective : Function.Injective (image i) := by
      intro u v huv
      exact congrArg Prod.snd ((infraredTorusImageEquiv Γ[d.T]).injective huv)
    have hPhase (u : Γ[d.T]) : ‖phase i u‖ = 1 :=
      finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ[d.T]
        (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))).shell.p
        (torusFirstStepOrientationCharacter d.G.twist)⁻¹
        (fun γ => by simp [torusFirstStepOrientationCharacter_norm]) (j.2.1 i.succ).1 u
    have hDom : ∀ᶠ t in 𝓕, ∀ u, ‖term t u‖ ≤ bound (j.2.1 i.succ) (image i u) := by
      filter_upwards [hBound (j.2.1 i.succ)] with t ht u
      simpa only [term, norm_mul, hPhase, one_mul] using ht (image i u)
    have hLim := tendsto_tsum_of_dominated_convergence ((hSum (j.2.1 i.succ)).comp_injective hInjective)
      (fun u => tendsto_const_nhds.mul (hPoint (j.2.1 i.succ) (image i u))) hDom
    refine hLim.congr' (Eventually.of_forall fun t => ?_)
    let U : Set Γ[d.T] := {u | image i u ∈ V t}
    have hSupport : Function.support (term t) ⊆ U := by
      intro u hu
      by_contra hout
      exact hu (by simp [term, entry, show image i u ∉ V t from hout])
    change ∑' u, term t u = _
    rw [← tsum_subtype_eq_of_support_subset hSupport]
    change (∑' u : UVFieldTailImage (V t) (j.2.2 i), term t u.val) = _
    rw [tsum_fintype]
    simp only [uvSectionS8ShortImageReceiver, uvFieldSectionImageReceiving, Fin.cons_succ]
    apply Finset.sum_congr rfl
    intro u _
    simp only [term, entry, dite_eq_left (show image i u.val ∈ V t from u.property), phase, image]

/-- The finite principal receiver has a summable pointwise majorant on the
growing section, with the constant colour normalization removed. -/
theorem uvSectionS8PrincipalReceiver_eventually_summable_majorant_of_rate
    (d : UVSectionS8PhysicalDatum F P β) {a b' κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 < a) (hb : 0 ≤ b') (hExt : b' ≤ P.C.externalExponent)
    (hrate : 2 * b' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < b')
    (p : Fin (Fintype.card X[d.T]) × Fin 2) (j : JetLeg) :
    ∃ major : Pt → ℝ, (∀ x, 0 ≤ major x) ∧ Summable major ∧ ∀ᶠ t in 𝓕, ∀ x,
      ‖if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 p (j, ⟨x, hx⟩) else 0‖ ≤ major x := by
  classical
  let sc := s.val / 2
  have hsc : 0 < sc := half_pos s.property
  let u : ℂ := Real.sqrt P.C.scale
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 P.C.scale_pos).ne'
  let g := if p.2 = 0 then u else u⁻¹
  have hg : g ≠ 0 := by
    unfold g
    split
    · exact hu
    · exact inv_ne_zero hu
  let c := ‖g‖ * sc ^ j.2.order
  have hc : 0 < c := mul_pos (norm_pos_iff.2 hg) (pow_pos hsc _)
  let M : ℝ := 2 * Fintype.card JetLeg * P.C.externalMass
  have hM : 0 ≤ M := by unfold M; positivity [P.C.externalMass_pos]
  let owner := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1)
  let site := torusFirstStepModeCoordinates owner
  let shift (x : Pt) := if p.2 = 0 then x - site else site - x
  have hShift : Function.Injective shift := by
    intro x y h
    by_cases hp : p.2 = 0 <;> simpa [shift, hp] using h
  let major (x : Pt) := (M / c) * Real.exp (-(a * Real.sqrt sc) *
    Real.sqrt (firstIntegrationLatticeLength (shift x)))
  refine ⟨major, fun x => mul_nonneg (div_nonneg hM hc.le) (Real.exp_nonneg _), ?_, ?_⟩
  · have hsum := summable_exp_neg_mul_sqrt_latticeLength (mul_pos ha (Real.sqrt_pos.2 hsc))
    exact (hsum.comp_injective hShift).mul_left _
  · let emitter := (if p.2 = 0 then blackVertex else whiteVertex) owner
    have hPatch : ∀ᶠ t : Window in 𝓕, emitter ∈ uvSectionS8WindowPatch t := by
      apply (Filter.tendsto_snd.eventually (Filter.eventually_ge_atTop
        ({firstTreePatchVertexEquiv emitter} : Finset HexVertex))).mono
      intro t ht
      exact Finset.mem_image.mpr ⟨_, ht (by simp), Equiv.symm_apply_apply _ _⟩
    filter_upwards [hPatch] with t ht x
    dsimp only [emitter, owner] at ht
    by_cases hx : x ∈ uvFieldPlanarSectionSites d.sites t.1
    · rw [dite_eq_left hx]
      let z := (j, (⟨x, hx⟩ : uvFieldPlanarSectionSites d.sites t.1))
      let row (v : JetLeg × uvFieldPlanarSectionSites d.sites t.1) :=
        ‖uvSectionS8PrincipalGaugedMatrixReceiver d t p v‖ * sc ^ v.1.2.order *
          Real.exp (a * Real.sqrt (sc * uvFieldPrincipalOutgoingLength
            (uvSectionOwners d.T 0) p v.2.val))
      have hRows : ∑ v, row v ≤ M :=
        (uvSectionS8PrincipalGaugedMatrixReceiver_mass_of_rate d t H ha.le hb hExt hrate
          hsmall hscale hgap).1 p
      have hz := (Finset.single_le_sum
        (f := row) (fun v _ => by dsimp [row]; positivity) (Finset.mem_univ z)).trans hRows
      have hEntry : row z =
          ‖(uvSectionS8PrincipalMatrixData d t).2 p z‖ * c *
            Real.exp (a * Real.sqrt sc * Real.sqrt (firstIntegrationLatticeLength (shift x))) := by
        simp only [row, uvSectionS8PrincipalGaugedMatrixReceiver, ite_eq_left ht, norm_mul,
          c, g, u, z, uvFieldPrincipalOutgoingLength, owner, site, shift, Real.sqrt_mul hsc.le]
        ring
      rw [hEntry] at hz
      change ‖(uvSectionS8PrincipalMatrixData d t).2 p z‖ ≤ major x
      dsimp only [major]
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      apply (le_div_iff₀ hc).2
      rw [mul_right_comm]
      exact hz
    · rw [dite_eq_right hx, norm_zero]
      exact mul_nonneg (div_nonneg hM hc.le) (Real.exp_nonneg _)

/-- The short first changes with a specified principal covariance and receiver.
The native covariance and gauged receiver are those of the physical datum. -/
@[expose] noncomputable def uvSectionS8ShortHistoryChangesAt
    (d : UVSectionS8PhysicalDatum F P β) (j : FiniteVolumeJetIndex Γ[d.T])
    {k : ℕ} (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (C : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (receive : (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ) : ℂ :=
  let O := P.O d.i d.y
  let shellChart := physicalNativeShellChart (movingNativeChart O)
  let nativeCov := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
    d.receivingRadius d.G.sites 0
  let xNative : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
  let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
    finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist shellChart)
      (j.2.1 i.succ).1 (j.2.2 i))
  let receiveNative (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
    uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
      (j.2.1 i, xNative i) / gauge i
  uvFieldPrincipalHistoryFirstChanges F β d.ξ d.hT (P.cut d.i) d.G.twist
    nativeCov C receiveNative receive h σ

/-- The first changes inside component zero of the joint-member row, before applying the
endpoint and short-length masks. The permutation sends an emitting slot to its receiving
slot, so its inverse sends receiving slot zero to the pinned emitter. -/
@[expose] noncomputable def uvSectionS8ShortHistoryChanges
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (j : FiniteVolumeJetIndex Γ[d.T])
    {k : ℕ} (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (j.1 + 2))) : ℂ :=
  uvSectionS8ShortHistoryChangesAt d j h σ (uvSectionS8PrincipalMatrixData d t).1
    (uvSectionS8ShortImageReceiver d t j)

/-- On a receiving coordinate of the wrong degree the physical first changes vanish. -/
theorem uvSectionS8ShortHistoryChanges_eq_zero_of_degree_ne
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (j : FiniteVolumeJetIndex Γ[d.T])
    {k : ℕ} (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (hne : j.1 + 2 ≠ physicalT3OuterEmittedDegree h.val) :
    uvSectionS8ShortHistoryChanges d t j h σ = 0 := by
  simp only [uvSectionS8ShortHistoryChanges, uvSectionS8ShortHistoryChangesAt,
    uvFieldPrincipalHistoryFirstChanges, dite_eq_right hne]

/-- Reciprocal colour normalizations can be moved independently off the native and principal
receivers before applying the short-history telescope. -/
theorem uvFieldPrincipalHistoryFirstChanges_eq_of_receiverGauges
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C Cₚ : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {A : Type*} (receive receiveₚ : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    {k d : ℕ} (h : UVNativeFieldHistory T k) (word : Fin d → A) :
    uvFieldPrincipalHistoryFirstChanges D β ξ hT cut y C Cₚ
      (fun p z => (if p.2 = 0 then u else u⁻¹) * receive p z)
      (fun p z => (if p.2 = 0 then v else v⁻¹) * receiveₚ p z) h word =
    uvFieldPrincipalHistoryFirstChanges D β ξ hT cut y C Cₚ receive receiveₚ h word := by
  rw [← uvFieldPrincipalHistoryRows_sub_eq_firstChanges,
    uvFieldPrincipalHistoryRow_eq_of_receiverGauge D β ξ hT cut y C receive u hu,
    uvFieldPrincipalHistoryRow_eq_of_receiverGauge D β ξ hT cut y Cₚ receiveₚ v hv,
    uvFieldPrincipalHistoryRows_sub_eq_firstChanges]

/-- The actual short history changes have exactly the three groups of marks, with the
native chart gauge and the finite-section image receiver evaluated at the same coordinate. -/
theorem uvSectionS8ShortHistoryChanges_eq_marks
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (j : FiniteVolumeJetIndex Γ[d.T])
    {k : ℕ} (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (j.1 + 2)))
    (e : j.1 + 2 = physicalT3OuterEmittedDegree h.val) :
    let V := uvFieldPlanarSectionSites d.sites t.1
    let O := P.O d.i d.y
    let shellChart := physicalNativeShellChart (movingNativeChart O)
    let nativeCov := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
      d.receivingRadius d.G.sites 0
    let principal := uvSectionS8PrincipalMatrixData d t
    let receiveSection := uvFieldSectionImageReceiving d.G shellChart V
      (by simp [V, uvFieldPlanarSectionSites]) j.2.1 j.2.2 principal.2
    let xNative : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
    let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist shellChart)
        (j.2.1 i.succ).1 (j.2.2 i))
    let receiveNative (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
        (j.2.1 i, xNative i) / gauge i
    let words := physicalTorusOuterWords h.val.1
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let bs := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let ws := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let endpoint (i : Fin (k+1)) :=
      physicalTorusOuterAmplitude F β d.ξ d.hT (P.cut d.i) d.G.twist
        (torusFirstStepProjectSources d.T (∅ : Finset CoefficientRgEdge) 0) (h.val.1 i)
    let hist := h.val.2.2.2.1.val
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let outgoing (R : (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
        (l : Fin (physicalT3OuterEmittedDegree h.val)) :=
      R (physicalT3OuterEmittingLabel h.val l) (σ (Fin.cast e.symm l))
    uvSectionS8ShortHistoryChanges d t j h σ =
      (∑ s : Fin (physicalT3OuterEmittedDegree h.val),
        outerBBFFirstChange h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
          (Fin.append endpoint (outgoing receiveNative)) (Fin.append endpoint (outgoing receiveSection))
          (nativeCov.submatrix bs ws) (principal.1.submatrix bs ws)
          (.inl (Fin.natAdd (k+1) s))) +
      (∑ l, outerBBFFirstChange h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
          (Fin.append endpoint (outgoing receiveNative)) (Fin.append endpoint (outgoing receiveSection))
          (nativeCov.submatrix bs ws) (principal.1.submatrix bs ws) (.inr (.inl l))) +
      ∑ c, outerBBFFirstChange h.val.2.2.1.val f.blackVertex f.whiteVertex hist sign
          (Fin.append endpoint (outgoing receiveNative)) (Fin.append endpoint (outgoing receiveSection))
          (nativeCov.submatrix bs ws) (principal.1.submatrix bs ws) (.inr (.inr c)) := by
  intro V O shellChart nativeCov principal receiveSection xNative gauge receiveNative
  change uvFieldPrincipalHistoryFirstChanges F β d.ξ d.hT (P.cut d.i) d.G.twist
    nativeCov principal.1 receiveNative receiveSection h (⇑σ) = _
  exact uvFieldPrincipalHistoryFirstChanges_eq_marks F β d.ξ d.hT (P.cut d.i) d.G.twist
    nativeCov principal.1 receiveNative receiveSection h (⇑σ) e

/-- Read back component zero with both of its masks on the physical first changes. -/
theorem uvSectionS8JointMemberRowsAt_short_eq_historySum
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (j : FiniteVolumeJetIndex Γ[d.T])
    (k : ℕ) :
    uvSectionS8JointMemberRowsAt d t (k + 1) j 0 =
      ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
        ∑ h : UVNativeFieldHistory d.T k,
          if ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t) then
            if (uvSectionFieldLength F d.hT 0 σ h).any
              (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
              uvSectionS8ShortHistoryChanges d t j h σ
            else 0
          else 0 := by
  classical
  unfold uvSectionS8JointMemberRowsAt
  simp only [Fin.cases_zero, Finset.sum_filter, uvSectionS8ShortHistoryChanges]
  rfl

/-- The short cut on a degree-matched history uses the emitter of receiver zero.
The length includes the source margin from the literal section length. -/
theorem uvSectionS8ShortLength_iff_at_inversePin
    (d : UVSectionS8PhysicalDatum F P β) {k n : ℕ}
    (z : UVSmallTupleCarrier F d.T k) (σ : Equiv.Perm (Fin (n + 2)))
    (hdegree : z.2.val.degree = n + 2) :
    (uvSectionFieldLength F d.hT 0 σ (uvSmallTupleToField z)).any
        (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true ↔
      z.2.val.regularLength F d.hT z.1 +
        uvSectionEmitterDistance d.T 0 (z.2.val.emitter (uvSlotOfDegree n (σ.symm 0) z)).2 + 1 <
        vacuumTreeSystole d.T / 4 := by
  rw [uvSectionFieldLength_eq_consumerCarrierLength_of_pin d.hT 0 (σ.symm 0) σ z
    hdegree (by simp), uvSectionConsumerCarrierLength_toField]
  simp only [Option.any_some, decide_eq_true_eq]

private theorem uvFieldPrincipalHistoryRow_tendsto
    {α : Type*} {l : Filter α}
    (d : UVSectionS8PhysicalDatum F P β) {k n : ℕ} (h : UVNativeFieldHistory d.T k)
    (σ : Equiv.Perm (Fin n))
    {C : α → Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ}
    {C₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ}
    {R : α → (Fin (Fintype.card X[d.T]) × Fin 2) → Fin n → ℂ}
    {R₀ : (Fin (Fintype.card X[d.T]) × Fin 2) → Fin n → ℂ}
    (hC : ∀ p q, Tendsto (fun t => C t p q) l (𝓝 (C₀ p q)))
    (hR : ∀ p q, Tendsto (fun t => R t p q) l (𝓝 (R₀ p q))) :
    Tendsto (fun t => uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist
      (C t) (R t) h σ) l
      (𝓝 (uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist C₀ R₀ h σ)) := by
  classical
  by_cases e : n = physicalT3OuterEmittedDegree h.val
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_left e]
    refine Tendsto.mul ?_ (tendsto_finsetProd _ fun i _ => hR _ _)
    simp only [physicalT3OuterAllocatedBBFFactor, outerBBFProduct,
      torusFirstStep_contractionCovarianceProduct_eq_selectedLines,
      outerResidualIntegral_eq_sum_permutationIntegrals _ _ _ _ h.val.2.2.1.property,
      Matrix.submatrix_apply]
    exact (tendsto_const_nhds.mul (tendsto_finsetProd _ fun _ _ => hC _ _)).mul
      (tendsto_finsetSum _ fun _ _ =>
        tendsto_const_nhds.mul (tendsto_finsetProd _ fun _ _ => hC _ _))
  · simpa only [uvFieldPrincipalHistoryRow, dite_eq_right e] using
      (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℂ)) l (𝓝 0))

/-- The weighted mass of one permutation in a physical short fibre. The pinned emitter
for this mass is the slot sent to zero by the permutation. -/
@[expose] noncomputable def uvSectionS8ShortPermutationMass
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) : ℝ := by
  classical
  let h := uvSmallTupleToField z
  let n := z.2.val.degree - 2
  exact ∑ a : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[d.T]),
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) ⟨n, a⟩ *
      if (∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧
          (uvSectionFieldLength F d.hT 0 σ h).any
            (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
        ‖uvSectionS8ShortHistoryChanges d t ⟨n, a⟩ h σ‖
      else 0

/-- Absolute weighted mass in a single physical short fibre at connected order k + 1.
Only receiving coordinates at its emitted degree enter the sum. -/
@[expose] noncomputable def uvSectionS8ShortFibreMass
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) (t : Window)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k) : ℝ :=
  ∑ σ, uvSectionS8ShortPermutationMass d κ ρ t z σ

/-- The limiting short mass of one permutation uses the same chart labels,
pin and length test as the finite mass. The short endpoints are eventually
present in the physical patch. -/
@[expose] noncomputable def uvSectionS8ShortPermutationLimitMass
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ)
    (C : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) : ℝ :=
  let h := uvSmallTupleToField z
  let n := z.2.val.degree - 2
  ∑ a : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[d.T]),
    finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) ⟨n, a⟩ *
      if (uvSectionFieldLength F d.hT 0 σ h).any
          (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
        ‖uvSectionS8ShortHistoryChangesAt d ⟨n, a⟩ h σ C (R ⟨n, a⟩)‖
      else 0

/-- Convergence of the actual image receiver transfers the selected covariance
limit through the fixed short history and its finite chart sum. -/
theorem uvSectionS8ShortPermutationMass_tendsto_of_imageReceiver
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    (hR : ∀ j p q, Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕
      (𝓝 (R j p q)))
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) :
    let owner := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
    let C : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ := fun p q =>
      torusFirstTreesWhiteSiteGauge d.G.twist (owner p) *
        physicalVacuumNativeLatticeRow (P.fast d.i) d.y (P.O d.i d.y) 0
          (torusFirstStepModeCoordinates (owner p) - torusFirstStepModeCoordinates (owner q)) *
        torusFirstTreesBlackSiteGauge d.G.twist (owner q)
    Tendsto (fun t => uvSectionS8ShortPermutationMass d κ ρ t z σ) 𝓕
      (𝓝 (uvSectionS8ShortPermutationLimitMass d κ ρ C R z σ)) := by
  classical
  intro owner C
  unfold uvSectionS8ShortPermutationMass uvSectionS8ShortPermutationLimitMass
  apply tendsto_finsetSum
  intro a _
  refine tendsto_const_nhds.mul ?_
  let n := z.2.val.degree - 2
  let j : FiniteVolumeJetIndex Γ[d.T] := ⟨n, a⟩
  let h := uvSmallTupleToField z
  let short : Prop := (uvSectionFieldLength F d.hT 0 σ h).any
      (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true
  change Tendsto (fun t => if
      (∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) ∧ short then
      ‖uvSectionS8ShortHistoryChanges d t j h σ‖ else 0) 𝓕
    (𝓝 (if short then ‖uvSectionS8ShortHistoryChangesAt d j h σ C (R j)‖ else 0))
  by_cases hl : short
  · by_cases e : n + 2 = physicalT3OuterEmittedDegree h.val
    · simp only [hl, and_true, ite_true]
      have hChange : Tendsto (fun t => uvSectionS8ShortHistoryChanges d t j h σ) 𝓕
          (𝓝 (uvSectionS8ShortHistoryChangesAt d j h σ C (R j))) := by
        unfold uvSectionS8ShortHistoryChanges uvSectionS8ShortHistoryChangesAt
        simp only [← uvFieldPrincipalHistoryRows_sub_eq_firstChanges]
        exact tendsto_const_nhds.sub (uvFieldPrincipalHistoryRow_tendsto d h σ
          (uvSectionS8PrincipalMatrix_covariance_tendsto d hM₀ hM) (hR j))
      refine hChange.norm.congr' ?_
      filter_upwards [uvSectionS8_shortHistory_endpoints_eventually_projected
        d j σ k h e.symm hl] with t ht
      rw [ite_eq_left ht]
    · have hAt : uvSectionS8ShortHistoryChangesAt d j h σ C (R j) = 0 := by
        simp only [uvSectionS8ShortHistoryChangesAt, uvFieldPrincipalHistoryFirstChanges,
          dite_eq_right (show j.1 + 2 ≠ physicalT3OuterEmittedDegree h.val from e)]
      simp only [uvSectionS8ShortHistoryChanges_eq_zero_of_degree_ne d _ j h σ e,
        hAt, norm_zero, ite_self]
      exact tendsto_const_nhds
  · simp only [hl, and_false, ite_false]
    exact tendsto_const_nhds

/-- The rooted price on the quotient selected-line majorant, for the specified emitting slot. -/
@[expose] noncomputable def uvSectionS8ShortPinnedPrice
    {T : RGTorusShape} (mass : HexCoord → ℝ)
    (activity : TorusFirstTreesInput T
      (Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)) → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (θ K : ℝ) (B : ℝ≥0∞)
    {k : ℕ} (z : UVSmallTupleCarrier F T k) (pin : Fin z.2.val.degree) : ℝ≥0∞ :=
  let C (i l : Fin (Fintype.card X[T])) :=
    (vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i)
      (rgBerezinCoordinateIndex T l) : ℂ)
  ENNReal.ofReal (θ ^ z.2.val.degree) * B *
    (z.2.val.selectedMass 0 C *
      (ENNReal.ofReal (K ^ (k + z.2.val.degree / 2)) * ∏ i, activity (.inl (z.1 i).val)) /
      ((k + 1).factorial : ℝ≥0∞)) *
    leg (z.2.val.emitter pin).2

/-- The product-filter fibre estimate needed by the finite-test short mass argument. -/
@[expose] def UVSectionS8ShortFibrePrice
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ)
    (price : ∀ k, UVSmallTupleCarrier F d.T k → ℝ≥0∞) : Prop :=
  ∀ k z ε, 0 < ε → ∀ᶠ t in 𝓕,
    ENNReal.ofReal (uvSectionS8ShortFibreMass d κ ρ t z) ≤ price k z + ENNReal.ofReal ε

/-- Sum the permutation estimates with the ordered chart factorial. A common price for the
fibre can dominate the price at each actual pin σ⁻¹(0). -/
theorem uvSectionS8ShortFibrePrice_of_permutationPrices
    (d : UVSectionS8PhysicalDatum F P β) {κ ρ : ℝ} (hρ : 0 < ρ)
    (price : ∀ k, UVSmallTupleCarrier F d.T k → ℝ≥0∞)
    (hPerm : ∀ k (z : UVSmallTupleCarrier F d.T k) σ ε, 0 < ε →
      ∀ᶠ t in 𝓕, ENNReal.ofReal (uvSectionS8ShortPermutationMass d κ ρ t z σ) ≤
        (price k z + ENNReal.ofReal ε) / ((z.2.val.degree - 2 + 2).factorial : ℝ≥0∞)) :
    UVSectionS8ShortFibrePrice d κ ρ price := by
  classical
  intro k z ε hε
  let n := z.2.val.degree - 2 + 2
  let μ := price k z + ENNReal.ofReal ε
  have h := (Filter.eventually_all (ι := Equiv.Perm (Fin n))).2
    (fun σ => hPerm k z σ ε hε)
  filter_upwards [h] with t ht
  have hnonneg (σ : Equiv.Perm (Fin n)) :
      0 ≤ uvSectionS8ShortPermutationMass d κ ρ t z σ := by
    unfold uvSectionS8ShortPermutationMass
    exact Finset.sum_nonneg fun a _ => mul_nonneg
      (finiteVolumeJetChartWeight_pos _ _ _ _ hρ (half_pos s.property) _).le
      (ite_nonneg (norm_nonneg _) le_rfl)
  unfold uvSectionS8ShortFibreMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => hnonneg σ)]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), μ / (n.factorial : ℝ≥0∞) :=
      Finset.sum_le_sum fun σ _ => ht σ
    _ = μ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel, one_mul]
      · exact_mod_cast (Nat.factorial_ne_zero n)
      · exact ENNReal.natCast_ne_top _

/-- The per-permutation estimate with the permutation's actual pin yields one rooted price
per fibre. Maximizing over the finite emitting slots preserves the single-leg form needed
by the connected factorial summation. -/
theorem uvSectionS8ShortFibrePrice_of_pinnedPermutationPrices
    (d : UVSectionS8PhysicalDatum F P β) {κ ρ : ℝ} (hρ : 0 < ρ)
    (mass : HexCoord → ℝ)
    (activity : TorusFirstTreesInput d.T
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)) → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice d.T.basis) → ℝ≥0∞)
    (θ K : ℝ) (B : ℝ≥0∞)
    (hPerm : ∀ k (z : UVSmallTupleCarrier F d.T k) σ ε, 0 < ε →
      ∀ᶠ t in 𝓕,
        ENNReal.ofReal (uvSectionS8ShortPermutationMass d κ ρ t z σ) ≤
          (uvSectionS8ShortPinnedPrice mass activity leg θ K B z
            (uvSlotOfDegree (z.2.val.degree - 2) (σ.symm 0) z) + ENNReal.ofReal ε) /
          ((z.2.val.degree - 2 + 2).factorial : ℝ≥0∞)) :
    ∃ pin : ∀ k (z : UVSmallTupleCarrier F d.T k), Fin z.2.val.degree,
      UVSectionS8ShortFibrePrice d κ ρ
        (fun k z => uvSectionS8ShortPinnedPrice mass activity leg θ K B z (pin k z)) := by
  classical
  have hMax (k : ℕ) (z : UVSmallTupleCarrier F d.T k) :
      ∃ pin : Fin z.2.val.degree, ∀ slot,
        uvSectionS8ShortPinnedPrice mass activity leg θ K B z slot ≤
          uvSectionS8ShortPinnedPrice mass activity leg θ K B z pin := by
    obtain ⟨pin, _, hpin⟩ := Finset.exists_max_image Finset.univ
      (uvSectionS8ShortPinnedPrice mass activity leg θ K B z)
      ⟨⟨0, z.2.property⟩, Finset.mem_univ _⟩
    exact ⟨pin, fun slot => hpin slot (Finset.mem_univ _)⟩
  choose pin hpin using hMax
  refine ⟨pin, uvSectionS8ShortFibrePrice_of_permutationPrices d hρ _ ?_⟩
  intro k z σ ε hε
  filter_upwards [hPerm k z σ ε hε] with t ht
  exact ht.trans (ENNReal.div_le_div_right (add_le_add (hpin k z _) le_rfl) _)

/-- A bound on the limit of each physical permutation mass gives the
eventual fibre price at the actual inverse pin. -/
theorem uvSectionS8ShortFibrePrice_of_pinnedPermutationLimits
    (d : UVSectionS8PhysicalDatum F P β) {κ ρ : ℝ} (hρ : 0 < ρ)
    (mass : HexCoord → ℝ)
    (activity : TorusFirstTreesInput d.T
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)) → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice d.T.basis) → ℝ≥0∞)
    (θ K : ℝ) (B : ℝ≥0∞)
    (u : ∀ k (z : UVSmallTupleCarrier F d.T k),
      Equiv.Perm (Fin (z.2.val.degree - 2 + 2)) → ℝ)
    (hLim : ∀ k (z : UVSmallTupleCarrier F d.T k) σ,
      Tendsto (fun t => uvSectionS8ShortPermutationMass d κ ρ t z σ) 𝓕 (𝓝 (u k z σ)))
    (hPrice : ∀ k (z : UVSmallTupleCarrier F d.T k) σ,
      ENNReal.ofReal (u k z σ) ≤
        uvSectionS8ShortPinnedPrice mass activity leg θ K B z
          (uvSlotOfDegree (z.2.val.degree - 2) (σ.symm 0) z) /
        ((z.2.val.degree - 2 + 2).factorial : ℝ≥0∞)) :
    ∃ pin : ∀ k (z : UVSmallTupleCarrier F d.T k), Fin z.2.val.degree,
      UVSectionS8ShortFibrePrice d κ ρ
        (fun k z => uvSectionS8ShortPinnedPrice mass activity leg θ K B z (pin k z)) := by
  refine uvSectionS8ShortFibrePrice_of_pinnedPermutationPrices d hρ mass activity leg θ K B ?_
  intro k z σ ε hε
  let N := (z.2.val.degree - 2 + 2).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hεN := div_pos hε hNr
  filter_upwards [(hLim k z σ).eventually_lt_const (lt_add_of_pos_right _ hεN)] with t ht
  calc
    _ ≤ ENNReal.ofReal (u k z σ + ε / N) := ENNReal.ofReal_le_ofReal ht.le
    _ ≤ ENNReal.ofReal (u k z σ) + ENNReal.ofReal (ε / N) :=
      ENNReal.ofReal_add_le
    _ ≤ _ := by
      rw [ENNReal.ofReal_div_of_pos hNr, ENNReal.ofReal_natCast, ENNReal.add_div]
      exact add_le_add (hPrice k z σ) le_rfl

/-- One strict receiver scale reserve pays the degree-many receiver marks and
two additional groups of covariance marks uniformly over the emitted degree. -/
theorem uvSectionS8Short_degreeReserve {θ₀ θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ : θ₀ < θ) :
    ∃ A > (0 : ℝ), ∀ D : ℕ, ((D : ℝ) + 2) * θ₀ ^ D ≤ A * θ ^ D := by
  let q := θ₀ / θ
  have hθpos := hθ₀.trans_lt hθ
  have hq : 0 ≤ q := div_nonneg hθ₀ hθpos.le
  have hq1 : q < 1 := (div_lt_one hθpos).2 hθ
  have hqnorm : ‖q‖ < 1 := (Real.norm_of_nonneg hq).symm ▸ hq1
  have hSum : Summable (fun D : ℕ => ((D : ℝ) + 2) * q ^ D) := by
    have hLinear : Summable (fun D : ℕ => (D : ℝ) * q ^ D) := by
      simpa only [pow_one, Real.norm_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))] using
        summable_norm_pow_mul_geometric_of_norm_lt_one 1 hqnorm
    simpa only [add_mul] using hLinear.add ((summable_geometric_of_lt_one hq hq1).mul_left 2)
  have hnonneg (D : ℕ) : 0 ≤ ((D : ℝ) + 2) * q ^ D :=
    mul_nonneg (by positivity) (pow_nonneg hq _)
  refine ⟨∑' D : ℕ, ((D : ℝ) + 2) * q ^ D, ?_, fun D => ?_⟩
  · have hzero := hSum.le_tsum 0 (fun i _ => hnonneg i)
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at hzero
    linarith
  · have hbound := hSum.le_tsum D (fun i _ => hnonneg i)
    have hmul := mul_le_mul_of_nonneg_right hbound (pow_nonneg hθpos.le D)
    rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hθpos.ne'] at hmul
    exact hmul

/-- Removing the chart's ordered factorial and scale normalization exposes the
weighted all-degree sum of the same limiting short history. -/
theorem uvSectionS8ShortPermutationLimitMass_mul_factorial_scale_sq
    (d : UVSectionS8PhysicalDatum F P β) (κ ρ : ℝ)
    (C : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) :
    let n := z.2.val.degree - 2
    let sc := s.val / 2
    let h := uvSmallTupleToField z
    sc ^ 2 * ((n + 2).factorial : ℝ) *
        uvSectionS8ShortPermutationLimitMass d κ ρ C R z σ =
      (ρ * Real.sqrt sc) ^ (n + 2) *
        ∑ a : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[d.T]),
          (sc ^ jetWordOrder a.1 *
            Real.exp (κ * Real.sqrt (sc * finiteVolumeJetDiameter Γ[d.T] (Fin.cons 0 a.2)))) *
          if (uvSectionFieldLength F d.hT 0 σ h).any
              (fun L => decide (L < vacuumTreeSystole d.T / 4)) then
            ‖uvSectionS8ShortHistoryChangesAt d ⟨n, a⟩ h σ C (R ⟨n, a⟩)‖
          else 0 := by
  intro n sc h
  unfold uvSectionS8ShortPermutationLimitMass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hw := physicalT3_uvChartWeight_mul_factorial_scale_sq Γ[d.T] κ ρ
    (half_pos s.property) ⟨n, a⟩
  simpa only [mul_assoc] using congrArg (fun weight : ℝ => weight * (if
    (uvSectionFieldLength F d.hT 0 σ h).any (fun L => decide (L < vacuumTreeSystole d.T / 4))
    then ‖uvSectionS8ShortHistoryChangesAt d ⟨n, a⟩ h σ C (R ⟨n, a⟩)‖ else 0))
    hw

/-- The exterior lift of a white receiving column converges with its original
Fermi phase and differentiated output. -/
theorem uvSection_whiteReceiverLift_tendsto
    (S : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves S O M) {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ sc Ci Cg)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (A : Pt → ℂ) (hA : Summable (fun z => ‖A z‖))
    (f : Fin 2) (a : Option (Fin 2)) (x : Pt) :
    let line := uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero
    let column (z : Pt) (g : Fin 2) :=
      (if f = g ∧ a = none ∧ x = z then (1 : ℂ) else 0) -
        (if f = g then lastMode_compensatingJetCoefficient S f a *
          uvKernelConv (uvKernelRes (fun u => -uvSectionReducedKernel S O f u)) line (x - z)
          else 0)
    Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then
        ∑ g : Fin 2, ∑ z : V, (A z.val * vacuumPlanarSpatial_jetPhase O.shell.p (jetWhiteLabel g) z.val) *
          (1 + (vacuumPlanarSpatial_windowCompensator S V (ix V)).transpose *
            vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V))⁻¹
            ((ix V).symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x, hx⟩))
            ((ix V).symm ((jetWhiteLabel g, JetMultiIndex.zero), z))
      else 0) atTop
      (𝓝 (∑ g : Fin 2, ∑' z, (A z * vacuumPlanarSpatial_jetPhase O.shell.p (jetWhiteLabel g) z) *
        column z g)) := by
  classical
  intro line column
  let entry (V : Finset Pt) (g : Fin 2) (z : V) : ℂ :=
    if hx : x ∈ V then
      (1 + (vacuumPlanarSpatial_windowCompensator S V (ix V)).transpose *
        vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V))⁻¹
        ((ix V).symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x, hx⟩))
        ((ix V).symm ((jetWhiteLabel g, JetMultiIndex.zero), z))
    else 0
  let coef (g : Fin 2) (z : Pt) := A z * vacuumPlanarSpatial_jetPhase O.shell.p (jetWhiteLabel g) z
  have hcoef (g : Fin 2) : Summable fun z => ‖coef g z‖ := by
    simpa only [coef, norm_mul, show ∀ z, ‖vacuumPlanarSpatial_jetPhase O.shell.p
      (jetWhiteLabel g) z‖ = 1 from fun _ => Complex.norm_exp_I_mul_ofReal _, mul_one] using hA
  have hLine : Summable (fun z => ‖line z‖) :=
    (uvSectionPlaneLine_l1_le H f JetMultiIndex.zero JetMultiIndex.zero).1
  obtain ⟨_, _, hReduced, hReducedMass, -⟩ := hM 0 f
  let B := 1 + ‖lastMode_compensatingJetCoefficient S f a‖ * (2 * ∑' z, ‖line z‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound (V : Finset Pt) (z : V) (g : Fin 2) : ‖entry V g z‖ ≤ B := by
    unfold entry
    split_ifs with hx
    · rw [uvSection_whiteReceive_entry S O M hM V (ix V) z ⟨x, hx⟩ f g a]
      apply (norm_sub_le _ _).trans
      have hdelta : ‖(if (ix V).symm ((jetWhiteLabel f,
          a.elim JetMultiIndex.zero JetMultiIndex.unit), (⟨x, hx⟩ : V)) =
          (ix V).symm ((jetWhiteLabel g, JetMultiIndex.zero), z) then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      refine add_le_add hdelta ?_
      split_ifs with hfg
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        have hshift : Summable fun y : Pt => ‖line (y - z.val)‖ :=
          ((Equiv.subRight z.val).summable_iff (f := fun y => ‖line y‖)).mpr hLine
        calc
          _ ≤ ∑ y : V, 2 * ‖line (y.val - z.val)‖ := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (uvKernel_finiteInverse_entry_le hReduced hReducedMass V ⟨x, hx⟩ y) (norm_nonneg _)
          _ ≤ 2 * ∑' y : Pt, ‖line (y - z.val)‖ := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            simpa only [← Finset.sum_coe_sort V (fun y : Pt => ‖line (y - z.val)‖)] using
              hshift.sum_le_tsum V (fun _ _ => norm_nonneg _)
          _ = _ := congrArg (fun u : ℝ => 2 * u)
            ((Equiv.subRight z.val).tsum_eq (fun y : Pt => ‖line y‖))
      · simpa only [norm_zero] using (show 0 ≤ ‖lastMode_compensatingJetCoefficient S f a‖ *
          (2 * ∑' z, ‖line z‖) by positivity)
    · simpa only [norm_zero] using hB
  have hlim (g : Fin 2) (z : Pt) :
      Tendsto (fun V : Finset Pt => if hz : z ∈ V then entry V g ⟨z, hz⟩ else 0)
        atTop (𝓝 (column z g)) := by
    have h := uvSection_whiteReceive_tendsto S O M hM H m ix f g a z x
    dsimp only [column, line]
    refine h.congr fun V => ?_
    by_cases hz : z ∈ V <;> simp only [hz, entry, dite_true, dite_false]
  refine (tendsto_finsetSum _ fun g _ =>
    vacuumPlanarSpatial_outgoingLift_tendsto (coef g) (fun V => entry V g) (fun z => column z g)
      B hB (hcoef g) (fun V z => hbound V z g) (hlim g)).congr fun V => ?_
  by_cases hx : x ∈ V <;> simp [coef, entry, hx]

private theorem uvSection_exteriorLift_mul_apply
    (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (c : Fin 2) (A : Fin 1 → V → ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    let L : Matrix (Fin 1) (Fin m) ℂ := vacuumPlanarSpatial_sectionLiftWeights V ix p c A
    let M : Matrix (Fin 1) (Fin m) ℂ := L * R
    M 0 i = ∑ g : Fin 2, ∑ z : V,
      let l := vacuumPlanarSpatial_flavorColor (g, c)
      (A 0 z * vacuumPlanarSpatial_jetPhase p l z.val) *
        R (ix.symm ((l, JetMultiIndex.zero), z)) i := by
  classical
  intro L M
  change (∑ u, L 0 u * R u i) = _
  simp only [L, vacuumPlanarSpatial_sectionLiftWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [ite_mul]

/-- The actual principal receiver has the white convolution limit on the
product filter at every zero or first-order white jet. -/
theorem uvSectionS8PrincipalReceiver_white_tendsto
    (d : UVSectionS8PhysicalDatum F P β) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ sc Ci Cg)
    (p : Fin (Fintype.card X[d.T])) (f : Fin 2) (a : Option (Fin 2)) (x : Pt) :
    ∃ R : ℂ, Tendsto (fun t : Window =>
      if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 (p, 0)
          ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x, hx⟩)
      else 0) 𝓕 (𝓝 R) := by
  classical
  let O := P.O d.i d.y
  let owner := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p)
  let z₀ : Pt := torusFirstStepModeCoordinates owner
  let K : Pt → ℂ := (P.K d.i).externalKernel d.y
  let A (z : Pt) := (Real.sqrt P.C.scale : ℂ)⁻¹ * K (z - z₀)
  have hK : Summable (fun z => ‖K z‖) := by
    apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    apply le_mul_of_one_le_left (norm_nonneg _)
    unfold firstIntegrationSpatialWeight
    exact Real.one_le_exp (mul_nonneg P.C.externalExponent_pos.le (Real.sqrt_nonneg _))
  have hA : Summable (fun z => ‖A z‖) := by
    have hShift : Summable (fun z : Pt => ‖K (z - z₀)‖) :=
      ((Equiv.subRight z₀).summable_iff (f := fun z : Pt => ‖K z‖)).mpr hK
    simpa only [A, norm_mul] using hShift.mul_left ‖(Real.sqrt P.C.scale : ℂ)⁻¹‖
  have hV : Tendsto (fun t : Window => uvFieldPlanarSectionSites d.sites t.1) 𝓕 atTop :=
    tendsto_atTop.2 (uvFieldPlanarSectionSites_eventually_contains d.sites)
  have hlim := uvSection_whiteReceiverLift_tendsto (sourceFastSetup (P.fast d.i) d.y)
    O M hM H (fun V => Fintype.card (JetLeg × V)) (fun _ => (Fintype.equivFin _).symm)
    A hA f a x
  refine ⟨_, ((hlim.comp hV).const_mul (torusFirstTreesBlackSiteGauge d.G.twist owner)).congr' ?_⟩
  filter_upwards [uvSectionS8PrincipalReceiver_eventually_eq_colourConvolution d (p, 0)] with t ht
  by_cases hx : x ∈ uvFieldPlanarSectionSites d.sites t.1
  · simp only [Function.comp_apply, hx, dite_true]
    rw [ht]
    have hWhite : (jetWhiteLabel f).val % 2 ≠ 0 := by fin_cases f <;> decide
    simp only [Prod.fst, Prod.snd, eq_self, true_iff, ite_true, owner, A, z₀, K, O]
    rw [if_pos hWhite]
    apply congrArg (fun q : ℂ => torusFirstTreesBlackSiteGauge d.G.twist
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p)) * q)
    let V := uvFieldPlanarSectionSites d.sites t.1
    let ix := (Fintype.equivFin (JetLeg × V)).symm
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
    have hg (g : Fin 2) : vacuumPlanarSpatial_flavorColor (g, 1) = jetWhiteLabel g := by
      fin_cases g <;> rfl
    symm
    simpa only [hg, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply] using
      uvSection_exteriorLift_mul_apply V ix O.shell.p 1 (fun _ z => A z.val)
        ((1 + J.transpose * C).transpose)⁻¹
        (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x, hx⟩))
  · simp [Function.comp_apply, hx]

private theorem uvSection_shortReceiverBlocks
    (S : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves S O M)
    (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator S V ix
    let b (g : Fin 2) (z : V) := ix.symm ((jetBlackLabel g, JetMultiIndex.zero), z)
    let w (f : Fin 2) (a : Option (Fin 2)) (x : V) :=
      ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x)
    let D (g : Fin 2) : Matrix V V ℂ :=
      1 + Matrix.of (fun x y => uvSectionReducedKernel S O g (x.val - y.val))
    (∀ (g f : Fin 2) (z x : V), (1 + C * J.transpose)⁻¹ (b g z) (b f x) =
      if g = f then (D f)⁻¹ z x else 0) ∧
    (∀ (g : Fin 2) (z : V) (u : Fin m), (∀ (f : Fin 2) (x : V), u ≠ b f x) →
      (1 + C * J.transpose)⁻¹ (b g z) u = 0) ∧
    (∀ u v : Fin m, (∀ (f : Fin 2) (a : Option (Fin 2)) (x : V), v ≠ w f a x) →
      (1 + J.transpose * C)⁻¹ v u = if v = u then 1 else 0) := by
  classical
  intro C J b w D
  have hb (f : Fin 2) : infraredLabelFlavor (jetBlackLabel f) = f := by fin_cases f <;> decide
  have hw (g : Fin 2) : infraredLabelFlavor (jetWhiteLabel g) = g := by fin_cases g <;> decide
  have hCol (x y : V) (f g : Fin 2) (a : JetMultiIndex) (hfg : f ≠ g) :
      C (b f x) (ix.symm ((jetWhiteLabel g, a), y)) = 0 := by
    simp only [C, b, vacuumPlanarSpatial_sectionCutoffMatrix, Equiv.apply_symm_apply,
      sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing,
      hb, hw, hfg, and_false, ite_false]
  have hD (f : Fin 2) : D f = 1 + Matrix.of (fun x y : V =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient S f a * C (b f x) (w f a y)) := by
    unfold D
    apply congrArg ((1 : Matrix V V ℂ) + ·)
    ext x y
    simp only [Matrix.of_apply, C, b, w, vacuumPlanarSpatial_sectionCutoffMatrix,
      Equiv.apply_symm_apply]
    have hTranslate (a : JetMultiIndex) :
        (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
            ((jetBlackLabel f, JetMultiIndex.zero), x.val) ((jetWhiteLabel f, a), y.val) =
          (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
            ((jetBlackLabel f, JetMultiIndex.zero), x.val - y.val) ((jetWhiteLabel f, a), 0) := by
      simpa only [sub_add_cancel, zero_add] using
        (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).translate y.val
          ((jetBlackLabel f, JetMultiIndex.zero), x.val - y.val) ((jetWhiteLabel f, a), 0)
    simp_rw [hTranslate]
    exact (vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O 0)
      S f (x.val - y.val) (vacuumPlanarSpatial_sectionDiagonal_white_integrable S O hM 0 f)).symm
  have hdet (f : Fin 2) : (D f).det ≠ 0 := ((hM 0 f).2.2.2.2.2.2 V).1
  have hJ : J = ∑ f : Fin 2, ∑ a : Option (Fin 2), ∑ x : V,
      Matrix.single (b f x) (w f a x) (lastMode_compensatingJetCoefficient S f a) := by
    unfold J vacuumPlanarSpatial_windowCompensator
    rw [Fintype.sum_prod_type]
  obtain ⟨hBlack, hBlackZero⟩ := uvSection_blackReceive_entries S V ix C hCol
    (fun f => by
      change (1 + Matrix.of (fun x y : V => ∑ a : Option (Fin 2),
        lastMode_compensatingJetCoefficient S f a * C (b f x) (w f a y))).det ≠ 0
      rw [← hD f]
      exact hdet f)
  refine ⟨fun g f z x => ?_, fun g z u hu => hBlackZero (z, g) u (fun y => hu y.2 y.1), ?_⟩
  · rw [hD f]
    exact hBlack (z, g) (x, f)
  · obtain ⟨_, hWhiteZero⟩ := uvWhiteReceive_entries_generic
      (lastMode_compensatingJetCoefficient S) ix C J hJ hCol D hD hdet
    exact fun u v hv => hWhiteZero u v (fun x f a => hv f a x)

/-- The lifted black receiver converges at any exterior jet. The only
nonzero columns are those at black zero jets. -/
theorem uvSection_blackReceiverLift_tendsto
    (S : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves S O M)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (A : Pt → ℂ) (hA : Summable (fun z => ‖A z‖))
    (j : JetLeg) (x : Pt) :
    ∃ L : ℂ, Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then
        ∑ g : Fin 2, ∑ z : V, (A z.val * vacuumPlanarSpatial_jetPhase O.shell.p (jetBlackLabel g) z.val) *
          (1 + vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V) *
            (vacuumPlanarSpatial_windowCompensator S V (ix V)).transpose)⁻¹
            ((ix V).symm ((jetBlackLabel g, JetMultiIndex.zero), z))
            ((ix V).symm (j, ⟨x, hx⟩))
      else 0) atTop (𝓝 L) := by
  classical
  let entry (V : Finset Pt) (g : Fin 2) (z : V) : ℂ :=
    if hx : x ∈ V then
      (1 + vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V) *
        (vacuumPlanarSpatial_windowCompensator S V (ix V)).transpose)⁻¹
        ((ix V).symm ((jetBlackLabel g, JetMultiIndex.zero), z)) ((ix V).symm (j, ⟨x, hx⟩))
    else 0
  let coef (g : Fin 2) (z : Pt) := A z * vacuumPlanarSpatial_jetPhase O.shell.p (jetBlackLabel g) z
  by_cases hj : ∃ f : Fin 2, j = (jetBlackLabel f, JetMultiIndex.zero)
  · obtain ⟨f, rfl⟩ := hj
    let column (g : Fin 2) (z : Pt) := if g = f then
      uvKernelRes (fun v => -uvSectionReducedKernel S O g v) (z - x) else 0
    have hcoef (g : Fin 2) : Summable fun z => ‖coef g z‖ := by
      simpa only [coef, norm_mul, show ∀ z, ‖vacuumPlanarSpatial_jetPhase O.shell.p
        (jetBlackLabel g) z‖ = 1 from fun _ => Complex.norm_exp_I_mul_ofReal _, mul_one] using hA
    have hlim (g : Fin 2) (z : Pt) :
        Tendsto (fun V : Finset Pt => if hz : z ∈ V then entry V g ⟨z, hz⟩ else 0)
          atTop (𝓝 (column g z)) := by
      have h := uvSection_blackReceive_tendsto S O M hM 0 m ix g f z x
      exact h
    have hbound (V : Finset Pt) (g : Fin 2) (z : V) : ‖entry V g z‖ ≤ 2 := by
      unfold entry
      split_ifs with hx
      · rw [(uvSection_shortReceiverBlocks S O M hM V (ix V)).1 g f z ⟨x, hx⟩]
        split_ifs
        · obtain ⟨_, _, hs, hm, -⟩ := hM 0 f
          exact uvKernel_finiteInverse_entry_le hs hm V z ⟨x, hx⟩
        · simp
      · simp
    refine ⟨_, (tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun g _ =>
      vacuumPlanarSpatial_outgoingLift_tendsto (coef g) (fun V => entry V g) (column g)
        2 (by norm_num) (hcoef g) (fun V z => hbound V g z) (hlim g)).congr fun V => ?_⟩
    by_cases hx : x ∈ V <;> simp [coef, entry, hx]
  · refine ⟨0, tendsto_const_nhds.congr fun V => ?_⟩
    by_cases hx : x ∈ V
    · rw [dif_pos hx]
      symm
      apply Finset.sum_eq_zero
      intro g _
      apply Finset.sum_eq_zero
      intro z _
      rw [(uvSection_shortReceiverBlocks S O M hM V (ix V)).2.1 g z _ (fun f y h => hj
        ⟨f, congrArg Prod.fst ((ix V).symm.injective h)⟩), mul_zero]
    · rw [dif_neg hx]

private theorem uvSectionS8PrincipalReceiver_black_tendsto
    (d : UVSectionS8PhysicalDatum F P β) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (p : Fin (Fintype.card X[d.T])) (j : JetLeg) (x : Pt) :
    ∃ R : ℂ, Tendsto (fun t : Window =>
      if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 (p, 1) (j, ⟨x, hx⟩)
      else 0) 𝓕 (𝓝 R) := by
  classical
  let O := P.O d.i d.y
  let owner := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p)
  let z₀ : Pt := torusFirstStepModeCoordinates owner
  let K : Pt → ℂ := (P.K d.i).externalKernel d.y
  let A (z : Pt) := (Real.sqrt P.C.scale : ℂ) * K (z₀ - z)
  have hrow := uvSectionS8PrincipalReceiver_eventually_eq_colourConvolution d (p, 1)
  by_cases hj : j.1.val % 2 = 0
  · have hK : Summable (fun z => ‖K z‖) := by
      apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro z
      apply le_mul_of_one_le_left (norm_nonneg _)
      unfold firstIntegrationSpatialWeight
      exact Real.one_le_exp (mul_nonneg P.C.externalExponent_pos.le (Real.sqrt_nonneg _))
    have hA : Summable (fun z => ‖A z‖) := by
      have hShift : Summable (fun z : Pt => ‖K (z₀ - z)‖) :=
        hK.comp_injective (fun z y h => sub_right_inj.mp h)
      simpa only [A, norm_mul] using hShift.mul_left ‖(Real.sqrt P.C.scale : ℂ)‖
    have hV : Tendsto (fun t : Window => uvFieldPlanarSectionSites d.sites t.1) 𝓕 atTop :=
      tendsto_atTop.2 (uvFieldPlanarSectionSites_eventually_contains d.sites)
    obtain ⟨L, hL⟩ := uvSection_blackReceiverLift_tendsto (sourceFastSetup (P.fast d.i) d.y)
      O M hM (fun V => Fintype.card (JetLeg × V)) (fun _ => (Fintype.equivFin _).symm) A hA j x
    refine ⟨_, ((hL.comp hV).const_mul (torusFirstTreesWhiteSiteGauge d.G.twist owner)).congr' ?_⟩
    filter_upwards [hrow] with t ht
    by_cases hx : x ∈ uvFieldPlanarSectionSites d.sites t.1
    · simp only [Function.comp_apply, hx, dite_true]
      rw [ht]
      simp only [Prod.fst, Prod.snd, hj, one_ne_zero, not_true_eq_false, iff_self, ite_true,
        ite_false, owner, A, z₀, K, O]
      apply congrArg (fun q : ℂ => torusFirstTreesWhiteSiteGauge d.G.twist
        (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p)) * q)
      let V := uvFieldPlanarSectionSites d.sites t.1
      let ix := (Fintype.equivFin (JetLeg × V)).symm
      let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
      let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
      have hg (g : Fin 2) : vacuumPlanarSpatial_flavorColor (g, 0) = jetBlackLabel g := by
        fin_cases g <;> rfl
      simpa only [hg] using (uvSection_exteriorLift_mul_apply V ix O.shell.p 0
        (fun _ z => A z.val) (1 + C * J.transpose)⁻¹ (ix.symm (j, ⟨x, hx⟩))).symm
    · simp [Function.comp_apply, hx]
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hrow] with t ht
    by_cases hx : x ∈ uvFieldPlanarSectionSites d.sites t.1
    · rw [dif_pos hx, ht]
      simp [hj]
    · rw [dif_neg hx]

private theorem uvSectionS8PrincipalReceiver_whiteJet_tendsto
    (d : UVSectionS8PhysicalDatum F P β) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ sc Ci Cg)
    (p : Fin (Fintype.card X[d.T])) (j : JetLeg) (x : Pt) :
    ∃ R : ℂ, Tendsto (fun t : Window =>
      if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 (p, 0) (j, ⟨x, hx⟩)
      else 0) 𝓕 (𝓝 R) := by
  classical
  by_cases hj : ∃ (f : Fin 2) (a : Option (Fin 2)),
      j = (jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit)
  · obtain ⟨f, a, rfl⟩ := hj
    exact uvSectionS8PrincipalReceiver_white_tendsto d M hM H p f a x
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [uvSectionS8PrincipalReceiver_eventually_eq_colourConvolution d (p, 0)] with t ht
    by_cases hx : x ∈ uvFieldPlanarSectionSites d.sites t.1
    · rw [dif_pos hx, ht]
      by_cases hcolor : j.1.val % 2 ≠ 0
      · simp only [Prod.fst, Prod.snd, eq_self, true_iff, ite_true]
        rw [if_pos hcolor]
        let V := uvFieldPlanarSectionSites d.sites t.1
        let ix := (Fintype.equivFin (JetLeg × V)).symm
        let C := vacuumPlanarSpatial_sectionCutoffMatrix (P.O d.i d.y) 0 V ix
        let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
        let z₀ := torusFirstStepModeCoordinates
          (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p))
        let A (z : V) := (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (z.val - z₀)
        have hrow := (uvSection_shortReceiverBlocks (sourceFastSetup (P.fast d.i) d.y)
          (P.O d.i d.y) M hM V ix).2.2
        have hprod := uvSection_exteriorLift_mul_apply V ix (P.O d.i d.y).shell.p 1
          (fun _ => A) ((1 + J.transpose * C).transpose)⁻¹ (ix.symm (j, ⟨x, hx⟩))
        symm
        apply mul_eq_zero.mpr
        right
        refine hprod.trans ?_
        refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun z _ => ?_
        have hg : vacuumPlanarSpatial_flavorColor (g, 1) = jetWhiteLabel g := by fin_cases g <;> rfl
        simp only [hg, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
        rw [hrow _ _ (fun f a y h => hj ⟨f, a, congrArg Prod.fst (ix.symm.injective h)⟩),
          ite_eq_right, mul_zero]
        exact fun h => hj ⟨g, none, congrArg Prod.fst (ix.symm.injective h)⟩
      · simp [hcolor]
    · rw [dif_neg hx]

/-- Both actual principal receiving colours converge after taking the pinned
image sum, on the product filter of the physical short window. -/
theorem uvSectionS8ShortImageReceiver_exists_limit_of_rate
    (d : UVSectionS8PhysicalDatum F P β) {M a b' κ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 < a) (hb : 0 ≤ b') (hExt : b' ≤ P.C.externalExponent)
    (hrate : 2 * b' ≤ κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hsmall : 6 * Fintype.card JetLeg * Ci * ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val / 2 ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hgap : 2 * a * Real.sqrt (s.val / 2) < b') :
    ∃ R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ,
      ∀ j p q, Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕 (𝓝 (R j p q)) := by
  classical
  have hPoint (p : Fin (Fintype.card X[d.T]) × Fin 2) (j : JetLeg) (x : Pt) :
      ∃ L : ℂ, Tendsto (fun t : Window =>
        if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
          (uvSectionS8PrincipalMatrixData d t).2 p (j, ⟨x, hx⟩)
        else 0) 𝓕 (𝓝 L) := by
    obtain ⟨p, c⟩ := p
    fin_cases c
    · exact uvSectionS8PrincipalReceiver_whiteJet_tendsto d M hM H p j x
    · exact uvSectionS8PrincipalReceiver_black_tendsto d M hM p j x
  choose L hL using hPoint
  choose major _ hSum hBound using uvSectionS8PrincipalReceiver_eventually_summable_majorant_of_rate
    d H ha hb hExt hrate hsmall hscale hgap
  have hImage (j : FiniteVolumeJetIndex Γ[d.T]) (p : Fin (Fintype.card X[d.T]) × Fin 2) :
      ∃ R : Fin (j.1 + 2) → ℂ,
        ∀ q, Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p q) 𝓕 (𝓝 (R q)) :=
    ⟨_, uvSectionS8ShortImageReceiver_tendsto_of_pointwise d j p (L p) (major p)
      (hL p) (hSum p) (hBound p)⟩
  choose R hR using hImage
  exact ⟨R, hR⟩

/-- A selected-line or residual-column mark carries the same covariance
mark of the primitive history multiplied by the principal receiving factors. -/
theorem outerBBFFirstChange_covariance_append_receivers
    {V : Type*} [Fintype V] [LinearOrder V] {q ne d : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint : Fin ne → ℂ) (r r₀ : Fin d → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ)
    (i : Fin S.toList.length ⊕ Fin (q - S.toList.length)) :
    outerBBFFirstChange S b w h sign (Fin.append endpoint r) (Fin.append endpoint r₀) C C₀ (.inr i) =
      outerBBFFirstChange S b w h sign endpoint endpoint C C₀ (.inr i) * ∏ j, r₀ j := by
  cases i <;>
    simp only [outerBBFFirstChange, Fin.prod_univ_add, Fin.append_left, Fin.append_right] <;> ring

/-- A receiving mark carries the intact native BBF factor on the same
primitive history. The marked receiving slot retains its mixed factors. -/
theorem outerBBFFirstChange_receiver_append
    {V : Type*} [Fintype V] [LinearOrder V] {q ne d : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint : Fin ne → ℂ) (r r₀ : Fin d → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ)
    (i : Fin d) :
    outerBBFFirstChange S b w h sign (Fin.append endpoint r) (Fin.append endpoint r₀) C C₀
      (.inl (Fin.natAdd ne i)) =
      outerBBFProduct S b w h sign endpoint C * outerFirstChangedFactor r r₀ i := by
  have hlt (j : Fin ne) : Fin.castAdd d j < Fin.natAdd ne i := by
    exact Fin.lt_def.mpr (by simpa using j.isLt.trans_le (Nat.le_add_right _ _))
  simp only [outerBBFFirstChange, outerBBFProduct, outerFirstChangedFactor, Fin.prod_univ_add,
    hlt, ite_true, Fin.natAdd_lt_natAdd_iff, Fin.natAdd_inj, Fin.append_left, Fin.append_right]
  ring

/-- Summing a separated receiving majorant over the chart puts the fixed
position at the emitter sent to zero. Every other emitter contributes its
full receiving sum. -/
theorem uvSection_sum_pinnedReceivingProducts
    {A B : Type*} [Fintype A] [Fintype B] [Zero B] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → A × B → ℝ) :
    (∑ l : (Fin (n + 1) → A) × (Fin n → B),
      ∏ i, w i (l.1 (σ i), Fin.cons (α := fun _ => B) 0 l.2 (σ i))) =
      (∑ a : A, w (σ.symm 0) (a, 0)) *
        ∏ j : Fin n, ∑ a : A × B, w (σ.symm j.succ) a := by
  classical
  let f (i : Fin (n + 1)) := w (σ.symm i)
  have hperm (l : (Fin (n + 1) → A) × (Fin n → B)) :
      (∏ i, w i (l.1 (σ i), Fin.cons (α := fun _ => B) 0 l.2 (σ i))) =
        ∏ i, f i (l.1 i, Fin.cons (α := fun _ => B) 0 l.2 i) := by
    simpa only [f, Equiv.symm_apply_apply] using
      Equiv.prod_comp σ (fun i => f i (l.1 i, Fin.cons (α := fun _ => B) 0 l.2 i))
  simp_rw [hperm]
  change _ = (∑ a : A, f 0 (a, 0)) * ∏ j : Fin n, ∑ a : A × B, f j.succ a
  rw [Fintype.sum_prod_type,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  let g (j : Fin n) (a : A) := ∑ b : B, f j.succ (a, b)
  calc
    _ = ∑ a : A, f 0 (a, 0) * ∑ tail : Fin n → A, ∏ j, g j (tail j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tail _
      rw [← Finset.mul_sum]
      exact congrArg (fun q : ℝ => f 0 (a, 0) * q)
        (uvPi_sum_prod (fun j : Fin n => fun b : B => f j.succ (tail j, b)))
    _ = _ := by
      simp_rw [uvPi_sum_prod g, ← Finset.sum_mul]
      simp only [g, Fintype.sum_prod_type]

/-- The outgoing profile of the native receiver is the twisted periodization
of the very same selected kernel used in the principal receiving limits. -/
theorem uvSectionS8ShortActualExternal_eq_selectedImageSum
    (d : UVSectionS8PhysicalDatum F P β) (x : Pt) :
    let τ := torusFirstStepOrientationCharacter d.G.twist
    τ x * torusFirstStepActualExternalQuotientValue (T := d.T) (P.cut d.i) d.G.twist 0
      (x : Q[d.T]) =
        firstStepTwistedImageSum Γ[d.T] ((τ⁻¹).compAddMonoidHom Γ[d.T].subtype)
          ((P.K d.i).externalKernel d.y) x := by
  intro τ
  let cut := P.cut d.i
  let K := P.K d.i
  have hw : cut.cutoff.weights = d.i.val :=
    congrArg FirstIntegrationCutoff.weights (P.cut_eq d.i)
  have hd : cut.cutoff.d.val = P.d :=
    congrArg (fun C : FirstIntegrationCutoff => C.d.val) (P.cut_eq d.i)
  have hprofile : cut.profile.toFun = firstParametersProfile.toFun :=
    congrArg FirstParametersProfile.toFun (P.profile_eq d.i)
  have hmult (p : ℝ × ℝ) : K.externalMultiplier d.y p =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
        (2 * cut.cutoff.d.val) p := by
    rw [hw, hd, hprofile, ← P.scale_eq]
    exact P.external_eq d.i d.y p
  rw [show K.externalKernel d.y = _ from
    funext (lastMode_movingFamily_externalKernel_eq_of_multiplier K d.y cut hmult)]
  exact torusFirstStep_actualExternal_eq_localImageSum (T := d.T) cut d.G.twist 0 x

/-- At a short displacement the native outgoing profile differs from its
principal value by an exponentially small external image remainder. -/
theorem uvSectionS8ShortActualExternal_sub_selected_le
    (d : UVSectionS8PhysicalDatum F P β) (x : Pt)
    (hx : momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ vacuumTreeSystole d.T / 4) :
    let τ := torusFirstStepOrientationCharacter d.G.twist
    ‖τ x * torusFirstStepActualExternalQuotientValue (T := d.T) (P.cut d.i) d.G.twist 0
      (x : Q[d.T]) - (P.K d.i).externalKernel d.y x‖ ≤
        Real.exp (-P.C.externalExponent * Real.sqrt (3 * vacuumTreeSystole d.T / 4)) *
          P.C.externalMass := by
  intro τ
  let θ := (τ⁻¹).compAddMonoidHom Γ[d.T].subtype
  let f := (P.K d.i).externalKernel d.y
  let a := P.C.externalExponent
  have hθ (γ : Γ[d.T]) : ‖θ γ‖ = 1 :=
    torusFirstStepOrientationCharacter_norm d.G.twist (-γ.val)
  have hf := (P.K d.i).external_summable d.y
  have hs : Summable (fun z : Pt => ‖f z‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => by
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      exact Real.one_le_exp (mul_nonneg P.C.externalExponent_pos.le (Real.sqrt_nonneg _)))
  have hsum : Summable (fun γ : Γ[d.T] => θ γ * f (x + γ.val)) := by
    apply Summable.of_norm
    simp only [norm_mul, hθ, one_mul]
    exact hs.comp_injective (fun γ δ h => Subtype.ext (add_left_cancel h))
  have hSystole : 0 ≤ vacuumTreeSystole d.T := by
    obtain ⟨p, _, hp⟩ := (vacuumTreeSystole_spec d.T).1
    rw [hp]
    exact momentumNorm_nonneg _
  have hperiod (γ : Γ[d.T]) (hγ : γ ≠ 0) :
      vacuumTreeSystole d.T / 4 + 3 * vacuumTreeSystole d.T / 4 ≤
        momentumNorm ((γ.val.1 : ℝ), (γ.val.2 : ℝ)) := by
    let e := torusFirstStep_periodModeEquiv d.T
    have hp : e.symm γ ≠ 0 := by
      intro h
      exact hγ (by rw [← e.apply_symm_apply γ, h, map_zero])
    have hmode : γ.val = torusFirstStepModeCoordinates (e.symm γ).val :=
      (congrArg Subtype.val (e.apply_symm_apply γ)).symm
    rw [show vacuumTreeSystole d.T / 4 + 3 * vacuumTreeSystole d.T / 4 =
      vacuumTreeSystole d.T by ring, hmode]
    simpa [torusFirstStepModeCoordinates, momentumNorm, rgIntegerDisplacement] using
      (vacuumTreeSystole_spec d.T).2 (e.symm γ) hp
  rw [uvSectionS8ShortActualExternal_eq_selectedImageSum,
    firstStepTwistedImageSum_sub_eq_remainder _ θ f x hsum]
  refine (firstStepImageRemainder_norm_le Γ[d.T] θ hθ f a _ _
    P.C.externalExponent_pos (by linarith) (by linarith) hf hperiod x hx).trans ?_
  exact mul_le_mul_of_nonneg_left ((P.K d.i).external_mass d.y) (Real.exp_nonneg _)

/-- The short history puts the emitter sent to receiving slot zero in the
quarter-systole ball required by the external image estimate. -/
theorem uvSectionS8ShortPinnedEmitter_modeDist_le
    (d : UVSectionS8PhysicalDatum F P β) {k n : ℕ}
    (h : UVNativeFieldHistory d.T k) (σ : Equiv.Perm (Fin (n + 2)))
    (e : n + 2 = physicalT3OuterEmittedDegree h.val)
    {L : ℝ} (hL : uvSectionFieldLength F d.hT 0 σ h = some L)
    (hshort : L < vacuumTreeSystole d.T / 4) :
    let pin := physicalT3OuterEmittingLabel h.val (Fin.cast e (σ.symm 0))
    let x := torusFirstStepModeCoordinates
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T pin.1))
    momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ vacuumTreeSystole d.T / 4 := by
  intro pin x
  have howner := uvSectionFieldLength_emitter_ownerDist_le F d.hT 0 σ h e (by omega)
    hL (Fin.cast e (σ.symm 0))
  have hx : momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ L - 1 := by
    simpa [pin, x, uvSectionOwnerDist, torusFirstStepModeCoordinates,
      momentumNorm, rgIntegerDisplacement] using howner
  linarith

/-- The short covariance and receiving image remainders can pay the full chart
diameter exponential while retaining half of their quarter-systole rate. -/
theorem uvSectionS8ShortPermutationLimitMass_absorb_chart
    (d : UVSectionS8PhysicalDatum F P β) {κ ρ a H : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hH : F.shapeConstant ≤ H)
    (hshape : rgTorusShapeNorm d.T ≤ H) (ha : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2)
    (C : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k) (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) :
    let root := Real.sqrt ((s.val / 2) * (vacuumTreeSystole d.T / 4))
    Real.exp (-(a * root)) * uvSectionS8ShortPermutationLimitMass d κ ρ C R z σ ≤
      Real.exp (-((a / 2) * root)) * uvSectionS8ShortPermutationLimitMass d 0 ρ C R z σ := by
  intro root
  unfold uvSectionS8ShortPermutationLimitMass
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  let j : FiniteVolumeJetIndex Γ[d.T] := ⟨z.2.val.degree - 2, x⟩
  have hw : finiteVolumeJetChartWeight Γ[d.T] κ ρ (s.val / 2) j =
      finiteVolumeJetChartWeight Γ[d.T] 0 ρ (s.val / 2) j *
        Real.exp (κ * Real.sqrt ((s.val / 2) * finiteVolumeJetDiameter Γ[d.T] (Fin.cons 0 x.2))) := by
    simp only [j, finiteVolumeJetChartWeight, zero_mul, Real.exp_zero, mul_one, mul_assoc]
  rw [hw]
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · rw [mul_comm (Real.exp (-(a * root))), mul_assoc (finiteVolumeJetChartWeight Γ[d.T] 0 ρ (s.val / 2) j),
      mul_comm (Real.exp (-((a / 2) * root))), mul_comm (Real.exp (-(a * root)))]
    exact mul_le_mul_of_nonneg_left (uvChartExponent_absorb_torus (F.shapeConstant_pos.trans_le hH) hκ
      (half_pos s.property).le (uvPlaneTorusDiameterBound_two H hshape (Fin.cons 0 x.2))
      (vacuumTreeSystole_quarter_ge F d.hT hH) ha)
      (finiteVolumeJetChartWeight_pos _ _ _ _ hρ (half_pos s.property) j).le
  · split <;> positivity
end TiltedIsing.Impl.RG.Packet3
