-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldBareActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneWindowImageReadout

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteResummation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTerms
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSuppliedPlanarBaseline
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldTorusPartition
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCarryBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCountedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffAnalytic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitJointEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumDistinctVacuumTailBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberLowerMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusWindingAnalyticEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowSourced
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import Mathlib.Tactic

/-! # The signed cutoff-zero field readout on the original finite site window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory PowerSeries Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance singletonFieldBareReadoutRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- The normalized cutoff-zero exterior logarithm sums the individual bare
field histories at one finite site window and relative image. The rooted
scalar disc controls activity evaluation, while the original joint field
mass justifies grouping the marked terms by their connected order. -/
theorem allWord_fieldBareWindow_hasSum_cutoffZero_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W₀ : HexCoord → CorrectGramSpace) (B₀ : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W₀ B₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    {q : ℕ} (e : Fin (q+1) → CoefficientRgEdge) (γ : Fin q → rgPeriodLattice T.basis)
    (W : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes)
    (hsite : ∀ x ∈ W, site (loc x) = torusFirstStepModeCoordinates x.1)
    (hwave : ∀ x ∈ W, emit (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
      physicalFieldBarePlanarRetainedWave G S O 0 x)
    (I : Finset (Fin (2*G.modes))) (hI : I.Nonempty) :
    let H (k : ℕ) := Σ owner : Fin (q+1) → Fin (k+1),
      Σ p : VacuumPlanarTuple T e owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let kept (k : ℕ) (x : H k) :=
      x.2.1.val.2 = γ ∧ Finset.univ.biUnion (fun v => (x.2.1.val.1 v).support) ⊆ W
    let row (x : Σ k, H k) :=
      physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O e x.2.1 x.2.2.1 x.2.2.2 0 I
    let f := physicalVacuumNativeLatticeRow S.family S.member O 0
    let act P := 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights L M B₀ u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun a b => f (site a - site b)
    let marks := vacuumLiftedSourceEdge T e γ
    let Y t := ∑ P ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights marks t) P
    let Z t := finiteVolumeShellMoment C LinearMap.id emit (NormedSpace.exp (Y t))
    let read t := (monomialBasis G.modes).coord I
      (finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes (Z t))⁻¹ • Z t))
    let v := allWordCoordinateDirection (q+1)
    (∀ x ∈ W, firstTreePatternSeries TorusFirstTreesPlanarInput.support act
      (vacuumPlanarAbsorbedLine f) x ≠ ⊤) →
    gaussianCovarianceFunctional C (NormedSpace.exp (Y 0)) ≠ 0 →
    Summable (fun x => ‖row x‖) →
    HasSum (fun x : (Σ k, {x : H k // kept k x}) => row ⟨x.1,x.2.val⟩)
      (((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1) read 0 v)
    := by
  intro H kept row f act C marks Y Z read v hRoot hBase hAbs
  obtain ⟨R,B,hR,hB,hMajor⟩ := allWord_windowOrderMajorant_of_rootedActivity
    Q S O 0 K hK u W₀ B₀ hGram L M m a hm ha.le hdet hlocal hmass marks ha W site loc hsite hRoot
  have hActivity := allWord_fieldBareWindow_hasSum_orders_of_scalarDisc
    D β ξ K.weights marks W loc C emit I hI R hR B hB hMajor hBase
  have hScaled := hActivity.mul_left (((q+1).factorial : ℂ)⁻¹)
  let rows k := {x : H k // kept k x}
  let inc : (Σ k, rows k) → (Σ k, H k) := fun x => ⟨x.1,x.2.val⟩
  have hinc : Function.Injective inc :=
    (Function.Embedding.sigmaMap (Function.Embedding.refl ℕ) (fun k =>
      (Function.Embedding.subtype (kept k) : rows k ↪ H k))).injective
  have hMass := hAbs.comp_injective hinc
  have hOrder (k : ℕ) := physicalT3PlaneWindowFieldAtImage_eq_bareRows_of_siteReadout D β ξ
    K.weights G S O e γ (vacuumPlanarWindowInputs W) site loc emit 0
    (fun P hP x hx => hsite x ((mem_vacuumPlanarWindowInputs W P).mp hP hx))
    (fun P hP x hx => hwave x ((mem_vacuumPlanarWindowInputs W P).mp hP hx)) k I
  let Bk (k : ℕ) (o : Fin (q+1) → Fin (k+1)) :=
    {h : (Σ p : VacuumPlanarTuple T e o, PhysicalFieldBarePlanarHistory p.val.1 G.modes) //
      h.1.val.2 = γ ∧ ∀ i, h.1.val.1 i ∈ vacuumPlanarWindowInputs W}
  let E (k : ℕ) : rows k ≃ (Σ o, Bk k o) :=
    ⟨fun x => ⟨x.val.1, x.val.2, x.property.1, fun i => (mem_vacuumPlanarWindowInputs W _).mpr
        (fun a ha => x.property.2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))⟩,
      fun x => ⟨⟨x.1,x.2.val⟩,x.2.property.1, Finset.biUnion_subset_iff_forall_subset.mpr
        (fun i _ => (mem_vacuumPlanarWindowInputs W _).mp (x.2.property.2 i))⟩,
      fun x => Subtype.ext rfl,
      fun x => by cases x; rfl⟩
  let J := ExteriorAlgebra.map (LinearMap.id.prod emit)
  let order (k : ℕ) t := (monomialBasis G.modes).coord I
    (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (externalCovarianceFunctional C) (J (Y t))) (k+1))
  let a (k : ℕ) := ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1) (order k) 0 v
  change HasSum a _ at hScaled
  have hEq (k : ℕ) : (∑' x : rows k, row ⟨k,x.val⟩) = a k := by
    letI fieldWindowFibre (o : Fin (q+1) → Fin (k+1)) : Fintype (Bk k o) := by
      classical
      exact Fintype.ofEquiv _ (physicalT3PlaneWindowFieldHistoryEquiv T e o γ
        (vacuumPlanarWindowInputs W))
    rw [← (E k).symm.tsum_eq (fun x : rows k => row ⟨k,x.val⟩),tsum_fintype]
    calc
      _ = ∑ b : Σ o, Bk k o,
          physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O e b.1 b.2.val.1 b.2.val.2 0 I :=
        Finset.sum_congr rfl (fun b _ => rfl)
      _ = _ := by
        have hv : v = (fun i : Fin (q+1) => Pi.single i (1 : ℂ)) := by
          unfold v allWordCoordinateDirection
          rfl
        unfold a
        rw [hv]
        exact (hOrder k).symm
  apply hMass.of_norm.hasSum_iff.mpr
  rw [hMass.of_norm.tsum_sigma]
  exact (hScaled.congr_fun hEq).tsum_eq

end TiltedIsing.Impl.RG.Packet3

