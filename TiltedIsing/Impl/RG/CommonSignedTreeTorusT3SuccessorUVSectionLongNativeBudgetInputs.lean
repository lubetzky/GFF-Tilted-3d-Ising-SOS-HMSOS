-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenMarkov
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusCovarianceCaps
import Mathlib.Tactic

/-! # Selector budgets and the stencil cap for the long-native Markov estimate -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

attribute [local instance] Classical.propDecidable
noncomputable local instance orbitDecidableEq (T : RGTorusShape) : DecidableEq (RGTorusEdgeOrbit T) :=
  Classical.decEq _

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The scale-sensitive empty-word site input used by the all-orders Markov estimate. It includes
the pressure chart and its determinant nonvanishing clause, with the activity budget proportional
to the selected source scale. -/
@[expose] def UVSectionLongNativeSiteBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (η M rate Bsite : ℝ) : Prop :=
  ∃ chart : ∀ p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p),
    (∀ p tag, vacuumTorusEndpointSplitMass d.Q d.hT (P.K d.i).weights d.G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix (P.K d.i).weights d.G.twist).det‖ ≠ 0) ∧
    ∀ x : QuotientHexVertex (rgPeriodLattice d.T.basis),
      (∑' p : TorusFirstTreesInput d.T J[d.T,(∅ : Finset CoefficientRgEdge)],
        if x ∈ torusFirstTreesInputSupport p ∧ p.isLeft then
          ENNReal.ofReal (Real.exp (rate * vacuumTorusInputSize p)) *
            ENNReal.ofReal
              (uvUnaryTorusPatchActivity d.Q d.hT (P.K d.i).weights d.G.twist η M chart p)
        else 0) ≤
        ENNReal.ofReal (Bsite * coefficientRgMovingScale Cd cd β)

/-- The pressure chart threshold lies below the seed carried by the selected joint datum. -/
@[expose] def UVSectionLongNativeSeedFloor (Nsite Nseed : ℕ) : Prop := Nsite ≤ Nseed

/-- The selected source scale lies below the two pre-member chart thresholds used by the
all-orders fast-sample estimate. The native threshold is exactly the first witness chosen by
`physicalTorusUVNativeBudgets_of_supportBound support d.hSupport`; the jet threshold is exactly
the first witness chosen by `physicalTorusUVJetFactors_of_supportBound support d.hSupport`.
Keeping the producer expressions in this contract lets the S-8 selector export both inequalities
on its selected member. -/
@[expose] noncomputable def UVSectionLongNativeChartCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) : Prop :=
  s.val ≤ Classical.choose (physicalTorusUVNativeBudgets_of_supportBound support d.hSupport) ∧
    s.val ≤ Classical.choose (physicalTorusUVJetFactors_of_supportBound support d.hSupport)

/-- Additional scale input for the complete stencil remainder. The first conjunct is the exact
`physicalVacuumTorusStencil_selectCap_of_supportBound` cap at the selected support, shape,
geometric floor `lo`, and Markov margin `η`. The second conjunct lets the same seed floor pay the
producer's torus-size condition. -/
@[expose] noncomputable def UVSectionLongNativeStencilCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (Nsite : ℕ) (lo η : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η) : Prop :=
  s.val ≤ Classical.choose
      (physicalVacuumTorusStencil_selectCap_of_supportBound (B := support) (H := H) (lo := lo)
        (η := η) d.hSupport hH hlo hη) ∧
    lo ≤ (Nsite : ℝ) * (s.val / 2)

/-- The selected seed floor pays the size side condition in the stencil-cap producer. -/
theorem uvSectionLongNativeStencilSize_of_caps_and_seedFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (Nsite : ℕ) (lo η : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η)
    (hCaps : UVSectionLongNativeStencilCaps d Nsite lo η hH hlo hη)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed) :
    lo ≤ (d.T.scale : ℝ) * (s.val / 2) := by
  have hSite : (Nsite : ℝ) ≤ (Nseed : ℝ) := by exact_mod_cast hSeed
  have hT : (Nseed : ℝ) ≤ (d.T.scale : ℝ) := by exact_mod_cast d.hTScale
  calc
    lo ≤ (Nsite : ℝ) * (s.val / 2) := hCaps.2
    _ ≤ (Nseed : ℝ) * (s.val / 2) :=
      mul_le_mul_of_nonneg_right hSite (div_nonneg s.property.le (by norm_num))
    _ ≤ (d.T.scale : ℝ) * (s.val / 2) :=
      mul_le_mul_of_nonneg_right hT (div_nonneg s.property.le (by norm_num))

/-- The datum's dependent frame binding transports the selected packet chart to its physical
frame. -/
theorem uvSectionLongNativeFrameChart_of_binding
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (y : DressedSourceParameter s.val b)
    (frame : LastModeMovingCoordinates T G.twist)
    (hFamily : frame.family = P.fast i)
    (hScale : (P.fast i).toSmall.s₀.val = s.val)
    (hStar : (P.fast i).toSmall.bStar = b)
    (hMember : Eq.mp
      (congrArg (fun z : DressedDispersionSourceFastFamily =>
        DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) hFamily |>.trans
        (congrArg₂ DressedSourceParameter hScale hStar)) frame.member = y) :
    S2PhysicalChart frame.family frame.member (P.O i y) := by
  cases frame with
  | mk family member discarded order J q scale hscale =>
    change family = P.fast i at hFamily
    subst family
    have hScale' : (P.fast i).s₀.val = s.val := by
      simpa only [DressedDispersionSourceFastFamily.toSmall] using hScale
    have hStar' : (P.fast i).bStar = b := by
      simpa only [DressedDispersionSourceFastFamily.toSmall] using hStar
    let e := congrArg₂ DressedSourceParameter hScale' hStar'
    have hMember' : Eq.mp e member = y := by
      simpa only [e, hScale', hStar', DressedDispersionSourceFastFamily.toSmall] using hMember
    change DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar at member
    have hmember : member = Eq.mpr e y := by
      cases e
      exact hMember'
    have hchartCast : S2PhysicalChart (P.fast i) (Eq.mpr e y) (P.O i y) := by
      cases e
      exact P.chart i y
    change S2PhysicalChart (P.fast i) member (P.O i y)
    rw [hmember]
    exact hchartCast

/-- The native chart cap gives the inverse-map and second-derivative bounds used by the
fast-sample spectral and stencil estimates, while the jet cap supplies nonvanishing and the
one-half reserve on the selected frame. -/
theorem uvSectionLongNativeChartBounds_of_caps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (hCaps : UVSectionLongNativeChartCaps d) :
    ∃ I E₀ : ℝ, 0 < I ∧ 0 < E₀ ∧
      ‖(P.O d.i d.y).A.symm.toContinuousLinearMap‖ ≤ I ∧
      (∀ q, ‖iteratedFDeriv ℝ 2 (P.O d.i d.y).shell.D q‖ ≤ E₀) ∧
      E₀ * (2 * I)^2 * (P.O d.i d.y).shell.dStar.val ≤ 1/8 ∧
      (1 + 4 * I) * (P.O d.i d.y).shell.dStar.val ≤ 1/16 ∧
      (∀ i, ‖physicalTorusUVJetFactor d.G d.frame (P.O d.i d.y) 0 i - 1‖ ≤ 1/2) ∧
      ∀ j i, physicalTorusUVJetFactor d.G d.frame (P.O d.i d.y) j i ≠ 0 := by
  classical
  let hNative := physicalTorusUVNativeBudgets_of_supportBound support d.hSupport
  let capNative := Classical.choose hNative
  have hcapNativePos : 0 < capNative := (Classical.choose_spec hNative).1
  obtain ⟨I, E₀, hI, hE₀, hNativeFor⟩ := (Classical.choose_spec hNative).2
  obtain ⟨M, G₀, hM, hG₀, hNativeAt⟩ := hNativeFor P.C s hCaps.1
  have hfastChart : (P.fast d.i).source.chart = kasteleynFamilyChart (P.K d.i).weights := by
    simpa only [P.weight_eq d.i] using
      (show (P.fast d.i).source.chart = kasteleynFamilyChart d.i.val from rfl)
  have hfastSupport : firstStepFamilyMovingSupportConstant (P.fast d.i).source = support := by
    change firstStepFamilyMovingSupportConstant
      (kasteleynDressedDispersionSourceWith d.i.val (P.Wt d.i)) = support
    exact P.support_eq d.i
  have hNativeData := hNativeAt (P.K d.i).weights (P.fast d.i) d.y (P.O d.i d.y)
    (P.K d.i) hfastChart hfastSupport.le (by rfl) (P.chart d.i d.y)
    (P.covariance_eq d.i d.y)
  rcases hNativeData with ⟨hmap, hderiv, hcapD, hcapJ, _⟩
  have hFrameChart := uvSectionLongNativeFrameChart_of_binding P d.i d.G (P.O d.i d.y)
    d.y d.frame d.hFrameFamily d.hScale d.hStar d.hFrameMember
  have hjetChart : d.frame.family.source.chart = kasteleynFamilyChart (P.K d.i).weights := by
    rw [d.hFrameFamily]
    simpa only [P.weight_eq d.i] using hfastChart
  have hjetSupport : firstStepFamilyMovingSupportConstant d.frame.family.source ≤ support := by
    rw [d.hFrameFamily]
    exact hfastSupport.le
  have hjetScale : d.frame.family.s₀.val ≤
      Classical.choose (physicalTorusUVJetFactors_of_supportBound support d.hSupport) := by
    calc
      d.frame.family.s₀.val = (P.fast d.i).s₀.val := by rw [d.hFrameFamily]
      _ = s.val := by rfl
      _ ≤ Classical.choose (physicalTorusUVJetFactors_of_supportBound support d.hSupport) := hCaps.2
  have hJetProducer := physicalTorusUVJetFactors_of_supportBound support d.hSupport
  have hjetNonzero := (Classical.choose_spec hJetProducer).2 d.G d.frame
    (P.K d.i).weights (P.O d.i d.y) hjetChart hjetSupport hjetScale hFrameChart
  have hparam : physicalChartParameterNorm
      (sourceFastSetup d.frame.family d.frame.member).y ≤ (P.O d.i d.y).shell.dStar.val := by
    rw [hFrameChart.1]
    exact d.frame.member.property.trans (mul_le_of_le_one_left
      d.frame.family.s₀.property.le
      (d.frame.family.bStar_small.trans
        (dressedSourceFastScale_spec d.frame.family.source).2.2.2.2))
  have hjet := physicalTorusUVJetFactor_reserve_of_chartBounds d.G d.frame (P.O d.i d.y)
    hFrameChart.2.1
    (physicalTorusUVOuterCutoff_eq_of_physicalChart d.frame.family d.frame.member
      (P.O d.i d.y) hFrameChart)
    hFrameChart.1 I E₀ hI (le_of_lt hE₀) hmap hderiv hcapD hcapJ hparam
  exact ⟨I, E₀, hI, hE₀, hmap, hderiv, hcapD, hcapJ, (fun i => hjet 0 i), hjetNonzero⟩

theorem uvSectionLongNativeSeedFloor_torusScale
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed Nsite : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed) : Nsite ≤ d.T.scale :=
  hSeed.trans d.hTScale

end TiltedIsing.Impl.RG.Packet3
