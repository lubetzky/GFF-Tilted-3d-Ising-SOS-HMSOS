-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberOmissionProfiles
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberOmissionReadback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBinder
import Mathlib.Tactic

/-! # Final S-8 assembly with omission profiles at the selected reserves -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => (SProd.sprod (Filter.atTop : Filter ℕ)
  (Filter.atTop : Filter (Finset HexVertex)))

/-- The pointwise profile body used by the selected omission producer. -/
@[expose] def s8SelectedOmissionProfileAt
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ) (β : ℝ)
    (x : S8ReceiverTuple S Nseed β) (a η rate CL CE : ℝ) : Prop :=
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  let sc := S.s.val / 2
  let N := (d.T.scale : ℝ)
  let δ := coefficientRgMovingScale S.Cd S.cd β
  let cap (exc : Bool) :=
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      (∀ n (i : Fin (n+2)), (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        let m := uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ
          d.hT d.G d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
          d.receivingRadius i j.2
        if exc then (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) * m
        else m * ENNReal.ofReal (Real.exp (a * Real.sqrt (sc *
          (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2).getD 0))))
        ≤ ENNReal.ofReal (B n)) ∧
      (∑' n : ℕ, ENNReal.ofReal (S.ρ ^ (n+2) * sc ^ (((n+2 : ℕ) : ℝ)/2-2) *
        (if exc then Real.exp (-(η/2) * ((F.D.slice β).cstar * N))
         else Real.exp (-((a/2) * Real.sqrt (sc * (vacuumTreeSystole d.T/4))))) *
        (((n+2 : ℕ) : ℝ) * B n))) ≤
        ENNReal.ofReal ((if exc then CE else CL) * δ * Real.exp (-rate * Real.sqrt (N*sc)))
  cap false ∧ cap true

/-- The component-four profile at the reserves selected by the stopped binder. The rate and
budget are fixed before temperature; the degree budgets split the component budget, and the
profile may begin above a temperature-dependent receiver floor. -/
@[expose] noncomputable def S8SelectedOmissionProfileAtReserves
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (p : Pos) (lo : ℝ) (hlo : 0 < lo)
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (rate : Pos) (budget : ℝ≥0) : Prop :=
  ∃ CL CE : ℝ, 0 ≤ CL ∧ 0 ≤ CE ∧ CL + CE = (budget : ℝ) ∧
    ∀ᶠ β : ℝ in Filter.atTop, ∃ Nprofile : ℕ,
      ∀ Nseed : ℕ, max N Nprofile ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          s8SelectedOmissionProfileAt S Nseed β x
            (2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2))
            (Classical.choose hStopped.compensated) rate.val CL CE

/-- The selected profiles yield the component-four mass with their exact component budget. -/
theorem uvSectionS8NativeOmissionInputAfterFloor_of_profiles_at_fixed_budget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (Nsite : ℝ → ℕ)
    (ηsite Msite siteRate Bsite : ℝ) (rate : Pos) (a η CL CE : ℝ)
    (budget : ℝ≥0)
    (hρ : 0 < S.ρ) (hScaleOne : S.s.val / 2 ≤ 1) (hη : 0 < η) (ha : 0 ≤ a)
    (hκa : S.κ.val * Real.sqrt (48 * S.H.val ^ 2) ≤ a / 2)
    (hCL : 0 ≤ CL) (hCE : 0 ≤ CE) (hSum : CL + CE = (budget : ℝ))
    (hSite : ∀ᶠ β : ℝ in Filter.atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange,
      ∀ x : S8ReceiverTuple S (max N (Nsite β)) β,
        UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
          ηsite Msite siteRate Bsite)
    (hSelectedProfiles : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ x : S8ReceiverTuple S (max N (Nsite β)) β,
        s8SelectedOmissionProfileAt S (max N (Nsite β)) β x a η rate.val CL CE)
    (hLongGeometry : ∀ (β : ℝ) (x : S8ReceiverTuple S (max N (Nsite β)) β),
      (x.p.T.scale : ℝ) / (24 * S.H.val) ≤ vacuumTreeSystole x.p.T / 4)
    (hExceptionalScale : ∀ (β : ℝ) (x : S8ReceiverTuple S (max N (Nsite β)) β),
      (a / 2) ^ 2 * S.H.val /
        (4 * ((η / 2) * (F.D.slice β).cstar) ^ 2) ≤ (x.p.T.scale : ℝ))
    (hTwist : ∀ (β : ℝ) (x : S8ReceiverTuple S (max N (Nsite β)) β) w z,
      ‖x.p.G.flavorTwist
        (physicalNativeShellChart (movingNativeChart (S.P.O x.p.i x.p.y))) w z‖ = 1) :
    S8NativeOmissionInputAfterFloor S N rate budget := by
  classical
  let Data : ℝ → Type := fun β => S8ReceiverTuple S (max N (Nsite β)) β
  let datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F.D.slice β) S.P β :=
    fun β x => (s8DatumOfTuple S x).toPhysicalDatum
  have hLong : ∀ᶠ β : ℝ in Filter.atTop, ∀ x : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β x).T] S.κ.val S.ρ (S.s.val / 2)
        (datum β x).T.scale CL rate.val (coefficientRgMovingScale S.Cd S.cd β)
        (fun t k j => uvFieldPinAlternating (datum β x).G
          (physicalNativeShellChart (movingNativeChart (S.P.O (datum β x).i (datum β x).y)))
          (uvSectionS8JointMemberNativeOmissionLongWords (datum β x) t k) j) := by
    filter_upwards [hSelectedProfiles, hSite] with β hProfiles hSiteβ
    intro x
    let jd := s8DatumOfTuple S x
    let d := datum β x
    have hβ := x.p.hβ
    have hCapsProfile := hProfiles x
    simp only [s8SelectedOmissionProfileAt] at hCapsProfile
    rcases hCapsProfile with ⟨hLongCap, hExceptionalCap⟩
    rcases hLongCap with ⟨B, hB, hRows, hSeries⟩
    have hDelta : 0 ≤ coefficientRgMovingScale S.Cd S.cd β := by
      exact (mul_pos S.Cd.property (Real.exp_pos _)).le
    have hTShape : rgTorusShapeNorm d.T ≤ S.H.val := x.p.shape
    have hProfile : d = jd.toPhysicalDatum →
        UVSectionLongNativeChartCaps jd →
        UVSectionLongNativeSiteBudget jd ηsite Msite siteRate Bsite →
        UVSectionLongNativeSeedFloor (Nsite β) (max N (Nsite β)) →
        ∀ᶠ t : Window in 𝓕, ∀ n (i : Fin (n+2)),
          (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
            uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
              d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i) d.receivingRadius i j.2 *
              ENNReal.ofReal (Real.exp (a * Real.sqrt
                ((S.s.val / 2) * (uvSectionNativeOmissionLength
                  (F.D.slice β) d.hT 0 i j.2).getD 0)))) ≤ ENNReal.ofReal (B n) := by
      intro _ _ _ _
      exact Filter.Eventually.of_forall fun _t => by
        simpa only [Data, datum, d, Bool.false_eq_true, ite_false] using hRows
    have hLongMass := uvSectionS8JointMemberNativeOmissionLongInput_of_absoluteProfile
      jd d rfl (s8DatumOfTuple_longNativeChartCaps S x)
      ηsite Msite siteRate Bsite (hSiteβ x.p.hβ x) (le_max_right N (Nsite β))
      S.κ.val S.ρ S.H.val a S.κ.property.le hρ hScaleOne S.H.property hTShape ha hκa
      (hLongGeometry β x) (hTwist β x) B hB hProfile CL rate.val
      (coefficientRgMovingScale S.Cd S.cd β) hCL hDelta (by
        simpa only [Data, datum, d, Bool.false_eq_true, ite_false] using hSeries)
    simpa only [Data, datum] using hLongMass
  have hExceptional : ∀ᶠ β : ℝ in Filter.atTop, ∀ x : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β x).T] S.κ.val S.ρ (S.s.val / 2)
        (datum β x).T.scale CE rate.val (coefficientRgMovingScale S.Cd S.cd β)
        (fun t k j => uvFieldPinAlternating (datum β x).G
          (physicalNativeShellChart (movingNativeChart (S.P.O (datum β x).i (datum β x).y)))
          (uvSectionS8JointMemberNativeOmissionExceptionalWords (datum β x) t k) j) := by
    filter_upwards [hSelectedProfiles] with β hProfiles
    intro x
    let d := datum β x
    have hβ := x.p.hβ
    have hCapsProfile := hProfiles x
    simp only [s8SelectedOmissionProfileAt] at hCapsProfile
    rcases hCapsProfile with ⟨hLongCap, hExceptionalCap⟩
    rcases hExceptionalCap with ⟨B, hB, hRows, hSeries⟩
    have hDelta : 0 ≤ coefficientRgMovingScale S.Cd S.cd β := by
      exact (mul_pos S.Cd.property (Real.exp_pos _)).le
    have hTShape : rgTorusShapeNorm d.T ≤ S.H.val := x.p.shape
    have hShape : (F.D.slice β).shapeConstant ≤ S.H.val :=
      (F.D.shapeConstant_bound β x.p.hβ).trans S.shape
    have hProfile : ∀ᶠ t : Window in 𝓕, ∀ n (i : Fin (n+2)),
        (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
          (∏ l : Fin (j.1+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
            uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G d.frame
              (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i) d.receivingRadius i j.2) ≤
          ENNReal.ofReal (B n) := by
      exact Filter.Eventually.of_forall fun _t => by
        simpa only [Data, datum, d, ite_true, ite_false] using hRows
    have hExceptionalMass := uvSectionS8JointMemberNativeOmissionExceptionalInput_of_absoluteProfile
      d S.κ.val S.ρ S.H.val η a S.κ.property.le hρ hScaleOne S.H.property hShape hTShape hη ha hκa
      (sMax := 1) hScaleOne
      (by
        have hT : d.T = x.p.T := rfl
        rw [hT]
        simpa only [one_mul, mul_one] using hExceptionalScale β x)
      (hTwist β x) B hB hProfile CE rate.val S.Cd.val S.cd.val hCE hDelta (by
        simpa only [Data, datum, d, ite_true, ite_false] using hSeries)
    simpa only [Data, datum] using hExceptionalMass
  have hCombined :=
    uvSectionS8JointMemberNativeOmissionInput_of_componentCaps_and_eventualBallPatch
      S.P (fun β => F.D.slice β) Data datum S.κ.val S.ρ S.Cd.val S.cd.val rate.val CL CE hρ
      hLong hExceptional
      (Filter.Eventually.of_forall fun β x =>
        uvSectionS8WindowPatch_eventually_contains_ball (T := (datum β x).T))
      (fun β x t k j hk he =>
        uvSectionS8JointMemberNativeOmission_rowBridge (datum β x) (Classical.decPred _) t k j hk)
  have hRowsMass : ∀ᶠ β : ℝ in Filter.atTop, ∀ x : Data β,
      PhysicalT3UVSectionS8Mass Γ[(datum β x).T] S.κ.val S.ρ (S.s.val / 2)
        (datum β x).T.scale (budget : ℝ) rate.val (coefficientRgMovingScale S.Cd S.cd β)
        (uvSectionS8Component
          (uvSectionS8JointMemberRowsOfDatum (datum β x) (Classical.decPred _)) 4) := by
    simpa only [NativeOmissionInput, Input, uvSectionS8MassAt, hSum] using hCombined
  change ∀ᶠ β : ℝ in Filter.atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange,
    ∃ Nfloor : ℕ, ∀ x : S8ReceiverTuple S (max N Nfloor) β,
      PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ.val S.ρ (S.s.val / 2) x.p.T.scale
        (budget : ℝ) rate.val (coefficientRgMovingScale S.Cd S.cd β)
        (uvSectionS8Component (x.rows S) 4)
  filter_upwards [hRowsMass] with β hMass
  intro hβ
  refine ⟨Nsite β, ?_⟩
  intro x
  exact hMass x

/-- The reserve-specific profile producer discharges the component-four binder in the head. -/
theorem uvSectionS8NativeOmissionInputAfterFloor_of_profileAtReserves_and_binder
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (p : Pos) (lo : ℝ) (hlo : 0 < lo)
    (hGuards : S8SelectedReceiverGuards S p)
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (_hReceive : S8NativeSectionReceiver S N)
    (hSiteBudget : S8SelectedSiteBudgetWithStencil S p N lo hlo)
    (hSelected : ∃ (rate : Pos) (budget : ℝ≥0),
      S8SelectedOmissionProfileAtReserves S N p lo hlo hStopped rate budget) :
    ∃ (rate : Pos) (budget : ℝ≥0),
      S8NativeOmissionInputAfterFloor S N rate budget := by
  classical
  rcases hSelected with ⟨rate, budget, hSelected⟩
  rcases hSelected with ⟨CL, CE, hCL, hCE, hSum, hProfiles⟩
  let a := 2 * S.κ.val * Real.sqrt (48 * S.H.val ^ 2)
  let η := Classical.choose hStopped.compensated
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hScaleOne : S.s.val / 2 ≤ 1 := by
    have h := hGuards.scale_le_one
    linarith
  obtain ⟨Ci, Cg, hη, _hCi, _hCg, _hCompRate, _hRho, _hReserve, _hShell⟩ :=
    Classical.choose_spec hStopped.compensated
  have ha : 0 ≤ a := by dsimp [a]; positivity [S.κ.property, S.H.property]
  have hκa : S.κ.val * Real.sqrt (48 * S.H.val ^ 2) ≤ a / 2 := by
    have hEq : a / 2 = S.κ.val * Real.sqrt (48 * S.H.val ^ 2) := by
      dsimp [a]
      ring
    rw [hEq]
  have hSiteSource := hSiteBudget 0 0 (by norm_num) (by norm_num)
    (div_nonneg p.property.le (by norm_num))
  obtain ⟨Bsite, hBsite, hSiteEvent⟩ := hSiteSource
  let SiteFloor (β : ℝ) (n : ℕ) : Prop :=
    ∀ (hβ : β ∈ (F.D.slice β).betaRange) (Nseed : ℕ),
      max N n ≤ Nseed →
        UVSectionLongNativeSeedFloor n Nseed ∧
          ∀ x : S8ReceiverTuple S Nseed β,
            UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) 0 0 Bsite ∧
            UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) n lo (p.val / 16)
              S.H.property hlo (by positivity [p.property])
  have hBaseFloor : ∀ᶠ β : ℝ in Filter.atTop, ∃ n : ℕ, SiteFloor β n := by
    filter_upwards [hSiteEvent] with β hβevent
    by_cases hRange : ∃ hβ : β ∈ (F.D.slice β).betaRange, True
    · let hβ₀ : β ∈ (F.D.slice β).betaRange := Classical.choose hRange
      obtain ⟨n, hn⟩ := hβevent hβ₀
      refine ⟨n, ?_⟩
      intro hβ Nseed hSeed
      have hEq : hβ = hβ₀ := Subsingleton.elim _ _
      subst hβ
      exact hn Nseed hSeed
    · refine ⟨0, ?_⟩
      intro hβ
      exact hRange ⟨hβ, trivial⟩ |>.elim
  let Nbase : ℝ → ℕ := fun β =>
    if h : ∃ n : ℕ, SiteFloor β n then Classical.choose h else 0
  have hNbase : ∀ᶠ β : ℝ in Filter.atTop, SiteFloor β (Nbase β) := by
    filter_upwards [hBaseFloor] with β hFloor
    dsimp [Nbase]
    rw [dif_pos hFloor]
    exact Classical.choose_spec hFloor
  let ProfileFloor (β : ℝ) (n : ℕ) : Prop :=
    ∀ Nseed : ℕ, max N n ≤ Nseed → ∀ x : S8ReceiverTuple S Nseed β,
      s8SelectedOmissionProfileAt S Nseed β x a η rate.val CL CE
  have hProfileFloor : ∀ᶠ β : ℝ in Filter.atTop, ∃ n : ℕ, ProfileFloor β n := by
    simpa only [ProfileFloor, a, η] using hProfiles
  let Nprofile : ℝ → ℕ := fun β =>
    if h : ∃ n : ℕ, ProfileFloor β n then Classical.choose h else 0
  have hNprofile : ∀ᶠ β : ℝ in Filter.atTop, ProfileFloor β (Nprofile β) := by
    filter_upwards [hProfileFloor] with β hFloor
    dsimp [Nprofile]
    rw [dif_pos hFloor]
    exact Classical.choose_spec hFloor
  let Nscale : ℝ → ℕ := fun β =>
    ⌈(a / 2) ^ 2 * S.H.val /
      (4 * ((η / 2) * (F.D.slice β).cstar) ^ 2)⌉₊
  let Nsite : ℝ → ℕ := fun β => max (Nbase β) (max (Nprofile β) (Nscale β))
  have hSiteAtFloor : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
      ∀ x : S8ReceiverTuple S (max N (Nsite β)) β,
        UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) 0 0 Bsite := by
    filter_upwards [hNbase] with β hBase
    intro hβ x
    have hFloor : max N (Nbase β) ≤ max N (Nsite β) :=
      max_le_max le_rfl (le_max_left _ _)
    exact (hBase hβ (max N (Nsite β)) hFloor).2 x |>.1
  have hProfilesAtFloor : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ x : S8ReceiverTuple S (max N (Nsite β)) β,
        s8SelectedOmissionProfileAt S (max N (Nsite β)) β x a η rate.val CL CE := by
    filter_upwards [hNprofile] with β hProfile
    intro x
    have hFloor : max N (Nprofile β) ≤ max N (Nsite β) :=
      max_le_max le_rfl
        (le_trans (le_max_left _ _) (le_max_right _ _))
    exact hProfile (max N (Nsite β)) hFloor x
  have hLongGeometry : ∀ (β : ℝ) (x : S8ReceiverTuple S (max N (Nsite β)) β),
      (x.p.T.scale : ℝ) / (24 * S.H.val) ≤ vacuumTreeSystole x.p.T / 4 := by
    intro β x
    exact vacuumTreeSystole_quarter_ge (F.D.slice β) x.p.hT
      ((F.D.shapeConstant_bound β x.p.hβ).trans S.shape)
  have hExceptionalScale : ∀ (β : ℝ) (x : S8ReceiverTuple S (max N (Nsite β)) β),
      (a / 2) ^ 2 * S.H.val /
        (4 * ((η / 2) * (F.D.slice β).cstar) ^ 2) ≤ (x.p.T.scale : ℝ) := by
    intro β x
    have hNscale : Nscale β ≤ x.p.T.scale :=
      (le_max_right (Nprofile β) (Nscale β)).trans
        ((le_max_right (Nbase β) (max (Nprofile β) (Nscale β))).trans
          ((le_max_right N (Nsite β)).trans x.p.size))
    have hNat : (Nscale β : ℝ) ≤ (x.p.T.scale : ℝ) := by exact_mod_cast hNscale
    calc
      _ ≤ (Nscale β : ℝ) := by
        dsimp [Nscale]
        exact Nat.le_ceil
          ((a / 2) ^ 2 * S.H.val /
            (4 * ((η / 2) * (F.D.slice β).cstar) ^ 2))
      _ ≤ (x.p.T.scale : ℝ) := hNat
  have hTwist : ∀ (β : ℝ) (x : S8ReceiverTuple S (max N (Nsite β)) β) w z,
      ‖x.p.G.flavorTwist
        (physicalNativeShellChart (movingNativeChart (S.P.O x.p.i x.p.y))) w z‖ = 1 := by
    intro β x w z
    exact finiteVolumeBBFFlavorTwist_norm_eq_one
      (physicalNativeShellChart (movingNativeChart (S.P.O x.p.i x.p.y))).shell.p
      (physicalTorusBoundary x.p.G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
      w z
  have hSiteAtTuple : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
      ∀ x : S8ReceiverTuple S (max N (Nsite β)) β,
        UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) 0 0 Bsite :=
    hSiteAtFloor
  refine ⟨rate, budget, ?_⟩
  exact uvSectionS8NativeOmissionInputAfterFloor_of_profiles_at_fixed_budget
    S N Nsite (p.val / 16) 0 0 Bsite rate a η CL CE budget
    hρ hScaleOne hη ha hκa hCL hCE hSum hSiteAtTuple hProfilesAtFloor
    hLongGeometry hExceptionalScale hTwist

/-- The final S-8 endpoint with the omission premise stated at the binder's selected reserves. -/
theorem physicalT3_nativeZeroSource_of_s8SectionInputs_of_selectedOmissionProfilesAtReserves
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hCarrierMass : ∀ (S : S8Selection F W) (N : ℕ),
      ∃ (a : ℝ) (budget : ℝ≥0),
        a / (2 * Real.sqrt (24 * S.H.val)) =
          s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1 ∧
        ∀ᶠ β : ℝ in Filter.atTop,
          ∀ d : UVSectionS8JointMemberDatum F S.P β N S.H.val S.floorRate.val
            S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val
            S.amp.val S.cm.val,
          ∀ᶠ t in 𝓕,
            (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
              ENNReal.ofReal
                (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] S.κ.val S.ρ
                  (S.s.val / 2) j *
                  ‖uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j‖)) ≤
              ENNReal.ofReal ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
                Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val))) *
                  Real.sqrt (d.toPhysicalDatum.T.scale * (S.s.val / 2)))))
    (hSelectedProfiles : ∀ (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ)
      (hlo : 0 < lo) (hGuards : S8SelectedReceiverGuards S p)
      (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
      (hReceive : S8NativeSectionReceiver S N)
      (hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo),
      ∃ (rate : Pos) (budget : ℝ≥0),
        S8SelectedOmissionProfileAtReserves S N p lo hlo hStopped rate budget) :
    ∃ (S : S8Selection F W) (Nseed : ℕ) (C lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ),
      0 ≤ C ∧ 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g/2) (g^2/8) ∧
      0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in Filter.atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hβ ξ i y sites),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
      S8NativeMatchedAt hβ ξ i y sites hw C criticalHistoryExponent ∧
      S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀ := by
  refine physicalT3_nativeZeroSource_of_s8SectionInputs F hF W hL hP hBulk hBrouwer
    hPrinted ?_ ?_ ?_
  · intro S N β x
    exact uvSectionS8ShortFiniteFibreAccounting_holds
      (s8DatumOfTuple S x).toPhysicalDatum S.κ S.ρ
  · intro S p N lo hlo hGuards hStopped hReceive hSite
    exact uvSectionS8LongNativeInputAfterFloor_of_binder_and_allOrdersCarrierMass
      hL hP hCarrierMass S p N lo hlo hGuards hStopped hReceive hSite
  · intro S p N lo hlo hGuards hStopped hReceive hSite
    exact uvSectionS8NativeOmissionInputAfterFloor_of_profileAtReserves_and_binder
      S N p lo hlo hGuards hStopped hReceive hSite
      (hSelectedProfiles S p N lo hlo hGuards hStopped hReceive hSite)

end TiltedIsing.Impl.RG.Packet3

end
