-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyAtReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeFamilyTransfer
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeMass
import Mathlib.Tactic

/-! # Final S-8 assembly from family-level long-native inputs -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Pos" => {x : ℝ // 0 < x}
local notation "𝓕" => (SProd.sprod (Filter.atTop : Filter ℕ)
  (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

theorem uvSectionS8ReceiverLongNativeInput_of_physicalRowMassAfterFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (siteFloor : ℝ → ℕ)
    (a : ℝ) (budget : ℝ≥0)
    (hMass : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ x : S8ReceiverTuple S (max N (siteFloor β)) β, ∀ᶠ t in 𝓕,
        (∑' p : ℕ × FiniteVolumeJetIndex Γ[(s8DatumOfTuple S x).toPhysicalDatum.T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[(s8DatumOfTuple S x).toPhysicalDatum.T]
              S.κ.val S.ρ (S.s.val / 2) p.2 *
              ‖uvSectionS8PhysicalLongNativeRowAt
                (s8DatumOfTuple S x).toPhysicalDatum t p.1 p.2‖)) ≤
          ENNReal.ofReal ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
            Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val)) *
              Real.sqrt ((s8DatumOfTuple S x).toPhysicalDatum.T.scale * (S.s.val / 2)))))) :
    LongNativeInput S.P
      (fun β (x : S8ReceiverTuple S (max N (siteFloor β)) β) =>
        (s8DatumOfTuple S x).toPhysicalDatum.T)
      (fun β x => uvSectionS8PhysicalRowsOfDatum (s8DatumOfTuple S x).toPhysicalDatum)
      S.κ.val S.ρ S.Cd.val S.cd.val
      (a / (2 * Real.sqrt (24 * S.H.val))) (budget : ℝ) := by
  exact uvSectionS8LongNativeInput_of_uniform_carrierMass
    (P := S.P) (F := fun β => F.D.slice β)
    (Data := fun β => S8ReceiverTuple S (max N (siteFloor β)) β)
    (datum := fun β x => (s8DatumOfTuple S x).toPhysicalDatum)
    (κ := S.κ.val) (ρ := S.ρ) (Cd := S.Cd.val) (cd := S.cd.val)
    (a := a) (H := S.H.val) (budget := (budget : ℝ))
    (hρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) S.rho)
    (hCd := S.Cd.property.le) (hbudget := budget.property)
    (hMass := by
      filter_upwards [hMass] with β hβ
      intro d
      filter_upwards [hβ d] with t ht
      convert ht using 1
      all_goals
        first
        | rfl
        | (congr 1; congr 1; ring_nf))

/- The all-orders family mass on receivers above its site floor transfers to
component one of the after-floor input. -/
theorem uvSectionS8LongNativeInputAfterFloor_of_familyInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo) :
    ∃ budget : ℝ≥0,
      S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget := by
  obtain ⟨budget, _hBudget, hCarrier⟩ :=
    uvSectionS8AllOrdersCarrierMassAfterFloor_of_familyInputs S pressure N lo hlo C
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let Floor (β : ℝ) (n : ℕ) : Prop :=
    ∀ (_hβ : β ∈ (F.D.slice β).betaRange) (Nseed : ℕ), max N n ≤ Nseed →
      ∀ x : S8ReceiverTuple S Nseed β, ∀ t : Window,
        (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[(s8DatumOfTuple S x).T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[(s8DatumOfTuple S x).T]
              S.κ.val S.ρ (S.s.val / 2) j *
              ‖uvSectionS8AllOrdersCarrierAt
                (s8DatumOfTuple S x).toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
            Real.exp (-((a / (2 * Real.sqrt (24 * S.H.val))) *
              Real.sqrt ((s8DatumOfTuple S x).T.scale * (S.s.val / 2)))))
  have hFloorEvent : ∀ᶠ β : ℝ in Filter.atTop, ∃ n : ℕ, Floor β n := by
    filter_upwards [hCarrier] with β hβMass
    by_cases hRange : ∃ hβ : β ∈ (F.D.slice β).betaRange, True
    · let hβ₀ : β ∈ (F.D.slice β).betaRange := Classical.choose hRange
      obtain ⟨n, hn⟩ := hβMass hβ₀
      refine ⟨n, ?_⟩
      intro hβ Nseed hSeed x t
      have hEq : hβ = hβ₀ := Subsingleton.elim _ _
      subst hβ
      exact hn Nseed hSeed x t
    · refine ⟨0, ?_⟩
      intro hβ
      exact hRange ⟨hβ, trivial⟩ |>.elim
  let siteFloor : ℝ → ℕ := fun β =>
    if h : ∃ n : ℕ, Floor β n then Classical.choose h else 0
  have hSiteFloor : ∀ᶠ β : ℝ in Filter.atTop, Floor β (siteFloor β) := by
    filter_upwards [hFloorEvent] with β hFloor
    dsimp [siteFloor]
    rw [dif_pos hFloor]
    exact Classical.choose_spec hFloor
  let Data : ℝ → Type := fun β => S8ReceiverTuple S (max N (siteFloor β)) β
  let datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F.D.slice β) S.P β :=
    fun β x => (s8DatumOfTuple S x).toPhysicalDatum
  have hMass : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β, ∀ᶠ t in 𝓕,
      (∑' p : ℕ × FiniteVolumeJetIndex Γ[(datum β d).T],
        ENNReal.ofReal
          (finiteVolumeJetChartWeight Γ[(datum β d).T] S.κ.val S.ρ
            (S.s.val / 2) p.2 *
            ‖uvSectionS8PhysicalLongNativeRowAt (datum β d) t p.1 p.2‖)) ≤
        ENNReal.ofReal ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
          Real.exp (-((a / (2 * Real.sqrt (24 * S.H.val))) *
            Real.sqrt ((datum β d).T.scale * (S.s.val / 2))))) := by
    filter_upwards [hSiteFloor] with β hFloor
    intro d
    let x := d
    have hAll : ∀ t : Window,
        (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[(s8DatumOfTuple S x).T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[(s8DatumOfTuple S x).T]
              S.κ.val S.ρ (S.s.val / 2) j *
              ‖uvSectionS8AllOrdersCarrierAt
                (s8DatumOfTuple S x).toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
            Real.exp (-((a / (2 * Real.sqrt (24 * S.H.val))) *
              Real.sqrt ((s8DatumOfTuple S x).T.scale * (S.s.val / 2))))) :=
      hFloor x.p.hβ (max N (siteFloor β)) le_rfl x
    have hTphys : (s8DatumOfTuple S x).toPhysicalDatum.T =
        (s8DatumOfTuple S x).T := rfl
    have hAll' : ∀ t : Window,
        (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[(s8DatumOfTuple S x).toPhysicalDatum.T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[(s8DatumOfTuple S x).toPhysicalDatum.T]
              S.κ.val S.ρ (S.s.val / 2) j *
              ‖uvSectionS8AllOrdersCarrierAt
                (s8DatumOfTuple S x).toPhysicalDatum t k j‖)) ≤
          ENNReal.ofReal ((budget : ℝ) * coefficientRgMovingScale S.Cd.val S.cd.val β *
            Real.exp (-((a / (2 * Real.sqrt (24 * S.H.val))) *
              Real.sqrt ((s8DatumOfTuple S x).toPhysicalDatum.T.scale * (S.s.val / 2))))) := by
      cases hTphys
      exact hAll
    filter_upwards [Filter.Eventually.of_forall hAll'] with t ht
    rw [ENNReal.tsum_prod']
    simpa only [datum,
      uvSectionS8PhysicalLongNativeRowAt_eq_allOrdersCarrierAt] using ht
  have hPhysical := uvSectionS8ReceiverLongNativeInput_of_physicalRowMassAfterFloor
    S N siteFloor a budget (by simpa only [Data, datum] using hMass)
  have hRows : LongNativeInput S.P (fun β (x : Data β) => (datum β x).T)
      (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd
      (a / (2 * Real.sqrt (24 * S.H.val))) (budget : ℝ) := by
    dsimp only [LongNativeInput, Input, uvSectionS8MassAt] at hPhysical ⊢
    filter_upwards [hPhysical] with β hβ
    intro x I
    filter_upwards [hβ x I] with t ht
    simpa only [datum, S8ReceiverTuple.rows,
      uvSectionS8JointMemberComponent_one_eq_physicalComponent_one] using ht
  have hCap : S8LongNativeInputAfterFloor S N
      (a / (2 * Real.sqrt (24 * S.H.val))) (budget : ℝ) := by
    unfold S8LongNativeInputAfterFloor
    filter_upwards [hRows] with β hβ
    intro _hβ
    refine ⟨siteFloor β, ?_⟩
    intro x
    have hT : (datum β x).T = x.p.T := rfl
    cases hT
    exact hβ x
  have hRate : a / (2 * Real.sqrt (24 * S.H.val)) =
      s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1 := by
    dsimp [a, s8ComponentRate]
  exact ⟨budget, hRate ▸ hCap⟩

/- The S-8 endpoint keeps the prior reserve-profile contract and takes the 
family mass inputs as its sole long-native producer premise. -/
theorem physicalT3_nativeZeroSource_of_s8SectionInputs_of_familyMassInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hCarrierMass : ∀ (S : S8Selection F W) (pressure : Pos) (N : ℕ)
      (lo : ℝ) (hlo : 0 < lo),
      UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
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
  · intro S p N lo hlo _hGuards _hStopped _hReceive _hSite
    exact uvSectionS8LongNativeInputAfterFloor_of_familyInputs S p N lo hlo
      (hCarrierMass S p N lo hlo)
  · intro S p N lo hlo hGuards hStopped hReceive hSite
    exact uvSectionS8NativeOmissionInputAfterFloor_of_profileAtReserves_and_binder
      S N p lo hlo hGuards hStopped hReceive hSite
      (hSelectedProfiles S p N lo hlo hGuards hStopped hReceive hSite)

end TiltedIsing.Impl.RG.Packet3
