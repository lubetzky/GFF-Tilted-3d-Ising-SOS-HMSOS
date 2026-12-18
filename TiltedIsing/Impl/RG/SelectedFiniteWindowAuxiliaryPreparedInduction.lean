-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRowsWithFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLocalLimit

/-! # Auxiliary prepared induction with a signed plane contact budget -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Under the running ratio guards and the strict plane contact budget,
the actual auxiliary successor renews its reserved rows, vacuum guard
and common word comparison. The period threshold is chosen after the
physical window and incoming depth. -/
theorem selectedAuxiliaryPrepared_succ_of_planeBudget_and_degreeFloor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) (ρmin : ℝ) :
    ∃ Γ κ₀ η : ℝ, ∃ θ : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ θ < ⊤ ∧
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ ρ →
        ∃ ρplus ε : ℝ, 2 * (Fintype.card SelectedPlaneLeg : ℝ) * ρ ≤ ρplus ∧ ρmin ≤ ρplus ∧ 0 < ε ∧
        ∀ (m : ℝ), 0 < m → m ≤ ε → ∀ (bPlane : ℝ≥0∞), bPlane < ⊤ →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (N j : ℕ)
          (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v v' : ∀ q : SectorWord 0, VM q.1 0),
          let D := packet7C3SelectedChart P i
          let w : Window := ⟨D,L,hL,N⟩
          let R := stagedScale j
          let cap := ENNReal.ofReal (m/2)
          let t := 2*(cap+cap)+bPlane
          let z := zAt w g j
          let ζ := 1+zAt w g (j+1)
          let V := finiteWindowOrdinaryAsPlaneWords v
          let atom (p : NativePositionLocalLabel 0) :=
            (∑' k, finiteWindowGroupedPlaneOrdinaryContact D z ζ j V p k) -
              finiteWindowKineticContacts (zAt w g (j+1)) 0 p
          let labels := nativePositionLocalWordLabels
          1 ≤ L → ‖z‖ < 1/4 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 → θ*(6*t) ≤ (2 : ℝ≥0∞)⁻¹ →
          StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
          (∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B,
            RowsAt w g κ ρplus j B hB cap cap (u B) ∧ scalarPart (ordinary w g j B) = 0) →
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
            (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
          nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) (κ+η) ρplus (R/2) (R/2) (labels.directions 0)
            (fun p => VectorMeasure.dirac 0 (atom p)) < cap →
          StagedOrdinaryGroupedPlaneStep D z ζ j V atom v' →
          (∀ q, q.1 = 0 → v' q = 0) →
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
            (stagedScale (j+1)) (stagedScale (j+1)) (fun q => selectedPlaneDirections ∘ q.2.1) v' ≤ bPlane →
          ∃ u' : ℝ → ∀ q : SectorWord 0, VM q.1 0,
            StagedOrdinaryAuxiliaryState w g κ ρ ρplus (j+1) t u' v' ∧
            ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, RowsAt w g κ ρplus (j+1) B hB cap cap (u' B) ∧
              StagedOrdinaryAuxiliaryStep w g B hB j (u B) (u' B) ∧
              scalarPart (step w B j z (ordinary w g j B)) ≠ 0 ∧
              scalarPart (ordinary w g (j+1) B) = 0 := by
  classical
  obtain ⟨Γ,κa,η,θ,hΓ,hκa,hη,hηcap,hθ,Hpretrim⟩ :=
    finiteWindowAuxiliaryPretrim_tendsto_and_planeMass_of_movingWords P ηmax hηmax
  obtain ⟨κb,hκb,Hrows⟩ := rowsAt_succ_with_stagedFibre_of_fixedBudget_and_contacts P
  refine ⟨Γ,min κa κb,η,θ,hΓ,lt_min hκa hκb,hη,hηcap,hθ,?_⟩
  intro κ ρ hκ hκcap hρ
  obtain ⟨ρplus,ε,_,hReserve,hε,Hsucc⟩ := Hrows κ (max ρmin (2 * (Fintype.card SelectedPlaneLeg : ℝ) * ρ))
    hκ (hκcap.trans (min_le_right ..))
  refine ⟨ρplus,ε,(le_max_right ..).trans hReserve,(le_max_left ..).trans hReserve,hε,?_⟩
  intro m hm hmε bPlane hbPlane i g L hL N j u v v' D w R cap t z ζ V atom labels
    hLarge hz hζ hDiv hSmall hState hIn hMass hStrict hPlaneStep hZero hPlaneNext
  have hκ' : κ < κ+η := by linarith
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hCap : cap < ⊤ := ENNReal.ofReal_lt_top
  have ht : t < ⊤ := by dsimp only [t,cap]; finiteness
  have ht₀ : t ≠ 0 := by
    have hc : 0 < cap := ENNReal.ofReal_pos.mpr (half_pos hm)
    have hle : cap ≤ t := by
      dsimp only [t]
      rw [two_mul]
      exact le_self_add.trans (le_self_add.trans le_self_add)
    exact (hc.trans_le hle).ne'
  obtain ⟨_,_,_,E,_,hE,hDom,hDiff⟩ := hState
  obtain ⟨hPretrim,hPlanePretrim⟩ := Hpretrim i g κ ρ L hL N j hκ.le
    (hκcap.trans (min_le_left ..)) hρ hz hζ hDiv t u v ht₀ ht hSmall ⟨E,hE,hDom,hDiff⟩ hMass
  let Side := {B : ℝ // 0 < B}
  let l : Filter Side := comap Subtype.val atTop
  let T (B : Side) := packet7InitialRadius D/2*B.val
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
  let trim (p : I) := (K p).trim
    (fun k => selectedPlaneDirections ∘ (p.2.1 k).2) (nativePositionSourceDegree_le 0)
  let tor (B : Side) (p : I) :=
    letI : Fact (0 < T B) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
    finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j B.val)
      (finiteWindowOrdinaryAsPlaneWords (u B.val)) p.2
  let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
    (nativePositionShellGeometryPAtRatio D j z) V p.2
  have hT (B : Side) : 0 < T B := mul_pos (packet7InitialRadius_half_pos D) B.property
  have hVal : Tendsto (fun B : Side => (B : ℝ)) l atTop := tendsto_comap
  have hScale : Tendsto T l atTop := hVal.const_mul_atTop (packet7InitialRadius_half_pos D)
  have hLocal := auxiliaryRestoredContactMass_tendsto_of_pretrimLimit l
    (fun p : I => (K p).degree) (fun p => (K p).degree_even) (fun p => (K p).degree_pos)
    (fun p => (K p).colors) dirs trim T hT R κ (κ+η) ρ ρplus (stagedScale_pos j)
    hκ hκ' hρpos ζ hζ tor plane (finiteWindowKineticContacts (zAt w g (j+1)) 0)
    hScale hPretrim hPlanePretrim
  have hLocalEventually := (tendsto_order.mp hLocal).2 cap hStrict
  let good (B : ℝ) (hB : 0 < B) (vNext : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
    RowsAt w g κ ρplus (j+1) B hB cap cap vNext ∧
      StagedOrdinaryAuxiliaryStep w g B hB j (u B) vNext ∧
      scalarPart (step w B j z (ordinary w g j B)) ≠ 0 ∧ scalarPart (ordinary w g (j+1) B) = 0
  have hExists : ∀ᶠ B : ℝ in atTop, ∃ vNext, ∃ hB : 0 < B, good B hB vNext := by
    have hSide := (hVal.const_mul_atTop (stagedScale_pos j)).eventually_ge_atTop (1 : ℝ)
    have hScaled := (hScale.const_mul_atTop (stagedScale_pos j)).eventually_gt_atTop (1 : ℝ)
    filter_upwards [hIn, eventually_comap.mp (hLocalEventually.and (hSide.and hScaled))]
      with B hInB hB
    obtain ⟨hPos,hInRows,hScalar⟩ := hInB
    obtain ⟨hLoc,hSideB,hScaledB⟩ := hB ⟨B,hPos⟩ rfl
    obtain ⟨⟨vNext,hRows,hFibre⟩,hVac,hScalarNext⟩ :=
      Hsucc m hm.le hmε i g L B hL hPos N j (u B) hLarge (hz.le.trans (by norm_num))
        hSideB hScaledB hDiv hInRows hScalar hLoc.le
    exact ⟨vNext,hPos,hRows,hFibre,hVac,hScalarNext⟩
  let u' (B : ℝ) := if h : ∃ vNext, ∃ hB : 0 < B, good B hB vNext then h.choose else 0
  have hOut : ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, good B hB (u' B) := by
    filter_upwards [hExists] with B hB
    simpa only [u', dite_eq_left hB] using hB.choose_spec
  refine ⟨u',?_,hOut⟩
  exact StagedOrdinaryAuxiliaryState.succ_of_groupedPretrim w g κ (κ+η) ρ ρplus
    hκ hκ' hρpos ((le_max_right ..).trans hReserve) j cap cap bPlane hCap hCap hbPlane u u' v v' hζ hPretrim hPlanePretrim
    (hOut.mono fun _ ⟨hB,hRows,hFibre,_,_⟩ => ⟨hB,hRows,hFibre⟩) hPlaneStep hZero hPlaneNext

/-- The same result with only the reserve required by the working weight. -/
theorem selectedAuxiliaryPrepared_succ_of_planeBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η : ℝ, ∃ θ : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ θ < ⊤ ∧
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ ρ →
        ∃ ρplus ε : ℝ, 2 * (Fintype.card SelectedPlaneLeg : ℝ) * ρ ≤ ρplus ∧ 0 < ε ∧
        ∀ (m : ℝ), 0 < m → m ≤ ε → ∀ (bPlane : ℝ≥0∞), bPlane < ⊤ →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (N j : ℕ)
          (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v v' : ∀ q : SectorWord 0, VM q.1 0),
          let D := packet7C3SelectedChart P i
          let w : Window := ⟨D,L,hL,N⟩
          let R := stagedScale j
          let cap := ENNReal.ofReal (m/2)
          let t := 2*(cap+cap)+bPlane
          let z := zAt w g j
          let ζ := 1+zAt w g (j+1)
          let V := finiteWindowOrdinaryAsPlaneWords v
          let atom (p : NativePositionLocalLabel 0) :=
            (∑' k, finiteWindowGroupedPlaneOrdinaryContact D z ζ j V p k) -
              finiteWindowKineticContacts (zAt w g (j+1)) 0 p
          let labels := nativePositionLocalWordLabels
          1 ≤ L → ‖z‖ < 1/4 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 → θ*(6*t) ≤ (2 : ℝ≥0∞)⁻¹ →
          StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
          (∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B,
            RowsAt w g κ ρplus j B hB cap cap (u B) ∧ scalarPart (ordinary w g j B) = 0) →
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
            (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
          nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) (κ+η) ρplus (R/2) (R/2) (labels.directions 0)
            (fun p => VectorMeasure.dirac 0 (atom p)) < cap →
          StagedOrdinaryGroupedPlaneStep D z ζ j V atom v' →
          (∀ q, q.1 = 0 → v' q = 0) →
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
            (stagedScale (j+1)) (stagedScale (j+1)) (fun q => selectedPlaneDirections ∘ q.2.1) v' ≤ bPlane →
          ∃ u' : ℝ → ∀ q : SectorWord 0, VM q.1 0,
            StagedOrdinaryAuxiliaryState w g κ ρ ρplus (j+1) t u' v' ∧
            ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, RowsAt w g κ ρplus (j+1) B hB cap cap (u' B) ∧
              StagedOrdinaryAuxiliaryStep w g B hB j (u B) (u' B) ∧
              scalarPart (step w B j z (ordinary w g j B)) ≠ 0 ∧
              scalarPart (ordinary w g (j+1) B) = 0 := by
  obtain ⟨Γ,κ₀,η,θ,hΓ,hκ,hη,hηmax',hθ,H⟩ :=
    selectedAuxiliaryPrepared_succ_of_planeBudget_and_degreeFloor P ηmax hηmax 0
  refine ⟨Γ,κ₀,η,θ,hΓ,hκ,hη,hηmax',hθ,?_⟩
  intro κ ρ hκ₁ hκ₂ hρ
  obtain ⟨ρplus,ε,hReserve,_,hε,H⟩ := H κ ρ hκ₁ hκ₂ hρ
  exact ⟨ρplus,ε,hReserve,hε,H⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
