-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedJointSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedQuartic
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedMeshLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedGroupedNeutrality
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.Reference.SmallDiscCarry

/-! # The first joint receiving state on the compensated seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The first actual auxiliary rows and both grouped plane successors
enter the same depth-one invariant. The auxiliary seed and transfer
fibres are retained for its use on the physical trajectory. -/
theorem selectedStagedJointRows_first_of_groupedSteps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    :
    ∃ κPlane > (0 : ℝ), ∀ ηmax : ℝ, 0 < ηmax →
    ∃ Γ κWork ε η ρmin : ℝ, ∃ T : ℝ≥0∞,
      1 ≤ Γ ∧ 0 < κWork ∧ 0 < ε ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < ρmin ∧ T < ⊤ ∧
      ∀ κ κ' ρ ρplus : ℝ, 0 < κ → κ ≤ κWork → κ+η ≤ κ' → κ' ≤ κPlane →
        4*planeRhoFloor support ≤ ρ → 16*Real.sqrt Γ ≤ ρ → ρmin ≤ ρplus →
        2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ ≤ ρplus → ρ ≤ ρplus →
      ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g
        let ζ := 1+z 1
        ∀ (cap x : ℝ≥0∞) (q : ℕ → ℂ) (v v' pure' : ∀ p : SectorWord 0, VM p.1 0),
          let U := finiteWindowOrdinaryAsPlaneWords v
          let pure := stagedOrdinaryPrescribedSeed w.D (q 0)
          let V := finiteWindowOrdinaryAsPlaneWords pure
          let atom (lab : NativePositionLocalLabel 0) :=
            (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (z 0) ζ 0 U lab p) -
              finiteWindowKineticContacts (z 1) 0 lab
          let mass (k : ℕ) := nativeJetPlaneFamilyMass (m := 0) (fun p : SectorWord 0 => p.1) κ' ρ
            (stagedScale k) (stagedScale k) (fun p => selectedPlaneDirections ∘ p.2.1)
          ENNReal.ofReal (C*|g|) ≤ cap → cap < ⊤ → x < ⊤ → T*(6*(2*(cap+cap)+x)) ≤ 1/2 →
          ‖q 0‖ ≤ ε → (∀ k ≤ 1, ‖z k‖ ≤ 1/201) →
          FiniteWindowCompensatedPlaneSeedFibres w g v →
          (∀ p, p.1 = 0 → v p = 0) → mass 0 v ≤ x → mass 0 pure ≤ x →
          StagedOrdinaryGroupedPlaneStep w.D (z 0) ζ 0 U atom v' →
          StagedOrdinaryGroupedPlaneStep w.D (z 0) ζ 0 V atom pure' →
          atom = nativePositionPrescribedQuarticContacts w.D (q 1) 0 →
          (∀ p, p.1 = 0 → v' p = 0 ∧ pure' p = 0) → mass 1 v' ≤ x → mass 1 pure' ≤ x →
          (∀ p, ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
            v' p = VectorMeasure.dirac 0 (v' p univ) ∧ v' p = pure' p) →
          ∃ u u' : ℝ → ∀ p : SectorWord 0, VM p.1 0,
            StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus 1 cap x q v' pure' u' ∧
            ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, FiniteWindowCompensatedSeedFibres w g B hB (u B) ∧
              StagedOrdinaryAuxiliaryStep w g B hB 0 (u B) (u' B) ∧
              scalarPart (step w B 0 (z 0) (ordinary w g 0 B)) ≠ 0 := by
  obtain ⟨ΓP,κP,ε,tP,hΓP,hκP,hε,htP,HP⟩ := selectedStagedPureData_succ_of_guardedPrefix P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  let κPlane := min κP κN
  refine ⟨κPlane,lt_min hκP hκN,?_⟩
  intro ηmax hηmax
  obtain ⟨ΓA,κA,η,ρmin,tA,hΓA,hκA,hη,hηcap,hρmin,htA,HA⟩ :=
    selectedAuxiliaryPrepared_first_of_groupedPlaneStep P D₀ ηmax hηmax
  let Γ := max ΓA ΓP
  refine ⟨Γ,κA,ε,η,ρmin,max tA tP,hΓA.trans (le_max_left ..),hκA,
    hε,hη,hηcap,hρmin,max_lt_iff.mpr ⟨htA,htP⟩,?_⟩
  intro κ κ' ρ ρplus hκ hκA' hκκ' hκ' hρFloor hρ hρmin' hReserve hρplus
  have hWeight (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hκle : κ ≤ κ' := (le_add_of_nonneg_right hη.le).trans hκκ'
  have hκpos := hκ.trans_le hκle
  have hρpos := (mul_pos (by norm_num : 0 < (16 : ℝ))
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓA))).trans_le (hWeight ΓA (le_max_left ..))
  obtain ⟨C,d,hC,hd,HA⟩ := HA κ ρ ρplus hκ hκA'
    (hWeight ΓA (le_max_left ..)) hρmin' hReserve hρplus
  refine ⟨C,d,hC,hd,?_⟩
  intro i g hg hg'
  filter_upwards [HA i g hg hg'] with L hL
  intro hLpos
  filter_upwards [hL hLpos] with M H
  intro w z ζ cap x q v v' pure' U pure V atom mass hCap hCapFin hx hSmall hq hz hSeed hZero
    hvMass hpMass hv hp hA hZero' hvMass' hpMass' hAtom
  have hz₀ : ‖z 0‖ < 1/4 := (hz 0 (by decide)).trans_lt (by norm_num)
  have hz₁ := hz 1 le_rfl
  have hζ : ζ ≠ 0 := by
    intro h
    have he : z 1 = -1 := eq_neg_of_add_eq_zero_right h
    rw [he,norm_neg,norm_one] at hz₁
    norm_num at hz₁
  have hDiv : ‖ζ⁻¹‖ ≤ 201/200 :=
    norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz₁)
  let massAt (κ'' : ℝ) (k : ℕ) := nativeJetPlaneFamilyMass (m := 0) (fun p : SectorWord 0 => p.1) κ'' ρ
    (stagedScale k) (stagedScale k) (fun p => selectedPlaneDirections ∘ p.2.1)
  have hDown (κ'' : ℝ) (hle : κ'' ≤ κ') (k : ℕ) (r : ∀ p : SectorWord 0, VM p.1 0)
      (hz : ∀ p, p.1 = 0 → r p = 0) (hm : mass k r ≤ x) : massAt κ'' k r ≤ x := by
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans hm
    by_cases hp : p.1 = 0
    · simp [hz p hp]
    · have : Nonempty (Fin p.1 ⊕ Fin 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hp⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun y =>
        referencePlanar_steinerWeight_mono_parameter κ' κ'' hle (stagedScale k • y))
  have hSmallA : tA*(6*(2*(cap+cap)+x)) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← one_div]
    exact (mul_le_mul' (le_max_left ..) le_rfl).trans hSmall
  obtain ⟨u,u',hAux,hRows⟩ := H cap x v v' hCap hCapFin hx
    hSmallA hz₀ hζ hDiv hSeed hZero
    (hDown _ hκκ' 0 v hZero hvMass) hv (fun p hp => (hZero' p hp).1)
    (hDown κ hκle 1 v' (fun p hp => (hZero' p hp).1) hvMass')
  have hScale : stagedScale 0 = 1 := by simp [stagedScale]
  have hFloor : planeRhoFloor support ≤ ρ := by linarith [planeRhoFloor_pos support]
  have hData := stagedOrdinaryPrescribedSeed_pureData w.D q z κ' ρ hκpos.le hρpos
    (planeSlotConst_selected_sq_le P i hFloor) (by simpa only [mass,hScale] using hpMass.trans_lt hx)
  have hx6 : x ≤ 6*(2*(cap+cap)+x) := (show x ≤ 2*(cap+cap)+x from le_add_self).trans (by
    calc
      _ = 1*(2*(cap+cap)+x) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by norm_num) le_rfl)
  have hPure := HP i g L hLpos M 0 q pure pure' κ' ρ x
    (fun k hk => (show k = 0 by omega) ▸ hq) hz hκpos
    (hκ'.trans (min_le_left ..)) hρFloor
    (hWeight ΓP (le_max_right ..)) hx ((mul_le_mul' (le_max_right ..) hx6).trans hSmall) hpMass
    (fun h => (Nat.lt_irrefl 0 h).elim) hData (hA ▸ hp) (hpMass'.trans_lt hx)
  have hCharge := finiteWindowCompensatedPlaneSeedFibres_neutral w g v hSeed
  obtain ⟨hWords,_⟩ := ordinaryPlaneWordMass_activity_le κ' ρ hρpos 0 v x hx hvMass
  have hNeutral := HN i g L hLpos M 0 κ' hκpos.le
    (hκ'.trans (min_le_right ..)) U hz₀.le
    (fun p => hCharge ⟨p.1.val,p.2,Fin.elim0⟩) (fun p => hWords ⟨p.1.val,0,p.2,Fin.elim0⟩)
  have hNeutral' := stagedOrdinaryGroupedPlaneStep_neutral_of_cutNeutrality w g 0 U v' hNeutral hv
  exact ⟨u,u',⟨hAux,hRows.mono (fun _ ⟨hB,_,hR,_,_,hZ⟩ => ⟨hB,hR,hZ⟩),
    hZero',hvMass',hpMass',hAtom,hNeutral',hPure⟩,
    hRows.mono fun _ ⟨hB,hF,_,hS,hV,_⟩ => ⟨hB,hF,hS,hV⟩⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
