-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPureRenewal
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedGroupedNeutrality
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSizeStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractionReserve
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
import TiltedIsing.Impl.Reference.SmallDiscCarry

/-! # The paired positive-depth grouped plane successor -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A verified restored contact price renews the two receiving tables
with the same mass cap and contracts their signed difference. The pure
table retains its canonical symbol and the actual table its charge. -/
theorem selectedStagedPlanePair_succ_of_atomPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ ε : ℝ, ∃ T : ℝ≥0∞, 0 < κ₀ ∧ 0 < ε ∧ T < ⊤ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ρ₀ a : ℝ, 0 < ρ₀ ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L)
      (M j : ℕ) (q : ℕ → ℂ) (v pure : ∀ p : SectorWord 0, VM p.1 0) (ρ : ℝ) (x : ℝ≥0∞),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g
      let ζ := 1+z (j+1)
      let U := finiteWindowOrdinaryAsPlaneWords v
      let V := finiteWindowOrdinaryAsPlaneWords pure
      let atom (lab : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (z j) ζ j U lab p) -
          finiteWindowKineticContacts (z (j+1)) 0 lab
      let mass (k : ℕ) := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
        (stagedScale k) (stagedScale k) (fun p => selectedPlaneDirections ∘ p.2.1)
      let relevant (p : SectorWord 0) :=
        ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1)
      let σ := ENNReal.ofReal ((2 : ℝ)^(-(3/4 : ℝ)))
      let weight (l : NativePositionLocalLabel 0) := ENNReal.ofReal
        (nativeJetContactWeight 0 ρ (stagedScale j/2) (nativePositionLocalWordLabels.directions 0 l))
      0 < j → ρ₀ ≤ ρ → x ≤ ENNReal.ofReal a → T*x ≤ 1/2 →
      (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
      mass j v ≤ x → mass j pure ≤ x →
      (∀ p, relevant p → v p = VectorMeasure.dirac 0 (v p univ) ∧ v p = pure p) →
      (∀ p : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ p.2.1) ∨ v p = 0) →
      StagedOrdinaryPurePlaneData w.D q z j pure →
      atom = nativePositionPrescribedQuarticContacts w.D (q (j+1)) 0 →
      (∑ l, weight l * ‖atom l‖ₑ) ≤ (1-σ)*x →
      ∃ v' pure' : ∀ p : SectorWord 0, VM p.1 0,
        StagedOrdinaryGroupedPlaneStep w.D (z j) ζ j U atom v' ∧
        StagedOrdinaryGroupedPlaneStep w.D (z j) ζ j V atom pure' ∧
        (∀ p, p.1 = 0 → v' p = 0 ∧ pure' p = 0) ∧
        mass (j+1) v' ≤ x ∧ mass (j+1) pure' ≤ x ∧
        mass (j+1) (v'-pure') ≤ σ * mass j (v-pure) ∧
        (∀ p, relevant p → v' p = VectorMeasure.dirac 0 (v' p univ) ∧ v' p = pure' p) ∧
        (∀ p : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ p.2.1) ∨ v' p = 0) ∧
        StagedOrdinaryPurePlaneData w.D q z (j+1) pure' := by
  obtain ⟨κS,hκS,HS⟩ := selectedStagedPlaneSuccessor_of_smallMass_and_atomPrice P
  obtain ⟨κD,hκD,HD⟩ := selectedStagedPlaneStep_differenceMass_contracts P
  obtain ⟨Γ,κP,ε,T,hΓ,hκP,hε,hT,HP⟩ := selectedStagedPureData_succ_of_guardedPrefix P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  let κ₀ := min κS (min κD (min κP κN))
  refine ⟨κ₀,ε,T,lt_min hκS (lt_min hκD (lt_min hκP hκN)),hε,hT,?_⟩
  intro κ hκ hκ₀
  obtain ⟨ρS,aS,hρS,haS,HS⟩ := HS κ hκ (hκ₀.trans (min_le_left ..))
  obtain ⟨ρD,aD,hρD,haD,HD⟩ := HD κ hκ (hκ₀.trans ((min_le_right ..).trans (min_le_left ..)))
  let ρ₀ := max ρS (max ρD (max (4*planeRhoFloor support) (16*Real.sqrt Γ)))
  let a := min aS aD
  refine ⟨ρ₀,a,hρS.trans_le (le_max_left ..),lt_min haS haD,?_⟩
  intro i g L hL M j q v pure ρ x w z ζ U V atom mass relevant σ weight
    hj hρ hx hSmall hq hz hv hPure hAtoms hCharge hData hAtomPrice hPrice
  have hxS := hx.trans (ENNReal.ofReal_le_ofReal (show a ≤ aS from min_le_left ..))
  have hxD := hx.trans (ENNReal.ofReal_le_ofReal (show a ≤ aD from min_le_right ..))
  have hxFin := hx.trans_lt ENNReal.ofReal_lt_top
  have hρpos := hρS.trans_le ((le_max_left ..).trans hρ)
  have hzj := (hz j (Nat.le_succ _)).trans_lt (by norm_num : (1/201 : ℝ) < 1/4)
  have hznext := hz (j+1) le_rfl
  have hζ : ζ ≠ 0 := by
    intro h
    have he : z (j+1) = -1 := eq_neg_of_add_eq_zero_right h
    rw [he,norm_neg,norm_one] at hznext
    norm_num at hznext
  have hDiv : ‖ζ⁻¹‖ ≤ 201/200 :=
    norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hznext)
  have hA (p : SectorWord 0) (h : relevant p) : ∃ c, v p = VectorMeasure.dirac 0 c :=
    ⟨_,(hAtoms p h).1⟩
  have hB (p : SectorWord 0) (h : relevant p) : ∃ c, pure p = VectorMeasure.dirac 0 c :=
    ⟨_,(hAtoms p h).2.symm.trans (hAtoms p h).1⟩
  obtain ⟨v',hvStep,hvZero,hvMass,hvAtom⟩ := HS i (z j) (z (j+1)) j ρ v atom x hj
    ((le_max_left ..).trans hρ) hzj hζ hDiv hxS hv hA hPrice
  obtain ⟨p',hpStep,hpZero,hpMass,_⟩ := HS i (z j) (z (j+1)) j ρ pure atom x hj
    ((le_max_left ..).trans hρ) hzj hζ hDiv hxS hPure hB hPrice
  have hDifference := HD i j (z j) ζ ρ x v pure v' p' atom hzj.le hDiv
    ((le_max_left ..).trans ((le_max_right ..).trans hρ)) hxD hv hPure
    (fun p hp => (hAtoms p hp).2) hvStep hpStep
  have hSame := StagedOrdinaryGroupedPlaneStep.relevant_eq_of_commonAtoms w.D (z j) ζ j U V atom
    v' p' hvStep hpStep
  obtain ⟨hWords,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρpos j v x hxFin hv
  have hNeutral := HN i g L hL M j κ hκ.le
    (hκ₀.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    U hzj.le (fun p => hCharge ⟨p.1.val,p.2,Fin.elim0⟩)
    (fun p => hWords ⟨p.1.val,0,p.2,Fin.elim0⟩)
  have hCharge' := stagedOrdinaryGroupedPlaneStep_neutral_of_cutNeutrality w g j U v' hNeutral hvStep
  have hpStep' : StagedOrdinaryGroupedPlaneStep w.D (z j) ζ j V
      (nativePositionPrescribedQuarticContacts w.D (q (j+1)) 0) p' := hAtomPrice ▸ hpStep
  have hData' := HP i g L hL M j q pure p' κ ρ x hq hz hκ
    (hκ₀.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hρ)))
    ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hρ)))
    hxFin hSmall hPure (fun _ => hB) hData hpStep' (hpMass.trans_lt hxFin)
  exact ⟨v',p',hvStep,hpStep,fun p hp => ⟨hvZero p hp,hpZero p hp⟩,hvMass,hpMass,
    hDifference,fun p hp => ⟨hvAtom p hp,hSame p hp⟩,hCharge',hData'⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
