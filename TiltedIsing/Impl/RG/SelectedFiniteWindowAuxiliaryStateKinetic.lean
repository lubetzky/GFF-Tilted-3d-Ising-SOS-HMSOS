-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrence
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtVacuum
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtRawPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingKineticEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowPricedRatioJoin
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput

/-! # Kinetic read and outgoing ratio from the reserved auxiliary state -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The common auxiliary word envelope supplies the absolute kinetic
price on one cap before depth and evaluation period are chosen. Its
signed limit determines the outgoing ratio and cancels the canonical
plane kinetic atom in receiving units. -/
theorem selectedAuxiliaryState_kineticStep_and_cutLimits_of_smallMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ ε > (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g ρ ρplus L : ℝ)
        (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞)
        (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let V := finiteWindowOrdinaryAsPlaneWords v
        let z := zAt w g j
        let z' := zAt w g (j+1)
        let R := stagedScale j
        let lab := nativePositionKineticLabel true 1
        16*Real.sqrt Γ ≤ ρ → ρ ≤ ρplus → t ≤ ENNReal.ofReal ε → ‖z‖ < 1/4 →
        StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
        (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) →
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
        VacLog w g j ∧
          Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B))
            atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D z j V p)) ∧
          ‖z'‖ ≤ 1/201 ∧ ‖(1+z')⁻¹‖ ≤ 201/200 ∧
          ((∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j V lab p) -
            finiteWindowKineticContacts z' 0 lab = 0) ∧
          P267Step w g j ∧
          ∀ p, Tendsto (fun B : ℝ => if hB : 0 < B then
            finiteWindowGroupedKineticTerm ⟨w.D,B,hB,w.M⟩ z j (finiteWindowOrdinaryAsPlaneWords (u B)) p
            else 0) atTop (𝓝 (finiteWindowGroupedKineticPlaneRead w.D z j V p)) := by
  classical
  obtain ⟨B₀,ΓK,κK,C,hB₀,hΓK,hκK,hC,HK⟩ :=
    finiteWindowGroupedKineticEnvelope_of_preStop_wordPrice P
  obtain ⟨ΓV,θV,hΓV,hθV,HV⟩ := rowsAt_vacuumLog_of_small_mass P
  obtain ⟨κL,hκL,HL⟩ := selected_auxiliaryKineticCuts_tendsto_canonicalPlaneContact_of_movingWords P
  let Γ := max ΓK ΓV
  refine ⟨Γ,min κK κL,hΓK.trans (le_max_left ..),lt_min hκK hκL,?_⟩
  intro κ hκ hκ₀
  let θ := 2*(B₀/ΓK)
  let K := (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
    ENNReal.ofReal (((1 : ℝ)^2)⁻¹)
  let F := K*(1+C)
  have hF : F < ⊤ := by dsimp only [F,K]; finiteness
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  let D := 1 + 4*θ + 4*θV + 201*F.toReal
  have hD : 0 < D := by dsimp only [D]; positivity
  let ε := D⁻¹
  have hε : 0 < ε := inv_pos.mpr hD
  have hεK : θ*(2*ε) ≤ 1/2 := by
    rw [← mul_assoc, show ε = 1/D from (one_div D).symm, mul_one_div, div_le_iff₀ hD]
    dsimp only [D]
    linarith [ENNReal.toReal_nonneg (a := F)]
  have hεV : θV*(2*ε) ≤ 1/2 := by
    rw [← mul_assoc, show ε = 1/D from (one_div D).symm, mul_one_div, div_le_iff₀ hD]
    dsimp only [D]
    linarith [ENNReal.toReal_nonneg (a := F)]
  have hεF : F.toReal*ε ≤ 1/201 := by
    rw [show ε = 1/D from (one_div D).symm, mul_one_div, div_le_iff₀ hD]
    dsimp only [D]
    linarith [ENNReal.toReal_nonneg (a := F)]
  refine ⟨ε,hε,?_⟩
  intro i g ρ ρplus L hL M j t u v w V z z' R lab hρ hρplus htε hz hState hScalar hPlane
  let wD := packet7C3SelectedChart P i
  have hρK : 16*Real.sqrt ΓK ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ..)) (by norm_num)).trans hρ
  have hρV : 16*Real.sqrt ΓV ≤ ρplus :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ΓK ΓV)) (by norm_num)).trans hρ).trans hρplus
  have hRoot : 1 ≤ Real.sqrt ΓK := by simpa using Real.sqrt_le_sqrt hΓK
  have hρpos : 0 < ρ := by linarith
  have hρplusPos := hρpos.trans_le hρplus
  have hGram : ΓK ≤ (ρ/2)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓK)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have ht : t < ⊤ := htε.trans_lt ENNReal.ofReal_lt_top
  have htt : t+t < ⊤ := ENNReal.add_lt_top.mpr ⟨ht,ht⟩
  have hHalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
  have hSmall (c : ℝ) (hc : 0 ≤ c) (hs : c*(2*ε) ≤ 1/2) :
      ENNReal.ofReal c * (2*t) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl htε)).trans ?_
    rw [hHalf,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal hs
  obtain ⟨_,_,hRows,E,hE,hAct,hDom,hDiff⟩ := hState
  let x := ∑' p, envelopeActivity ρ 1 j E p
  have hSmallF : K*((1+C)*x) ≤ ENNReal.ofReal (1/201) := by
    rw [← mul_assoc]
    change F*x ≤ _
    refine (mul_le_mul' le_rfl (hAct.trans htε)).trans ?_
    rw [← ENNReal.ofReal_toReal hF.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hεF
  obtain ⟨e,he,hPrice⟩ := HK i j κ 1 ρ E hκ (hκ₀.trans (min_le_left ..)) one_pos hρpos
    (by linarith) hGram (by linarith) hE
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hAct)).trans (hSmall θ hθ hεK)) hSmallF
  have heFin := he.trans_lt ENNReal.ofReal_lt_top
  let u' (B : ℝ) := if (∃ hB : 0 < B, RowsAt w g κ ρplus j B hB t t (u B)) then u B else 0
  have hu' : ∀ᶠ B : ℝ in atTop, u' B = u B :=
    hRows.mono fun _ h => if_pos h
  have hRows' : ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, RowsAt w g κ ρplus j B hB t t (u' B) := by
    filter_upwards [hRows,hu'] with B hRowsB hEq
    simpa only [hEq] using hRowsB
  let Side := {B : ℝ // 0 < B}
  let l : Filter Side := comap Subtype.val atTop
  have hDom' : ∀ᶠ B : Side in l, ∀ p, WordMassAt w κ j B.val B.property (u' B.val) p ≤ E p ∧
      WordMassAt w κ j B.val B.property v p ≤ E p := by
    filter_upwards [hDom,hu'.comap Subtype.val] with B hB hEq
    change u' B.val = u B.val at hEq
    rw [hEq]
    exact hB
  have hDiff' (p : PlaneInputIndex) : Tendsto
      (fun B : Side => WordMassAt w κ j B.val B.property (u' B.val-v) p) l (𝓝 0) :=
    (hDiff p).congr' ((hu'.comap Subtype.val).mono fun B h => by
      change u' B.val = u B.val at h
      change WordMassAt w κ j B.val B.property (u B.val-v) p =
        WordMassAt w κ j B.val B.property (u' B.val-v) p
      rw [h])
  have hFin (B : ℝ) (p : SelectedScalarInputWord) :
      IsFiniteMeasure (u' B ⟨p.1.val,p.2,Fin.elim0⟩).variation := by
    by_cases h : ∃ hB : 0 < B, RowsAt w g κ ρplus j B hB t t (u B)
    · rw [show u' B = u B from if_pos h]
      obtain ⟨hB,hRow⟩ := h
      let T := packet7InitialRadius w.D/2*B
      let : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j)
        (mul_pos (packet7InitialRadius_half_pos w.D) hB)⟩
      let : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le (R • y)).trans_lt
        ((rowsAt_wordMass_activity_le w g κ ρplus B hρplusPos hB j t t htt (u B) hRow).1
          ⟨p.1.val,0,p.2,Fin.elim0⟩)
    · simp only [u',ite_eq_right h,Pi.zero_apply,VectorMeasure.variation_zero]
      infer_instance
  let read (B : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    if hB : 0 < B then finiteWindowGroupedKineticTerm ⟨w.D,B,hB,w.M⟩ z j
      (finiteWindowOrdinaryAsPlaneWords (u' B)) p else 0
  have hReadPrice : ∀ᶠ B : ℝ in atTop, ∀ p, ‖read B p‖ₑ ≤ e p := by
    filter_upwards [eventually_comap.mp hDom',packet8_fixedShell_eventually_lt_jointStop wD j,hRows']
      with B hDom hStop hRowsB
    obtain ⟨hB,_⟩ := hRowsB
    simp only [read,dite_eq_left hB]
    exact hPrice B hB M z (finiteWindowOrdinaryAsPlaneWords (u' B)) (hStop hB M)
      (hz.le.trans (by norm_num)) (fun p _ _ _ => (hDom ⟨B,hB⟩ rfl p).1)
  obtain ⟨hPlaneWord,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρpos j v t ht hPlane
  have hLim : ∀ p, Tendsto (fun B => read B p) atTop (𝓝 (finiteWindowGroupedKineticPlaneRead w.D z j V p)) :=
    HL i g L hL M j κ hκ (hκ₀.trans (min_le_right ..)) hz
      (fun B => finiteWindowOrdinaryAsPlaneWords (u' B)) V (fun p => E ⟨p.1.val,0,p.2,Fin.elim0⟩)
      (fun p => hE _) hFin (fun p => hPlaneWord ⟨p.1.val,0,p.2,Fin.elim0⟩)
      (hDom'.mono fun _ h p => h ⟨p.1.val,0,p.2,Fin.elim0⟩)
      (fun p => hDiff' ⟨p.1.val,0,p.2,Fin.elim0⟩)
  have hVac : VacLog w g j := by
    filter_upwards [hRows',hScalar,eventually_ge_atTop ((2 : ℝ)^j)] with B hRowsB hScalarB hSize
    obtain ⟨hB,hRowsB⟩ := hRowsB
    have hSide : 1 ≤ ((2 : ℝ)^j)⁻¹*B := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact hSize
    have hSmallV : ENNReal.ofReal θV*(t+t) ≤ (2 : ℝ≥0∞)⁻¹ := by
      rw [← two_mul]
      exact hSmall θV hθV.le hεV
    exact (HV i g κ ρplus L B hL hB M j t t (u' B) hκ.le hρV hSide
      (hz.le.trans (by norm_num)) htt hSmallV hRowsB hScalarB).1
  have hRead : ∀ᶠ B : ℝ in atTop, HasSum (read B)
      (nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B)) := by
    filter_upwards [hRows',hScalar,hVac,hReadPrice,
      eventually_ge_atTop ((2 * Real.pi / packet7InitialRadius w.D) * 2^j)] with B hRowsB hScalarB hVacB hPrice hSize
    obtain ⟨hB,hRowsB⟩ := hRowsB
    simp only [read,dite_eq_left hB] at hPrice ⊢
    exact rowsAt_auxiliaryKinetic_hasSum_of_cutPrice w g κ ρplus B hκ.le hρplusPos hB j hSize
      t t htt (u' B) hRowsB hScalarB hVacB e heFin hPrice
  obtain ⟨hLimit,hGuard,hDiv⟩ := finiteWindow_auxiliaryKinetic_succ_of_smallGroupedCutPrice w g j read
    (finiteWindowGroupedKineticPlaneRead w.D z j V) e he hRead hReadPrice hLim
  have hCanonical := finiteWindowAuxiliaryPlaneCanonicalContact_eq_kinetic_of_signedCuts
    w g j V read e heFin.ne hRead hReadPrice hLim
  have hOrders : ∀ᶠ B : ℝ in atTop, ∀ r,
      HasSum (fun k : FiniteWindowGroupedCutIndex r => read B ⟨r,k⟩) (levelOrder w g j B r) := by
    filter_upwards [hRows',hReadPrice,
      eventually_ge_atTop ((2 * Real.pi / packet7InitialRadius w.D) * 2^j)] with B hRowsB hPrice hSize
    obtain ⟨hB,hRowsB⟩ := hRowsB
    simp only [read,dite_eq_left hB] at hPrice ⊢
    exact rowsAt_levelOrder_hasSum_of_cutPrice w g κ ρplus B hκ.le hρplusPos hB j hSize
      t t htt (u' B) hRowsB e heFin hPrice
  refine ⟨hVac,hLimit,hGuard,hDiv,sub_eq_zero.mpr hCanonical,
    p267Step_of_groupedCutLimits w g j read _ e he hScalar hVac hOrders hReadPrice hLim,?_⟩
  intro p
  refine (hLim p).congr' ?_
  filter_upwards [hu'] with B hu
  simp only [read,hu]

/-- The common auxiliary word envelope supplies the absolute kinetic
price on one cap before depth and evaluation period are chosen. Its
signed limit determines the outgoing ratio and cancels the canonical
plane kinetic atom in receiving units. -/
theorem selectedAuxiliaryState_kineticGuard_and_canonicalContact_of_smallMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ ε > (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g ρ ρplus L : ℝ)
        (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞)
        (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let V := finiteWindowOrdinaryAsPlaneWords v
        let z := zAt w g j
        let z' := zAt w g (j+1)
        let R := stagedScale j
        let lab := nativePositionKineticLabel true 1
        16*Real.sqrt Γ ≤ ρ → ρ ≤ ρplus → t ≤ ENNReal.ofReal ε → ‖z‖ < 1/4 →
        StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
        (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) →
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
        VacLog w g j ∧
          Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B))
            atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D z j V p)) ∧
          ‖z'‖ ≤ 1/201 ∧ ‖(1+z')⁻¹‖ ≤ 201/200 ∧
          ((∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j V lab p) -
            finiteWindowKineticContacts z' 0 lab = 0) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, H⟩ := selectedAuxiliaryState_kineticStep_and_cutLimits_of_smallMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro κ hκ hCap
  obtain ⟨ε, hε, H⟩ := H κ hκ hCap
  refine ⟨ε, hε, ?_⟩
  intro i g ρ ρplus L hL M j t u v w V z z' R lab hρ hρplus ht hz hState hScalar hMass
  obtain ⟨hVac, hLimit, hGuard, hDiv, hCanonical, _, _⟩ :=
    H i g ρ ρplus L hL M j t u v hρ hρplus ht hz hState hScalar hMass
  exact ⟨hVac, hLimit, hGuard, hDiv, hCanonical⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
