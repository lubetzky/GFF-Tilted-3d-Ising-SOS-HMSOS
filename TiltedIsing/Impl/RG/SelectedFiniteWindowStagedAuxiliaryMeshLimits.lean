-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedAuxiliaryQuadraticLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedAuxiliaryQuarticLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedAuxiliaryContactLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryCommonWordEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import all TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRetainedPrice
import TiltedIsing.Impl.Reference.PlaneRowsZero

/-! # All signed quadratic mesh limits of the reserved auxiliary state -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3
  Packet7R1 GMT20Parameters TwoBlock

private theorem groupedOrdinaryCut_zero (G : NativePositionShellGeometry)
    (p : Σ r, FiniteWindowGroupedCutIndex r) :
    finiteWindowGroupedOrdinaryCutAt G (finiteWindowOrdinaryAsPlaneWords (fun _ => 0)) p.2 = 0 := by
  classical
  unfold finiteWindowGroupedOrdinaryCutAt NativePositionRetainedSubset.coefficient
  have hProd : referenceUV_coefficientProduct (fun k : Fin (p.1+1) =>
      finiteWindowOrdinaryAsPlaneWords (fun _ => 0) (p.2.1 k).1.val 0 (p.2.1 k).2 Fin.elim0) = 0 :=
    referenceUV_coefficientProduct_eq_zero_of_exists _ 0 rfl
  simp only [nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow, hProd,
    pinnedHistoryPushforward_zero, Finset.sum_const_zero]

/-- The same signed masked rows and retained-cut prices give the quadratic and
quartic mesh limits of the actual auxiliary successor. -/
theorem selectedStagedAuxiliary_localMeshLimits_of_maskedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ L : ℝ)
      (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞)
      (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g j
      let c := packet7InitialRadius w.D
      let Q := packet7C3Parameters w.D
      let R := stagedScale j
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let V := finiteWindowOrdinaryAsPlaneWords v
      0 < κ → κ < κ' → κ' ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ‖z‖ < 1/4 → t < ⊤ → ENNReal.ofReal θ * (2*t) ≤ 1/2 →
      (∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
        (∑' p, envelopeActivity ρ 1 j E p) ≤ t ∧
        (∀ᶠ S : Side in l, ∀ p, WordMassAt w κ j S.val S.property (u S.val) p ≤ E p ∧
          WordMassAt w κ j S.val S.property v p ≤ E p) ∧
        ∀ p, Tendsto (fun S : Side => WordMassAt w κ j S.val S.property (u S.val-v) p) l (𝓝 0)) →
      (∀ᶠ S : Side in l,
        let R := nativeReceivingLowModeProjection c S.val j
        let X := gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) S.val z (ordinary w g j S.val)
        ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
          (R (finiteWindowTransferWord ⟨w.D,S.val,S.property,w.M⟩ (Prod.fst ∘ p.2)
            (selectedPlaneDirections ∘ p.2) Fin.elim0 (u S.val ⟨p.1.val,p.2,Fin.elim0⟩))))
          ((basis _).coord k (R X))) →
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
      (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) → VacLog w g j →
      (∀ (ω : ℤˣ) (axis : Option (Fin 2)),
        let lab : NativePositionLocalLabel 0 :=
          .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
        let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
          else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
        Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val ω axis
          (ordinary w g (j+1) S.val)) l
          (𝓝 (J * ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j V lab p))) ∧
      Tendsto (fun S : Side => (finiteLocalValues c S.val (ordinary w g (j+1) S.val)).quartic) l
        (𝓝 ((Q.sqrtDisc : ℂ)^2 * ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j V
          (.inr nativePositionLocalQuarticColors) p)) := by
  classical
  obtain ⟨B,Γ,κC,hB,hΓ,hκC,HC⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  obtain ⟨κL,hκL,HL⟩ := selected_auxiliaryGroupedContact_tendsto_of_movingWords P
  obtain ⟨C,hC,HS⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le_of_quarterReserve
  refine ⟨2*(B/Γ),Γ,min κC κL,by positivity,hΓ,lt_min hκC hκL,?_⟩
  intro i g κ κ' ρ L hL M j t u v w z c Q R Side l V hκ hκ' hκ₀ hρΓ hz ht hSmall
    hEnvelope hRows hPlane hScalar hVac
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  let a := ρ * Real.sqrt (1/2)
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.2 (by norm_num))
  have haρ : a + ρ/4 ≤ ρ := by
    have h : Real.sqrt (1/2 : ℝ) ≤ 3/4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_left h hρ.le]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith) _
  have hReserve : a + 4 * Real.sqrt Γ ≤ ρ := by linarith
  obtain ⟨E,hE,hAct,hDom,hDiff⟩ := hEnvelope
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let price (p : I) :=
    finiteWindowGroupedRetainedPrice j a B Γ E Fin.elim0 Fin.elim0 p.2.1 p.2.2
  have hPrice : (∑' p, price p) < ⊤ :=
    (HS j a ρ B Γ ha.le hρ hB.le hΓ haρ hGram hReserve E
      ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hAct)).trans (by
        simpa only [one_div] using hSmall))).trans_lt (by
          have := hAct.trans_lt ht
          finiteness)
  let T (S : Side) := c/2*S.val
  let hT (S : Side) : Fact (0 < T S) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) S.property⟩
  let hRT (S : Side) : Fact (0 < R*T S) := ⟨mul_pos (stagedScale_pos j) (hT S).out⟩
  let mass (S : Side) := WordMassAt w κ j S.val S.property
  let good (S : Side) := 1 ≤ R*S.val ∧ ∀ p, mass S (u S.val) p ≤ E p
  let u' (S : Side) := if good S then u S.val else fun _ => 0
  let U (S : Side) := finiteWindowOrdinaryAsPlaneWords (u' S)
  have hGood : ∀ᶠ S in l, good S := by
    filter_upwards [hDom, (show Tendsto (Subtype.val : Side → ℝ) l atTop from tendsto_comap).eventually
      (eventually_ge_atTop ((2 : ℝ)^j))]
      with S hE' hS
    refine ⟨?_, fun p => (hE' p).1⟩
    change 1 ≤ ((2 : ℝ)^j)⁻¹ * S.val
    rwa [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
  have hu' : ∀ᶠ S in l, u' S = u S.val := hGood.mono fun _ h => if_pos h
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.1 k).2
  let row (S : Side) (p : I) :=
    letI := hT S
    finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j S.val) (U S) p.2
  have hPoint (S : Side) (p : I) :
      letI := hRT S
      IsFiniteMeasure (row S p).variation ∧
        nativeJetMass (T S) κ a R R ((K p).directions (dirs p)) (row S p) ≤ price p := by
    letI := hT S
    letI := hRT S
    by_cases h : good S
    · let alloc : Fin 0 → Fin (p.1+1) := Fin.elim0
      have hCut := HC i z κ a j S.val S.property hκ.le (hκ'.le.trans (hκ₀.trans (min_le_left ..)))
        (hz.le.trans (by norm_num)) h.1 ha.le (U S) E Fin.elim0 alloc p.2.1 p.2.2
        (fun _ => hE _) (fun k => by
          let q := finiteWindowAllocatedInputIndex (Fin.elim0 : Fin 0 → Fin 3) alloc k (p.2.1 k)
          have hEq : u' S = u S.val := if_pos h
          simpa only [mass, WordMassAt, U, hEq] using h.2 q)
      have hEq := allocatedCut_zero_eq_ordinaryCut p.2
        (selectedTorusGeometryAtRatio w.D z j S.val) (U S) alloc
      dsimp only at hCut hEq
      rw [hEq] at hCut
      exact hCut
    · have hz' : row S p = 0 := by
        simpa only [row, U, u', ite_eq_right h] using
          groupedOrdinaryCut_zero (selectedTorusGeometryAtRatio w.D z j S.val) p
      rw [hz']
      simp only [VectorMeasure.variation_zero, lintegral_zero_measure, nativeJetMass, mul_zero, zero_le,
        and_true]
      infer_instance
  have hRows' : ∀ᶠ S : Side in l,
      let R := nativeReceivingLowModeProjection c S.val j
      let X := gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) S.val z (ordinary w g j S.val)
      ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
        (R (finiteWindowTransferWord ⟨w.D,S.val,S.property,w.M⟩ (Prod.fst ∘ p.2)
          (selectedPlaneDirections ∘ p.2) Fin.elim0 (u' S ⟨p.1.val,p.2,Fin.elim0⟩))))
        ((basis _).coord k (R X)) := by
    filter_upwards [hu', hRows] with S hEq hS
    dsimp only
    rw [hEq]
    exact hS
  have hFin : ∀ᶠ S in l, ∀ p : SelectedScalarInputWord, IsFiniteMeasure (U S p.1.val 0 p.2 Fin.elim0).variation := by
    filter_upwards [hu', hDom] with S hEq hDom' p
    let _ : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    letI := hRT S
    refine ⟨?_⟩
    rw [← lintegral_one]
    refine (lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le (R*T S) κ hκ.le (R • x))).trans_lt ?_
    have hWord : mass S (u S.val) ⟨p.1.val,0,p.2,Fin.elim0⟩ < ⊤ :=
      ((hDom' _).1).trans_lt (hE _)
    simpa only [mass, WordMassAt, torusReceivingWordMass, U, hEq, R, T, c, stagedScale] using hWord
  obtain ⟨hPlaneWord,_⟩ := ordinaryPlaneWordMass_activity_le κ' ρ hρ j v t ht hPlane
  have hLim (p : I) (lab : NativePositionLocalLabel 0) := HL i g L hL M j κ κ' hκ.le hκ' (hκ₀.trans (min_le_right ..)) p 1
    (by norm_num) hz U V (∑ k : Fin (p.1+1), E ⟨(p.2.1 k).1.val,0,(p.2.1 k).2,Fin.elim0⟩)
    (by exact ENNReal.sum_ne_top.mpr fun k _ => (hE _).ne) (fun S => (hPoint S p).1)
    (fun k => hPlaneWord ⟨(p.2.1 k).1.val,0,(p.2.1 k).2,Fin.elim0⟩)
    (by
      filter_upwards [hu',hDom] with S hEq hS k
      let q : PlaneInputIndex := ⟨(p.2.1 k).1.val,0,(p.2.1 k).2,Fin.elim0⟩
      have hSum : E q ≤ ∑ i, E ⟨(p.2.1 i).1.val,0,(p.2.1 i).2,Fin.elim0⟩ :=
        Finset.single_le_sum (f := fun a => E ⟨(p.2.1 a).1.val,0,(p.2.1 a).2,Fin.elim0⟩)
          (fun _ _ => zero_le) (Finset.mem_univ k)
      dsimp only [U, V]
      rw [hEq]
      simpa only [q, mass, WordMassAt, torusReceivingWordMass, w] using
        And.intro ((hS q).1.trans hSum) ((hS q).2.trans hSum))
    (fun k => (hDiff ⟨(p.2.1 k).1.val,0,(p.2.1 k).2,Fin.elim0⟩).congr'
      (hu'.mono fun S hEq => by
        simp only [WordMassAt, torusReceivingWordMass, U, V, hEq, w,
          finiteWindowOrdinaryAsPlaneWords, Pi.sub_apply])) lab
  have hMass := hFin.mono fun S h => And.intro h (fun p => (hPoint S p).2)
  refine ⟨?_, ?_⟩
  · intro ω axis lab J
    exact finiteWindowOrdinary_quadratic_tendsto_of_maskedRows_and_cutLimits w g j κ ρ hκ hρ u' hRows'
      hScalar hVac price hPrice.ne _ ω axis hMass (fun p => hLim p lab)
  · exact finiteWindowOrdinary_quartic_tendsto_of_maskedRows_and_cutLimits w g j κ ρ hκ hρ u' hRows'
      hScalar hVac price hPrice.ne _ hMass (fun p => hLim p (.inr nativePositionLocalQuarticColors))

/-- A common word price and a signed masked read give all six auxiliary
quadratic mesh limits, including at the compensated seed. -/
theorem selectedStagedAuxiliary_quadraticMeshLimits_of_maskedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ L : ℝ)
      (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞)
      (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g j
      let c := packet7InitialRadius w.D
      let Q := packet7C3Parameters w.D
      let R := stagedScale j
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let V := finiteWindowOrdinaryAsPlaneWords v
      0 < κ → κ < κ' → κ' ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ‖z‖ < 1/4 → t < ⊤ → ENNReal.ofReal θ * (2*t) ≤ 1/2 →
      (∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
        (∑' p, envelopeActivity ρ 1 j E p) ≤ t ∧
        (∀ᶠ S : Side in l, ∀ p, WordMassAt w κ j S.val S.property (u S.val) p ≤ E p ∧
          WordMassAt w κ j S.val S.property v p ≤ E p) ∧
        ∀ p, Tendsto (fun S : Side => WordMassAt w κ j S.val S.property (u S.val-v) p) l (𝓝 0)) →
      (∀ᶠ S : Side in l,
        let R := nativeReceivingLowModeProjection c S.val j
        let X := gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) S.val z (ordinary w g j S.val)
        ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
          (R (finiteWindowTransferWord ⟨w.D,S.val,S.property,w.M⟩ (Prod.fst ∘ p.2)
            (selectedPlaneDirections ∘ p.2) Fin.elim0 (u S.val ⟨p.1.val,p.2,Fin.elim0⟩))))
          ((basis _).coord k (R X))) →
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
      (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) → VacLog w g j →
      ∀ (ω : ℤˣ) (axis : Option (Fin 2)),
        let lab : NativePositionLocalLabel 0 :=
          .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
        let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
          else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
        Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val ω axis
          (ordinary w g (j+1) S.val)) l
          (𝓝 (J * ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j V lab p)) := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,H⟩ := selectedStagedAuxiliary_localMeshLimits_of_maskedRows P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g κ κ' ρ L hL M j t u v w z c Q R Side l V hκ hκ' hκ₀' hρΓ hz ht hSmall
    hEnvelope hRows hPlane hScalar hVac
  exact (H i g κ κ' ρ L hL M j t u v hκ hκ' hκ₀' hρΓ hz ht hSmall
    hEnvelope hRows hPlane hScalar hVac).1

/-- The reserved auxiliary state supplies a single absolute cut price
for all six signed quadratic mesh limits. The spatial reserve is used
only for the torus-to-plane passage at the fixed window. -/
theorem selectedStagedAuxiliary_quadraticMeshLimits_of_state
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ ρplus L : ℝ)
      (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞)
      (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g j
      let c := packet7InitialRadius w.D
      let Q := packet7C3Parameters w.D
      let R := stagedScale j
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let V := finiteWindowOrdinaryAsPlaneWords v
      0 < κ → κ < κ' → κ' ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ → ρ ≤ ρplus →
      ‖z‖ < 1/4 → t < ⊤ → ENNReal.ofReal θ * (2*t) ≤ 1/2 →
      StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
      (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) → VacLog w g j →
      ∀ (ω : ℤˣ) (axis : Option (Fin 2)),
        let lab : NativePositionLocalLabel 0 :=
          .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
        let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
          else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
        Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val ω axis
          (ordinary w g (j+1) S.val)) l
          (𝓝 (J * ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j V lab p)) := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,H⟩ := selectedStagedAuxiliary_quadraticMeshLimits_of_maskedRows P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g κ κ' ρ ρplus L hL M j t u v w z c Q R Side l V hκ hκ' hκ₀' hρΓ _ hz ht hSmall
    hState hPlane hScalar hVac
  obtain ⟨_,_,hRows,hEnvelope⟩ := hState
  refine H i g κ κ' ρ L hL M j t u v hκ hκ' hκ₀' hρΓ hz ht hSmall hEnvelope ?_ hPlane hScalar hVac
  exact ((show Tendsto (Subtype.val : Side → ℝ) l atTop from tendsto_comap).eventually hRows).mono fun S h => by
    obtain ⟨_,h⟩ := h
    exact h.2.2.2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
