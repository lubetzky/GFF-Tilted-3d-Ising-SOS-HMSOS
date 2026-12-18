-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput

/-! # Renewal of the common auxiliary word envelope -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A total signed comparison and the reserved prepared rows renew the
auxiliary state on the same tables. The common envelope combines the
degree reserve for the moving rows with the absolute plane word masses. -/
theorem StagedOrdinaryAuxiliaryState.of_reservedRows_and_massLimit
    (w : Window) (g κ ρ ρplus : ℝ) (j : ℕ) (hj : 0 < j) (hκ : 0 ≤ κ)
    (hρ : 0 < ρ) (hReserve : 2 * (Fintype.card SelectedPlaneLeg : ℝ) * ρ ≤ ρplus)
    (bIrr bLoc bPlane : ℝ≥0∞) (hIrr : bIrr < ⊤) (hLoc : bLoc < ⊤) (hPlane : bPlane < ⊤)
    (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0)
    (hRows : ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, RowsAt w g κ ρplus j B hB bIrr bLoc (u B))
    (hZero : ∀ q, q.1 = 0 → v q = 0)
    (hMass : nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
      (stagedScale j) (stagedScale j) (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ bPlane) :
    let Side := {B : ℝ // 0 < B}
    let l : Filter Side := comap Subtype.val atTop
    let R := stagedScale j
    Tendsto (fun B : Side =>
      let T := packet7InitialRadius w.D/2*B.val
      letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j)
        (mul_pos (packet7InitialRadius_half_pos w.D) B.property)⟩
      nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) (u B.val-v)) l (𝓝 0) →
    StagedOrdinaryAuxiliaryState w g κ ρ ρplus j (2*(bIrr+bLoc)+bPlane) u v := by
  intro Side l R hDiff
  have hR := stagedScale_pos j
  let a := 2 * (Fintype.card SelectedPlaneLeg : ℝ) * ρ
  let t := 2*(bIrr+bLoc)+bPlane
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hCap : bIrr+bLoc < ⊤ := ENNReal.add_lt_top.mpr ⟨hIrr,hLoc⟩
  obtain ⟨E,hE,hEPrice,hEtail⟩ := rowsAt_commonWordEnvelope_of_degreeReserve ρ hρ j
    (bIrr+bLoc) hCap
  let M := ordinaryPlaneWordMass κ j v
  obtain ⟨hM,hMPrice⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ j v bPlane hPlane hMass
  have hCapLe : bIrr+bLoc ≤ t := by
    dsimp only [t]
    rw [two_mul]
    exact le_self_add.trans le_self_add
  have hAux (B : Side) (h : RowsAt w g κ ρplus j B.val B.property bIrr bLoc (u B.val)) :
      ∀ p, WordMassAt w κ j B.val B.property (u B.val) p ≤ E p :=
    hEtail w g κ B.val B.property bLoc bIrr (u B.val) le_rfl
      (rowsAt_mono_of_degree_and_caps w g κ a ρplus B.val B.property j ha hReserve le_rfl le_rfl _ h)
  have hPlaneWord (B : Side) (p : PlaneInputIndex) :
      WordMassAt w κ j B.val B.property v p ≤ M p := by
    rcases p with ⟨f,m,β,χ⟩
    cases m with
    | succ m =>
      simp only [M, ordinaryPlaneWordMass, WordMassAt, torusReceivingWordMass,
        finiteWindowOrdinaryAsPlaneWords, VectorMeasure.variation_zero, lintegral_zero_measure, le_refl]
    | zero =>
      by_cases hf : f = 0
      · simp only [M, ordinaryPlaneWordMass, WordMassAt, torusReceivingWordMass,
          finiteWindowOrdinaryAsPlaneWords, hZero ⟨f,β,χ⟩ hf, VectorMeasure.variation_zero,
          lintegral_zero_measure, le_refl]
      · let : Fact (0 < R*(packet7InitialRadius w.D/2*B.val)) :=
          ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos w.D) B.property)⟩
        let : Nonempty (Slots f 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hf⟩⟩
        exact lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar
          (R*(packet7InitialRadius w.D/2*B.val)) κ hκ (R • x)
  refine ⟨hj,hReserve,?_,E+M,fun p => ENNReal.add_lt_top.mpr ⟨hE p,hM p⟩,?_,?_,?_⟩
  · filter_upwards [hRows] with B hB
    obtain ⟨hB,h⟩ := hB
    exact ⟨hB, rowsAt_mono_of_degree_and_caps w g κ ρplus ρplus B hB j
      (ha.trans hReserve) le_rfl (le_self_add.trans hCapLe) (le_add_self.trans hCapLe) _ h⟩
  · have hAdd (p : PlaneInputIndex) : envelopeActivity ρ 1 j (E+M) p =
        envelopeActivity ρ 1 j E p + envelopeActivity ρ 1 j M p := by
      rcases p with ⟨f,m,β,χ⟩
      by_cases h : Even f ∧ 0 < f ∧ m ≤ 2 <;>
        simp [envelopeActivity, h, mul_add]
    simp_rw [hAdd]
    rw [ENNReal.tsum_add]
    exact add_le_add hEPrice hMPrice
  · filter_upwards [hRows.comap (Subtype.val : Side → ℝ)] with B hB
    obtain ⟨_,h⟩ := hB
    exact fun p => ⟨(hAux B h p).trans le_self_add,(hPlaneWord B p).trans le_add_self⟩
  · rintro ⟨f,m,β,χ⟩
    cases m with
    | succ m =>
      simpa only [WordMassAt, torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
        VectorMeasure.variation_zero, lintegral_zero_measure] using
        (tendsto_const_nhds : Tendsto (fun _ : Side => (0 : ℝ≥0∞)) l (𝓝 0))
    | zero =>
      let q : SectorWord 0 := ⟨f,β,χ⟩
      let c := ENNReal.ofReal
        (ρ^f * (Real.sqrt R)^f * R^(ordinaryJetOrder (selectedPlaneDirections ∘ β)+0) / R^2)
      have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
      have hInv : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc.ne'
      have h := ENNReal.Tendsto.const_mul (a := c⁻¹) hDiff (Or.inr hInv)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using h) (fun _ => zero_le) fun B => ?_
      let T := packet7InitialRadius w.D/2*B.val
      let : Fact (0 < R*T) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos w.D) B.property)⟩
      have hTerm := mul_le_mul' (le_refl c⁻¹) (ENNReal.le_tsum
        (f := fun p : SectorWord 0 => nativeJetMass T κ ρ R R
          (selectedPlaneDirections ∘ p.2.1) ((u B.val-v) p)) q)
      change c⁻¹ * (c * WordMassAt w κ j B.val B.property (u B.val-v) ⟨f,0,β,χ⟩) ≤ _ at hTerm
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' ENNReal.ofReal_ne_top, one_mul] at hTerm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
