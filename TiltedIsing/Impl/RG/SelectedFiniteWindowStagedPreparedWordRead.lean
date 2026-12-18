-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedWordEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneKineticEnvelope
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone

/-! # The prepared words and their signed kinetic read at one common price -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The spatial exponent for the stopped kinetic series is independent of
the chosen degree floor and the activity ceiling. -/
theorem selectedStagedStoppedPreparedWordRead_of_flatBeta_withFixedSpatialExponent
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧
    ∀ ρfloor activity : ℝ, 0 < activity →
    ∃ ρ ρ' A K d : ℝ, ρfloor ≤ ρ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        let D := packet7C3SelectedChart P i
        ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
          (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞),
          (∀ j q, M j q < ⊤) ∧
          (∀ j, (∑' q, envelopeActivity ρ 1 j (M j) q) ≤ ENNReal.ofReal activity) ∧
          (∀ j, (∑' p, E j p) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201)) ∧
          (∀ (j : ℕ) (z : ℂ) (U : SelectedPlaneWords), ‖z‖ < 1/4 →
            (∀ q : SelectedScalarInputWord,
              (∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y)
                ∂(U q.1.val 0 q.2 Fin.elim0).variation) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) →
            ∀ p, ‖finiteWindowGroupedKineticPlaneRead D z j U p‖ₑ ≤ E j p) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨D,L,hL,N⟩
            ∃ v : ℕ → ∀ p : SectorWord 0, VM p.1 0,
              FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
              StagedOrdinaryGroupedPlaneBudget w g κ' ρ' A K v ∧
              (∀ j < jointStop w, ∀ q : SelectedScalarInputWord,
                (∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y)
                  ∂(v j ⟨q.1.val,q.2,Fin.elim0⟩).variation) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
              ∀ j, 0 < j → j < jointStop w →
                ‖zAt w g j‖ < 1/4 ∧
                Tendsto (fun T : ℝ => nativeKineticTestTwo (packet7InitialRadius D) T (ordinary w g (j+1) T))
                  atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead D (zAt w g j) j
                    (finiteWindowOrdinaryAsPlaneWords (v j)) p)) := by
  obtain ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,HE⟩ := finiteWindowGroupedKineticEnvelope_plane_and_torus_of_preStop_wordPrice P
  obtain ⟨κ',hκ',HW⟩ := selectedStagedStoppedPreparedWordEnvelope_of_flatBeta_withFixedSpatialExponent
    P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨_,_,_,_,d₁,_,_,_,_,_,hd₁,HK⟩ :=
    selectedStagedPreparedKineticLimits_of_flatBeta P D₀ 0 Cflat rFlat hCflat hrFlat hFlat
  let κ := min κ' κ₀
  have hκ : 0 < κ := lt_min hκ' hκ₀
  refine ⟨κ,κ',hκ,hκ',?_⟩
  intro ρfloor activity hActivity
  let ρ := max ρfloor (16*Real.sqrt Γ)
  have hReserve : 16*Real.sqrt Γ ≤ ρ := le_max_right ..
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hReserve
  have hRoot : 1 ≤ Real.sqrt Γ := by simpa using Real.sqrt_le_sqrt hΓ
  have hGram : Γ ≤ (ρ/2)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  obtain ⟨ρ',A,K,d₀,hA,hK,hd₀,HW⟩ := HW ρ hρ
  let θ := 2*(B/Γ)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  let F := (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96)*(1+C)
  have hF : F < ⊤ := by dsimp [F]; finiteness
  let δ₀ := 1+4*θ+201*F.toReal
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  let δ := min activity δ₀⁻¹
  have hδ : 0 < δ := lt_min hActivity (inv_pos.mpr hδ₀)
  have hδθ : θ*(2*δ) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (min_le_right activity δ₀⁻¹) (by norm_num : (0 : ℝ) ≤ 2)) hθ).trans ?_
    rw [← mul_assoc, ← one_div, mul_one_div, div_le_iff₀ hδ₀]
    dsimp only [δ₀]
    linarith [ENNReal.toReal_nonneg (a := F)]
  have hδF : F.toReal*δ ≤ 1/201 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right activity δ₀⁻¹) ENNReal.toReal_nonneg).trans ?_
    rw [← one_div, mul_one_div, div_le_iff₀ hδ₀]
    dsimp only [δ₀]
    linarith
  let d := min (min d₀ d₁) (δ/(2*(1+A)))
  refine ⟨ρ,ρ',A,K,d,le_max_left ..,lt_min (lt_min hd₀ hd₁) (div_pos hδ (by positivity)),?_⟩
  intro i g hg hg' D
  have hda : d ≤ min d₀ d₁ := min_le_left ..
  obtain ⟨M,hM,hActivity,hTables⟩ := HW i g hg (hg'.trans_le (hda.trans (min_le_left ..)))
  have hRead := HK i g hg (hg'.trans_le (hda.trans (min_le_right ..)))
  have hAct (j : ℕ) : (∑' q, envelopeActivity ρ 1 j (M j) q) ≤ ENNReal.ofReal δ := by
    refine (hActivity j).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(1+A))).mp
      (hg'.trans_le (show d ≤ δ/(2*(1+A)) from min_le_right ..))
    nlinarith only [h,hg.le]
  have hPrices (j : ℕ) := HE i j κ 1 ρ (M j) hκ (min_le_right ..) one_pos hρ
    (by linarith) hGram (by linarith) (hM j)
    (by
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hAct j))).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul hθ, ← one_div]
      exact ENNReal.ofReal_le_ofReal hδθ)
    (by
      simp only [one_pow, inv_one, ENNReal.ofReal_one, mul_one, ← mul_assoc]
      change F*(∑' q, envelopeActivity ρ 1 j (M j) q) ≤ _
      refine (mul_le_mul' le_rfl (hAct j)).trans ?_
      rw [← ENNReal.ofReal_toReal hF.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hδF)
  choose E hE hTorus hPlane using hPrices
  have hδCap : δ ≤ activity := by
    dsimp only [δ]
    exact min_le_left activity δ₀⁻¹
  refine ⟨M,E,hM,fun j => (hAct j).trans (ENNReal.ofReal_le_ofReal hδCap),hE,hPlane,?_⟩
  filter_upwards [hTables,hRead] with L hL hL'
  intro hpos
  filter_upwards [hL hpos,hL' hpos] with N hN hN'
  intro w
  obtain ⟨v,hSeed,hP,hWord⟩ := hN
  obtain ⟨v',hSeed',hP',hKin⟩ := hN'
  have hEq := hP.plane_eq_of_compensatedSeed hSeed hSeed' hP'
  refine ⟨v,hSeed,hP,?_,?_⟩
  · intro j hj q
    letI : Nonempty (Slots q.1.val 0) := ⟨.inl ⟨0,q.1.property.2⟩⟩
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ
      (min_le_left ..) (stagedScale j • x)).trans (hWord j hj ⟨q.1.val,0,q.2,Fin.elim0⟩)
  · obtain ⟨_,_,_,_,_,_,_,hG,_,_⟩ := hP
    intro j hj hStop
    have h := (hKin j hj hStop).2.2
    rw [← hEq j hStop] at h
    exact ⟨(hG j hStop).2.1.trans_lt (by norm_num),h⟩

/-- The actual stopped words admit the same absolute cut price at every
cutoff and period. The price also bounds any cutoff-free table with the
same word bound. The signed kinetic limit uses the actual prepared words. -/
theorem selectedStagedStoppedPreparedWordRead_of_flatBeta_and_degreeReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ρfloor activity Cflat rFlat : ℝ) (hActivity : 0 < activity) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ κ' ρ ρ' A K d : ℝ, 0 < κ ∧ 0 < κ' ∧ ρfloor ≤ ρ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        let D := packet7C3SelectedChart P i
        ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
          (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞),
          (∀ j q, M j q < ⊤) ∧
          (∀ j, (∑' q, envelopeActivity ρ 1 j (M j) q) ≤ ENNReal.ofReal activity) ∧
          (∀ j, (∑' p, E j p) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201)) ∧
          (∀ (j : ℕ) (z : ℂ) (U : SelectedPlaneWords), ‖z‖ < 1/4 →
            (∀ q : SelectedScalarInputWord,
              (∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y)
                ∂(U q.1.val 0 q.2 Fin.elim0).variation) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) →
            ∀ p, ‖finiteWindowGroupedKineticPlaneRead D z j U p‖ₑ ≤ E j p) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨D,L,hL,N⟩
            ∃ v : ℕ → ∀ p : SectorWord 0, VM p.1 0,
              FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
              StagedOrdinaryGroupedPlaneBudget w g κ' ρ' A K v ∧
              (∀ j < jointStop w, ∀ q : SelectedScalarInputWord,
                (∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y)
                  ∂(v j ⟨q.1.val,q.2,Fin.elim0⟩).variation) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
              ∀ j, 0 < j → j < jointStop w →
                ‖zAt w g j‖ < 1/4 ∧
                Tendsto (fun T : ℝ => nativeKineticTestTwo (packet7InitialRadius D) T (ordinary w g (j+1) T))
                  atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead D (zAt w g j) j
                    (finiteWindowOrdinaryAsPlaneWords (v j)) p)) := by
  obtain ⟨κ,κ',hκ,hκ',H⟩ := selectedStagedStoppedPreparedWordRead_of_flatBeta_withFixedSpatialExponent
    P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨ρ,ρ',A,K,d,hρ,hd,h⟩ := H ρfloor activity hActivity
  exact ⟨κ,κ',ρ,ρ',A,K,d,hκ,hκ',hρ,hd,h⟩

/-- The common kinetic read with the default field-degree reserve. -/
theorem selectedStagedStoppedPreparedWordRead_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ κ' ρ' A K d : ℝ, 0 < κ ∧ 0 < κ' ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        let D := packet7C3SelectedChart P i
        ∃ (M : ℕ → PlaneInputIndex → ℝ≥0∞)
          (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞),
          (∀ j q, M j q < ⊤) ∧
          (∀ j, (∑' p, E j p) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201)) ∧
          (∀ (j : ℕ) (z : ℂ) (U : SelectedPlaneWords), ‖z‖ < 1/4 →
            (∀ q : SelectedScalarInputWord,
              (∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y)
                ∂(U q.1.val 0 q.2 Fin.elim0).variation) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) →
            ∀ p, ‖finiteWindowGroupedKineticPlaneRead D z j U p‖ₑ ≤ E j p) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨D,L,hL,N⟩
            ∃ v : ℕ → ∀ p : SectorWord 0, VM p.1 0,
              FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
              StagedOrdinaryGroupedPlaneBudget w g κ' ρ' A K v ∧
              (∀ j < jointStop w, ∀ q : SelectedScalarInputWord,
                (∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y)
                  ∂(v j ⟨q.1.val,q.2,Fin.elim0⟩).variation) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
              ∀ j, 0 < j → j < jointStop w →
                ‖zAt w g j‖ < 1/4 ∧
                Tendsto (fun T : ℝ => nativeKineticTestTwo (packet7InitialRadius D) T (ordinary w g (j+1) T))
                  atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead D (zAt w g j) j
                    (finiteWindowOrdinaryAsPlaneWords (v j)) p)) := by
  obtain ⟨κ,κ',_,ρ',A,K,d,hκ,hκ',_,hd,H⟩ :=
    selectedStagedStoppedPreparedWordRead_of_flatBeta_and_degreeReserve P D₀ 0 1 Cflat rFlat
      one_pos hCflat hrFlat hFlat
  refine ⟨κ,κ',ρ',A,K,d,hκ,hκ',hd,?_⟩
  intro i g hg hg'
  obtain ⟨M,E,hM,_,hE,hPlane,hRows⟩ := H i g hg hg'
  exact ⟨M,E,hM,hE,hPlane,hRows⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
