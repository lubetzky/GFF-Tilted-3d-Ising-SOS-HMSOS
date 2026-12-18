-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedOrdinaryCutPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRetainedPrice
import all TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # Raw ordinary cut prices at a fixed evaluation period -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The same retained-cut series pays for the physical and auxiliary
raw rows. The evaluation period varies with the lift and incoming ratio
held fixed. The bound includes the uncontracted singleton. -/
theorem selectedFiniteWindowOrdinaryCutAt_mass_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (N : ℕ)
      (S : ℝ) (hS : 0 < S) (κ a A : ℝ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * S
      let hT : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hS⟩
      let hRT : Fact (0 < R*T) := ⟨mul_pos (by positivity) hT.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*S →
      0 ≤ a → 0 < A → a ≤ A/2 → Γ ≤ (A/2)^2 → a + 4*Real.sqrt Γ ≤ A →
      ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞),
      let t := ENNReal.ofReal (2*(B/Γ))
      let x := ∑' q, envelopeActivity A 1 j M q
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
      let dirs (k : I) := (K k).directions (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
      let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D (zAt w g j) j S) U k.2
      (∀ q, M q < ⊤) → (∀ q, (haveI := hRT; torusReceivingWordMass T κ j U q ≤ M q)) →
      t * (2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ k, IsFiniteMeasure (ν k).variation) ∧
        (haveI := hRT; ∑' k, nativeJetMass T κ a R R (dirs k) (ν k)) ≤ x + C*t*(2*x)^2 := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,hCut⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  obtain ⟨C,hC,hSeries⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le
  refine ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,?_⟩
  intro i g L hL N S hS κ a A j D w R T hT hRT hκ hκ₀ hz hSize ha hA haA hGram hReserve
    U M t x I K dirs ν hM hWord hSmall
  letI := hT
  letI := hRT
  let price (k : I) := finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 k.2.1 k.2.2
  have hPoint (k : I) : IsFiniteMeasure (ν k).variation ∧
      nativeJetMass T κ a R R (dirs k) (ν k) ≤ price k := by
    let alloc : Fin 0 → Fin (k.1+1) := Fin.elim0
    have h := hCut i (zAt w g j) κ a j S hS hκ hκ₀ hz hSize ha U M Fin.elim0 alloc k.2.1 k.2.2
      (fun _ => hM _) (fun _ => hWord _)
    have hEq := allocatedCut_zero_eq_ordinaryCut k.2 (selectedTorusGeometryAtRatio D (zAt w g j) j S)
      U alloc
    dsimp only at h hEq
    rw [hEq] at h
    exact h
  exact ⟨fun k => (hPoint k).1, (ENNReal.tsum_le_tsum fun k => (hPoint k).2).trans
    (hSeries j a A B Γ ha hA hB.le hΓ haA hGram hReserve M hSmall)⟩

/-- A finite prepared table itself gives a finite price on every ordinary
word at its evaluation period, and the total price spends the same cap. -/
theorem rowsAt_wordMass_activity_le
    (w : Window) (g κ ρ S : ℝ) (hρ : 0 < ρ) (hS : 0 < S) (j : ℕ)
    (B A : ℝ≥0∞) (hBA : B+A < ⊤)
    (v : ∀ y : SectorWord 0, VM y.1 0) (hv : RowsAt w g κ ρ j S hS B A v) :
    (∀ q, WordMassAt w κ j S hS v q < ⊤) ∧
      (∑' q, envelopeActivity ρ 1 j (WordMassAt w κ j S hS v) q) ≤ B+A := by
  let T := packet7InitialRadius w.D/2*S
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRT : 0 < ((2 : ℝ)^j)⁻¹*(packet7InitialRadius w.D/2*S) :=
    mul_pos hR (mul_pos (packet7InitialRadius_half_pos w.D) hS)
  letI : Fact (0 < R*T) := ⟨hRT⟩
  let mass (q : SectorWord 0) :=
    nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) (v q)
  have hMass : (∑' q, mass q) ≤ B+A := by
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT, nativeJetFamilyMass, mass] using hv.1
  have hZero (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (χ : Fin (m+1) → Fin 3) :
      WordMassAt w κ j S hS v ⟨f,m+1,β,χ⟩ = 0 := by
    simp only [WordMassAt, torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
      VectorMeasure.variation_zero, lintegral_zero_measure]
  constructor
  · rintro ⟨f,m,β,χ⟩
    cases m with
    | zero =>
      let q : SectorWord 0 := ⟨f,β,χ⟩
      have h := ((ENNReal.le_tsum (f := mass) q).trans hMass).trans_lt hBA
      unfold mass nativeJetMass at h
      exact ENNReal.lt_top_of_mul_ne_top_right h.ne
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    | succ m =>
      rw [hZero]
      exact ENNReal.zero_lt_top
  · refine le_trans ?_ hMass
    rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma' mass]
    apply ENNReal.tsum_le_tsum
    intro f
    rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
    have hz (m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin (m+1) → Fin 3)) :
        envelopeActivity ρ 1 j (WordMassAt w κ j S hS v) ⟨f,m+1,z⟩ = 0 := by
      simp [envelopeActivity, hZero]
    simp only [hz, tsum_zero, add_zero]
    apply ENNReal.tsum_le_tsum
    rintro ⟨β,χ⟩
    by_cases hf : Even f ∧ 0 < f
    · have hEq := torusReceivingActivity_eq_nativeJetMass T κ ρ j
        (finiteWindowOrdinaryAsPlaneWords v) β χ hf.1 hf.2 (Nat.zero_le 2)
      simpa only [WordMassAt, mass, finiteWindowOrdinaryAsPlaneWords, Nat.factorial_zero,
        Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul] using hEq.le
    · simp [envelopeActivity, hf]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
