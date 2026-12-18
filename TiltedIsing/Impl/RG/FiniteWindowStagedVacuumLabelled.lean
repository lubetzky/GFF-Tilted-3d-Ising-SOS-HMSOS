-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLabelledVacuumLog

/-! # Vacuum logarithms from finite labelled ordinary presentations -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The fixed field-weight floor and activity threshold for the finite
labelled estimate on the selected member. -/
@[expose] def Packet9StagedLabelledVacuumEstimate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (H₀ t₀ : ℝ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
    (L : ℝ) (hL : 0 < L) (N : ℕ),
    let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
    let c := packet7InitialRadius w.D
    let T := c / 2 * L
    let r := stagedScale j
    ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ r * L →
    ∀ [Fact (0 < T)] [Fact (0 < r * T)] (κ H t : ℝ),
    0 ≤ κ → H₀ ≤ H → 0 ≤ t → t ≤ t₀ →
    ∀ (a₀ : PreparedCoords w) {I : Type} [Fintype I]
      (f : I → ℕ) (_ : ∀ l, 0 < f l) (_ : ∀ l, Even (f l))
      (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
      (_ : ∀ l i, (dirs l i).length ≤ 2)
      (U : ∀ l, VM (f l) 0) [∀ l, IsFiniteMeasure (U l).variation],
      let X := packet9ShellOfCoordinates a₀
      let mask := nativeReceivingLowModeProjection c L j
      let Y l := nativeOrdinaryPairedJetWord c L T (stagedFieldUnit w) (β l) (dirs l) (U l)
      (let mass := ∑ l, ordinaryJetMass T κ H r r (dirs l) (U l)
       mass ≤ ENNReal.ofReal (2 * t) ∧
         ∀ u, (∑ l, (basis _).coord u (mask (Y l))) = (basis _).coord u (mask X)) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (stagedStepCov w g j)
        (substitute X) n)‖)

/-- A finite labelled presentation of the masked staged input gives absolute
summability of its vacuum logarithm. A factor of two in the presentation
budget allows a strict approximation of the staged ordinary infimum. -/
theorem stagedVacuumLog_summable_of_labelledInput_withGammaBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ Γ t₀ : ℝ, 1 ≤ Γ ∧ Γ ≤ max 1 (384 / Real.pi^2) ∧ 0 < t₀ ∧
      Packet9StagedLabelledVacuumEstimate P (16 * Real.sqrt Γ) t₀ := by
  obtain ⟨Γ, θ, hΓ, hΓbound, hθ, hVacuum⟩ :=
    selectedFiniteWindowVacuumLog_summable_of_labelledInput_atRatio_withGammaBound P
  let t₀ := 1 / (4 * θ)
  refine ⟨Γ, t₀, hΓ, hΓbound, by positivity, ?_⟩
  intro i g j L hL N w c T r hz hr _ _ κ H t hκ hH ht ht₀ a₀ I _ f hf heev β dirs hd U _
    X mask Y hLabelled
  let mass := ∑ l, ordinaryJetMass T κ H r r (dirs l) (U l)
  have hmass : mass ≤ ENNReal.ofReal (2 * t) := hLabelled.1
  have hfin : mass < ⊤ := hmass.trans_lt ENNReal.ofReal_lt_top
  have hsmall : ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (2 * t) := mul_le_mul' le_rfl hmass
      _ = ENNReal.ofReal (θ * (2 * t)) := (ENNReal.ofReal_mul hθ.le).symm
      _ ≤ ENNReal.ofReal (1 / 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hprod := mul_le_mul_of_nonneg_left ht₀ (show 0 ≤ 2 * θ by positivity)
        have he : 2 * θ * t₀ = 1 / 2 := by
          dsimp only [t₀]
          field_simp [hθ.ne']
          <;> ring
        rw [he] at hprod
        nlinarith only [hprod]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat]
  have hRead (u : Finset (Fin (4 * irDim c L))) :
      HasSum (fun l => (basis _).coord u (mask (Y l))) ((basis _).coord u (mask X)) :=
    (hLabelled.2 u) ▸ hasSum_fintype _
  let : Fact (0 < ((2 : ℝ) ^ j)⁻¹ * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos _) hL)⟩
  exact hVacuum i (zAt w g j) j hL X hz hr κ H hκ hH f hf heev β dirs hd U
    (by rwa [tsum_fintype]) (by rwa [tsum_fintype]) (fun _ => (hasSum_fintype _).summable) hRead

/-- The finite labelled estimate admits a positive field-weight floor. -/
theorem stagedVacuumLog_summable_of_labelledInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ H₀ t₀ : ℝ, 0 < H₀ ∧ 0 < t₀ ∧
      Packet9StagedLabelledVacuumEstimate P H₀ t₀ := by
  obtain ⟨Γ, t₀, hΓ, _, ht₀, hLog⟩ :=
    stagedVacuumLog_summable_of_labelledInput_withGammaBound P
  have hΓpos := zero_lt_one.trans_le hΓ
  exact ⟨16 * Real.sqrt Γ, t₀, by positivity, ht₀, hLog⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
