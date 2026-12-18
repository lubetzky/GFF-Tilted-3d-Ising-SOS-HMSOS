-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBranchOperator
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalContact
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticLocalSeries
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticOutgoingCount
import Mathlib.Tactic

/-! # Local branching in the sampled one-source chart -/

public section

namespace TiltedIsing.Impl.RG

/-- Sum the signed local branching contributions of an uncentered
marked input. This applies to a local contact and the nonmarginal
weighted columns. -/
@[expose] noncomputable def hmsosSampledSourceLocalBranchColumn
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2) : ℂ :=
  ∑' v, sourceRGRawLocalSeriesTerm g ζ V U w w' v

/-- Sum the signed local branching column for a centered zero-jet
quadratic input at a specified relative tuple. -/
@[expose] noncomputable def hmsosSampledSourceQuadraticLocalBranchColumn
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V : SourceRGRawKernel) (α : Fin 2 → JetLeg)
    (x : Fin 2 → ℤ × ℤ) (w w' : Fin 2) : ℂ :=
  let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
  let X (z : I) := SourceRGRawQuadraticLocalFiber (fun i => z.2.2 i - 2)
  ∑' v : Σ z, X z,
    if h : v.1.2.2 v.1.2.1 = 2 ∧ ∀ i, 2 ≤ v.1.2.2 i ∧ Even (v.1.2.2 i) then
      sourceRGRawQuadraticLocalFiberTerm g ζ V (sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩)
        (fun i => v.1.2.2 i - 2) v.1.2.1 (by rw [h.1]) ![jetBlackLabel w, jetWhiteLabel w'] v.2
    else 0

/-- The matrix column for the alternating contact of a local
black-white bilinear. -/
@[expose] noncomputable def hmsosSampledSourceLocalContactColumn
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V : SourceRGRawKernel) (a b w w' : Fin 2) : ℂ :=
  hmsosSampledSourceLocalBranchColumn g ζ V
    (sourceRGRawContactColumn ![(jetBlackLabel a, JetMultiIndex.zero), (jetWhiteLabel b, JetMultiIndex.zero)]) w w' -
  hmsosSampledSourceLocalBranchColumn g ζ V
    (sourceRGRawContactColumn ![(jetWhiteLabel b, JetMultiIndex.zero), (jetBlackLabel a, JetMultiIndex.zero)]) w w'

/-- The local output column of one weighted remainder coordinate,
with the centered quadratic subtraction in its zero-jet sector. -/
@[expose] noncomputable def hmsosSampledSourceLocalRemainderColumn
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V : SourceRGRawKernel) (i : SourceRGRawSourceIndex) (w w' : Fin 2) : ℂ :=
  if h : i.1 + jetWordOrder i.2.1 = 0 then
    if i.2.2 = 0 then 0 else
      have hk : i.1 = 0 := by omega
      hmsosSampledSourceQuadraticLocalBranchColumn g ζ κ ρ s V
        (cast (congrArg (fun k => Fin (2 * k + 2) → JetLeg) hk) i.2.1)
        (cast (congrArg (fun k => Fin (2 * k + 2) → ℤ × ℤ) hk) i.2.2) w w'
  else hmsosSampledSourceLocalBranchColumn g ζ V (sourceRGRawWeightedCoordinateKernel κ ρ s i) w w'

set_option backward.isDefEq.respectTransparency false in
/-- The local branching map on the four alternating contacts and
the centered weighted remainder has an operator norm proportional
to the common mass. Its action is the signed column expansion
at this normalized shell (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalBranchOperator_of_budget
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ C A L : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (max C c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2)
    (hA : 0 ≤ A) (hL : 1 ≤ L) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    HmsosSampledCenteredSourceShell D j g κ c₁ cΓ C L → s ≤ 1 →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ A * O.dBeta →
    let b₀ := (c₁ / cΓ) * A
    let b₁ := 2 * (c₁ / cΓ) * A / ρ ^ 2
    let b₂ := (2 * (2 * L ^ 4 * (4 * L + 2) / ρ ^ 2) * (max C c₁ / cΓ) * A) *
      (4 * Real.exp 1 * Real.sqrt 2)
    let E := Fin 2 → Fin 2 → ℂ
    let contact := hmsosSampledSourceLocalContactColumn g ζ V.value
    let remainder := hmsosSampledSourceLocalRemainderColumn g ζ κ ρ s V.value
    ∃ T : (E × SourceRGRawSourceSpace) →L[ℂ] E,
      ‖T‖ ≤ 5 * ((2 * b₀ + b₁ + b₂) * O.dBeta) ∧
      ∀ (γ : E) (v : SourceRGRawSourceSpace), HasSum (fun i => v i • remainder i)
        (T (γ, v) - ∑ a, ∑ b, γ a b • contact a b) := by
  intro s ζ g V H hs hV hVbound b₀ b₁ b₂ E contact remainder
  have hd : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
  have hl : 0 ≤ c₁ / cΓ := div_nonneg H.control.line_pos.le H.control.gram_pos.le
  have hl' : 0 ≤ max C c₁ / cΓ :=
    hl.trans (div_le_div_of_nonneg_right (le_max_right _ _) H.control.gram_pos.le)
  have hsmall' : (c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
      H.control.gram_pos.le) (mul_nonneg hA hd)).trans hsmall
  have h₀ : 0 ≤ b₀ := mul_nonneg hl hA
  have h₁ : 0 ≤ b₁ := by dsimp only [b₁]; positivity
  have h₂ : 0 ≤ b₂ := by
    dsimp only [b₂]
    have : 0 ≤ L := zero_le_one.trans hL
    positivity
  let B := (2 * b₀ + b₁ + b₂) * O.dBeta
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₀ : 2 * (b₀ * O.dBeta) ≤ B := by
    dsimp only [B]
    nlinarith only [mul_nonneg h₁ hd, mul_nonneg h₂ hd]
  have hB₁ : b₁ * O.dBeta ≤ B := by
    dsimp only [B]
    nlinarith only [mul_nonneg h₀ hd, mul_nonneg h₂ hd]
  have hB₂ : b₂ * O.dBeta ≤ B := by
    dsimp only [B]
    nlinarith only [mul_nonneg h₀ hd, mul_nonneg h₁ hd]
  have hcontact a b : ‖contact a b‖ ≤ B := by
    refine (pi_norm_le_iff_of_nonneg hB).mpr fun w => (pi_norm_le_iff_of_nonneg hB).mpr fun w' => ?_
    let α : Fin 2 → JetLeg := ![(jetBlackLabel a, JetMultiIndex.zero), (jetWhiteLabel b, JetMultiIndex.zero)]
    let β : Fin 2 → JetLeg := ![(jetWhiteLabel b, JetMultiIndex.zero), (jetBlackLabel a, JetMultiIndex.zero)]
    have hα : jetWordOrder α = 0 := by
      simp [α, jetWordOrder, Fin.sum_univ_two, JetMultiIndex.order, JetMultiIndex.zero]
    have hβ : jetWordOrder β = 0 := by
      simp [β, jetWordOrder, Fin.sum_univ_two, JetMultiIndex.order, JetMultiIndex.zero]
    have h (u : Fin 2 → JetLeg) (hu : jetWordOrder u = 0) :
        ‖hmsosSampledSourceLocalBranchColumn g ζ V.value (sourceRGRawContactColumn u) w w'‖ ≤ b₀ * O.dBeta := by
      obtain ⟨hsum, hb⟩ := hmsosSampledOneSourceLocalContact_of_budget O hcausal hnorm hnormSmall j
        hρ hdegree hsmall' H.control hV hVbound u hu w w'
      exact (norm_tsum_le_tsum_norm hsum).trans hb
    have hbc : b₀ * O.dBeta + b₀ * O.dBeta ≤ B := by linarith only [hB₀]
    exact ((norm_sub_le _ _).trans (add_le_add (h α hα) (h β hβ))).trans hbc
  have hrem (i : SourceRGRawSourceIndex) : ‖remainder i‖ ≤ B := by
    refine (pi_norm_le_iff_of_nonneg hB).mpr fun w => (pi_norm_le_iff_of_nonneg hB).mpr fun w' => ?_
    obtain ⟨k, α, x⟩ := i
    by_cases h : k + jetWordOrder α = 0
    · have he : k = 0 := by omega
      subst k
      by_cases hx : x = 0
      · simpa only [remainder, hmsosSampledSourceLocalRemainderColumn, dite_eq_left h, ite_eq_left hx,
          norm_zero] using hB
      · have hα : jetWordOrder α = 0 := by omega
        let R := 2 * ‖jetAdaptedMomentumInverse D‖ * s
        have hR : 0 ≤ R := by dsimp only [R]; positivity [H.control.scale_pos]
        obtain ⟨hsum, hb⟩ := hmsosSampledOneSourceQuadraticLocalSeries_of_rows O hcausal hnorm hnormSmall
          j hρ hdegree hsmall H.line_nonneg hR hL α hα x hx ![jetBlackLabel w, jetWhiteLabel w']
          H.control hs (mul_le_mul_of_nonneg_right H.inverse_bound H.control.scale_pos.le)
          H.displacement hV hVbound H.selected
        have hh' : ‖hmsosSampledSourceQuadraticLocalBranchColumn g ζ κ ρ s V.value α x w w'‖ ≤
            b₂ * O.dBeta :=
          (norm_tsum_le_tsum_norm hsum).trans (hb.trans_eq (by dsimp only [b₂]; ring))
        have hout : ‖remainder ⟨0, α, x⟩ w w'‖ ≤ b₂ * O.dBeta := by
          simpa only [remainder, hmsosSampledSourceLocalRemainderColumn, dite_eq_left h,
            ite_eq_right hx, cast_eq] using hh'
        exact hout.trans hB₂
    · obtain ⟨hsum, hb⟩ := hmsosSampledOneSourceLocalNonmarginalColumn_of_budget O hcausal hnorm
        hnormSmall j hρ hdegree hsmall' H.control hV hVbound ⟨k, α, x⟩ h w w'
      simpa only [remainder, hmsosSampledSourceLocalRemainderColumn, dite_eq_right h,
        hmsosSampledSourceLocalBranchColumn] using
        ((norm_tsum_le_tsum_norm hsum).trans hb).trans hB₁
  exact sourceRGRawSourceProductOperator_of_columnBounds contact remainder hB hcontact hrem

end TiltedIsing.Impl.RG
