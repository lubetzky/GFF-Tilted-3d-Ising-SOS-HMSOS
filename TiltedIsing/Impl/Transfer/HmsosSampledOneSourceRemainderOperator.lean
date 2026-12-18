-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBranchOperator
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticColumnUniform
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceUncenteredState
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticBranchState
import Mathlib.Tactic

/-! # Remainder branching in the sampled one-source chart -/

public section

namespace TiltedIsing.Impl.RG

/-- The signed outgoing coefficients of a branch with an uncentered
marked input. The coefficients include the arity factorial and the
successor scale normalization (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] def HmsosSampledSourceUncenteredBranchColumn
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V U : SourceRGRawKernel) (v : SourceRGRawSourceSpace) : Prop :=
  let Q (z : HmsosSampledSourceBranchIndex) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
  let T := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U
  Summable (fun z => ‖T z‖) ∧
    ∀ i, v i = ∑' z : Σ z : HmsosSampledSourceBranchIndex, Q z, T ⟨z.1, z.2, i⟩

set_option backward.isDefEq.respectTransparency false in
/-- The signed outgoing coefficients of a centered zero-jet quadratic
branch. The representatives agree with the full signed contractions
on the outgoing adapted low tests (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] def HmsosSampledSourceQuadraticBranchColumn
    (D : AdaptedInfraredCutoffData) (j : ℕ) (g : JetKernelOneStepPairingData D.shell.p) (ζ : ℂ)
    (κ ρ : ℝ) (V U : SourceRGRawKernel) (v : SourceRGRawSourceSpace) : Prop :=
  let s := infraredScale D.shell j
  let I := HmsosSampledSourceBranchIndex
  let valid (z : I) := z.2.2 z.2.1 = 2 ∧ ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
  let Q (z : I) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
  ∃ raw : (z : {z : I // valid z}) → (q : Q z.val) →
      (Fin q.datum.external → JetLeg) → (Fin q.datum.external → ℤ × ℤ) → ℂ,
    (∀ (z : {z : I // valid z}) (q : Q z.val),
      SourceRGBilinearOutgoingRepresents D j g q.datum z.val.2.1
      (finCongr (by
        rw [q.datum.length]
        change 2 = z.val.2.2 z.val.2.1 - 2 + 2
        rw [z.property.1]))
      (Function.update (fun _ : Fin (z.val.1 + 2) => V) z.val.2.1 U) (raw z q)) ∧
    let Fiber (z : {z : I // valid z}) := Σ q : Q z.val,
      (Fin (2 * q.orderExcess + 2) → JetLeg) × (Fin (2 * q.orderExcess + 2) → ℤ × ℤ)
    let F (u : Σ z : {z : I // valid z}, Fiber z) :=
      sourceRGBilinearOutgoingTerm (raw u.1 u.2.1) ζ κ ρ s u.2.1.orderExcess u.2.2
    Summable F ∧ ∀ i, v i = ∑' z : Σ z : {z : I // valid z}, Q z.val,
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
        sourceRGRawNormalizedSector ζ (raw z.1 z.2) (2 * i.1 + 2) i.2.1 i.2.2

/-- Each zero-jet local matrix entry is carried by two opposite
ordered contacts. -/
@[expose] def sourceRGRawBlackWhiteContactOrder (a b : Fin 2) (rev : Bool) : Fin 2 → JetLeg :=
  if rev then ![(jetWhiteLabel b, JetMultiIndex.zero), (jetBlackLabel a, JetMultiIndex.zero)]
  else ![(jetBlackLabel a, JetMultiIndex.zero), (jetWhiteLabel b, JetMultiIndex.zero)]

private theorem sourceRGRawBlackWhiteContactOrder_order (a b : Fin 2) (rev : Bool) :
    jetWordOrder (sourceRGRawBlackWhiteContactOrder a b rev) = 0 := by
  cases rev <;> simp [sourceRGRawBlackWhiteContactOrder, jetWordOrder, Fin.sum_univ_two,
    JetMultiIndex.order, JetMultiIndex.zero]

set_option backward.isDefEq.respectTransparency false in
/-- Construct the remainder branching operator on the centered chart.
The contact, nonmarginal and centered quadratic columns all carry the
same ordinary factor at the independent source weight. The
geometric cap and the operator prefactor precede the matched member
and shell (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceRemainderBranchOperator_of_uniformShellRows
    {M J L : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hL : 0 ≤ L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ → ∃ B : ℝ, 0 < B ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ {κFlow ρFlow K ρ c₁ cΓ C A : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
    O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    0 < ρ → 16 * Real.sqrt cΓ ≤ ρ → (max C c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 →
    0 ≤ A → ∀ j,
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    HmsosSampledCenteredSourceShell D j g κ c₁ cΓ C L →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ A * O.dBeta →
    let E := Fin 2 → Fin 2 → ℂ
    ∃ (contact : Fin 2 → Fin 2 → Bool → SourceRGRawSourceSpace)
      (column : SourceRGRawSourceIndex → SourceRGRawSourceSpace)
      (T : (E × SourceRGRawSourceSpace) →L[ℂ] SourceRGRawSourceSpace),
      ‖T‖ ≤ 5 * (2 * (B * (c₁ / cΓ) * A * ρ ^ 2) + 2 * B * (c₁ / cΓ) * A +
        (2 * B * (max C c₁ / cΓ) * A) * (4 * Real.exp 1 * Real.sqrt 2)) * O.dBeta ∧
      (∀ a b rev, HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V.value
        (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b rev)) (contact a b rev)) ∧
      (∀ i, i.1 + jetWordOrder i.2.1 ≠ 0 → HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s
        V.value (sourceRGRawWeightedCoordinateKernel κ ρ s i) (column i)) ∧
      (∀ (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ), jetWordOrder α = 0 → x ≠ 0 →
        HmsosSampledSourceQuadraticBranchColumn D j g ζ κ ρ V.value
          (sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩) (column ⟨0, α, x⟩)) ∧
      (∀ (α : Fin 2 → JetLeg), jetWordOrder α = 0 → column ⟨0, α, 0⟩ = 0) ∧
      ∀ (γ : E) (v : SourceRGRawSourceSpace), HasSum (fun i => v i • column i)
        (T (γ, v) - ∑ a, ∑ b, γ a b • (contact a b false - contact a b true)) := by
  classical
  obtain ⟨κ₀, hκ₀, hquadratic⟩ := hmsosSampledOneSourceQuadraticSeries_of_uniformShellRows hM hJ hL
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκcap
  obtain ⟨B₀, hB₀, hcontact⟩ := hmsosSampledOneSourceContactRemainder_of_budget hκ
  obtain ⟨B₁, hB₁, hnonmarginal⟩ := hmsosSampledOneSourceNonmarginalRemainder_of_budget hκ
  obtain ⟨B₂, hB₂, hquad⟩ := hquadratic hκ hκcap
  let B := max B₀ (max B₁ B₂)
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  have hle₀ : B₀ ≤ B := le_max_left _ _
  have hle₁ : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro D hDM hDJ hcut κFlow ρFlow K ρ c₁ cΓ C A O hcausal hnorm hnormSmall
    hρ hdegree hsmall hA j s ζ g V H hV hVbound E
  have hd : 0 ≤ O.dBeta := by rw [O.dBeta_eq]; positivity [O.movingConstant_pos]
  have hl : 0 ≤ c₁ / cΓ := div_nonneg H.control.line_pos.le H.control.gram_pos.le
  have hlle : c₁ / cΓ ≤ max C c₁ / cΓ :=
    div_le_div_of_nonneg_right (le_max_right _ _) H.control.gram_pos.le
  have hl' : 0 ≤ max C c₁ / cΓ := hl.trans hlle
  have hsmall' : (c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hlle (mul_nonneg hA hd)).trans hsmall
  let b₀ (b : ℝ) := b * (c₁ / cΓ) * A * ρ ^ 2
  let b₁ (b : ℝ) := 2 * b * (c₁ / cΓ) * A
  let b₂ (b : ℝ) := (2 * b * (max C c₁ / cΓ) * A) * (4 * Real.exp 1 * Real.sqrt 2)
  have hb₀ : 0 ≤ b₀ B := by dsimp only [b₀]; positivity
  have hb₁ : 0 ≤ b₁ B := by dsimp only [b₁]; positivity
  have hb₂ : 0 ≤ b₂ B := by dsimp only [b₂]; positivity
  have hb₀le : b₀ B₀ ≤ b₀ B := by
    dsimp only [b₀]
    gcongr
  have hb₁le : b₁ B₁ ≤ b₁ B := by
    dsimp only [b₁]
    gcongr
  have hb₂le : b₂ B₂ ≤ b₂ B := by
    dsimp only [b₂]
    gcongr
  have hContact (a b : Fin 2) (rev : Bool) : ∃ v : SourceRGRawSourceSpace,
      ‖v‖ ≤ b₀ B * O.dBeta ∧ HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V.value
        (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b rev)) v := by
    let α := sourceRGRawBlackWhiteContactOrder a b rev
    let U := sourceRGRawContactColumn α
    obtain ⟨hSum, hBound⟩ := hcontact O hcausal hnorm hnormSmall hρ hdegree hsmall' j
      α (sourceRGRawBlackWhiteContactOrder_order a b rev) H.control hV hVbound
    obtain ⟨v, hv, hcoord⟩ := hmsosSampledSourceUncenteredBranchState_of_seriesMass g ζ κ ρ s V.value U hSum
    exact ⟨v, (hv.trans hBound).trans (mul_le_mul_of_nonneg_right hb₀le hd), hSum, hcoord⟩
  choose contact hcontactNorm hcontactCoord using hContact
  have hNonmarginal (i : SourceRGRawSourceIndex) (hi : i.1 + jetWordOrder i.2.1 ≠ 0) :
      ∃ v : SourceRGRawSourceSpace, ‖v‖ ≤ b₁ B * O.dBeta ∧
        HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V.value
          (sourceRGRawWeightedCoordinateKernel κ ρ s i) v := by
    let U := sourceRGRawWeightedCoordinateKernel κ ρ s i
    obtain ⟨hSum, hBound⟩ := hnonmarginal O hcausal hnorm hnormSmall hρ hdegree hsmall' j i hi
      H.control hV hVbound
    obtain ⟨v, hv, hcoord⟩ := hmsosSampledSourceUncenteredBranchState_of_seriesMass g ζ κ ρ s V.value U hSum
    exact ⟨v, (hv.trans hBound).trans (mul_le_mul_of_nonneg_right hb₁le hd), hSum, hcoord⟩
  choose nonmarginal hnonmarginalNorm hnonmarginalCoord using hNonmarginal
  have hCentered (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) (hα : jetWordOrder α = 0) (hx : x ≠ 0) :
      ∃ v : SourceRGRawSourceSpace, ‖v‖ ≤ b₂ B * O.dBeta ∧
        HmsosSampledSourceQuadraticBranchColumn D j g ζ κ ρ V.value
          (sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩) v := by
    obtain ⟨raw, hpair, hSum, hBound⟩ := hquad D hDM hDJ hcut O hcausal hnorm hnormSmall hρ hdegree
      hsmall j α hα x hx H hV hVbound
    let I := HmsosSampledSourceBranchIndex
    let valid (z : I) := z.2.2 z.2.1 = 2 ∧ ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
    let Q (z : I) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
    let J' := Σ z : {z : I // valid z}, Q z.val
    let n (z : J') := z.2.datum.external
    let k (z : J') := z.2.orderExcess
    let F (z : J') := raw z.1 z.2
    let X (l : ℕ) := (Fin (2 * l + 2) → JetLeg) × (Fin (2 * l + 2) → ℤ × ℤ)
    let Ψ : (Σ z : J', X (k z)) ≃ (Σ z : {z : I // valid z}, Σ q : Q z.val, X q.orderExcess) :=
      { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    let mass (z : Σ a : J', X (k a)) := sourceRGBilinearOutgoingTerm (F z.1) ζ κ ρ s (k z.1) z.2
    have hSum' : Summable mass := Ψ.summable_iff.mpr hSum
    have hMass : (∑' z, mass z) ≤ b₂ B₂ * O.dBeta := by
      refine (Ψ.tsum_eq _).trans_le (hBound.trans_eq ?_)
      dsimp only [b₂]
      ring
    obtain ⟨v, hv, hcoord⟩ := hmsosSampledSourceQuadraticBranchState_of_seriesMass n k
      (fun z => z.2.external_eq) F ζ hκ.le hρ H.control.scale_pos hSum'
    exact ⟨v, (hv.trans hMass).trans (mul_le_mul_of_nonneg_right hb₂le hd), raw, hpair, hSum, hcoord⟩
  choose centered hcenteredNorm hcenteredCoord using hCentered
  let column (i : SourceRGRawSourceIndex) : SourceRGRawSourceSpace :=
    match i with
    | ⟨0, α, x⟩ => if hα : jetWordOrder α = 0 then
        if hx : x = 0 then 0 else centered α x hα hx
      else nonmarginal ⟨0, α, x⟩ (by simpa using hα)
    | ⟨k + 1, α, x⟩ => nonmarginal ⟨k + 1, α, x⟩ (by simp)
  let bound := (2 * b₀ B + b₁ B + b₂ B) * O.dBeta
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hbound₀ : b₀ B * O.dBeta + b₀ B * O.dBeta ≤ bound := by
    dsimp only [bound]
    nlinarith only [mul_nonneg hb₁ hd, mul_nonneg hb₂ hd]
  have hbound₁ : b₁ B * O.dBeta ≤ bound := by
    dsimp only [bound]
    nlinarith only [mul_nonneg hb₀ hd, mul_nonneg hb₂ hd]
  have hbound₂ : b₂ B * O.dBeta ≤ bound := by
    dsimp only [bound]
    nlinarith only [mul_nonneg hb₀ hd, mul_nonneg hb₁ hd]
  have hcol (i : SourceRGRawSourceIndex) : ‖column i‖ ≤ bound := by
    obtain ⟨k, α, x⟩ := i
    cases k with
    | zero =>
      by_cases hα : jetWordOrder α = 0
      · by_cases hx : x = 0
        · simpa only [column, dite_eq_left hα, dite_eq_left hx, norm_zero] using hbound
        · simpa only [column, dite_eq_left hα, dite_eq_right hx] using
            (hcenteredNorm α x hα hx).trans hbound₂
      · simpa only [column, dite_eq_right hα] using
          (hnonmarginalNorm ⟨0, α, x⟩ (by simpa using hα)).trans hbound₁
    | succ k => exact (hnonmarginalNorm ⟨k + 1, α, x⟩ (by simp)).trans hbound₁
  obtain ⟨T, hT, haction⟩ := sourceRGRawSourceProductOperator_of_columnBounds
    (fun a b => contact a b false - contact a b true) column hbound (fun a b =>
      (norm_sub_le _ _).trans ((add_le_add (hcontactNorm a b false) (hcontactNorm a b true)).trans hbound₀)) hcol
  refine ⟨contact, column, T, hT.trans_eq (by dsimp only [bound, b₀, b₁, b₂]; ring), hcontactCoord, ?_, ?_, ?_, haction⟩
  · rintro ⟨k, α, x⟩ hi
    cases k with
    | zero =>
      have hα : jetWordOrder α ≠ 0 := by simpa using hi
      simpa only [column, dite_eq_right hα] using hnonmarginalCoord ⟨0, α, x⟩ hi
    | succ k => exact hnonmarginalCoord ⟨k + 1, α, x⟩ hi
  · intro α x hα hx
    simpa only [column, dite_eq_left hα, dite_eq_right hx] using hcenteredCoord α x hα hx
  · intro α hα
    simp [column, hα]

end TiltedIsing.Impl.RG
