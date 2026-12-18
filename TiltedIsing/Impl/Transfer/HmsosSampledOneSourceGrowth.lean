-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContact
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import Mathlib.Tactic

/-! # One-source blocks on the causal sampled bulk output -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Data for the projected positive contractions at one marked direction.
The local projection uses the actual raw derivative. The other projection
uses representatives of the outgoing low-field tests. Single-child
contractions on quadratic inputs give only a scalar. Branching retains
the small ordinary-endpoint factor (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
structure HmsosSampledOneSourceContractionsAt
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (κ ρ C : ℝ) where
  origin : ℤ × ℤ
  state : ℕ → SourceRGRawSourceSpace
  representative : ℕ → SourceRGRawKernel
  representative_coordinate : ∀ j i,
    state j i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      representative j (2 * i.1 + 2) i.2.1 i.2.2
  actual_rows : ∀ (j k : ℕ) (α : Fin (2 * k + 2) → JetLeg),
    Summable (sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a (2 * k + 2) α)
  representative_pairing : ∀ (j k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
    (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
    let actual : SourceRGRawKernel := fun n α x =>
      sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ j) a n α (fun l => x l + origin)
    let ψ := sourceRGRawOutgoingLowTest φ
    (∀ α, Summable (fun x => actual (2 * k + 2) α x * ψ α x) ∧
      Summable (fun x => representative j (2 * k + 2) α x * ψ α x)) ∧
    (∑ α : Fin (2 * k + 2) → JetLeg, ∑' x, actual (2 * k + 2) α x * ψ α x) =
      ∑ α : Fin (2 * k + 2) → JetLeg, ∑' x, representative j (2 * k + 2) α x * ψ α x
  bare : SourceRGRawKernel
  bareState : SourceRGRawSourceSpace
  bare_coordinate : ∀ i,
    bareState i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell 0) i : ℂ) *
      bare (2 * i.1 + 2) i.2.1 i.2.2
  bare_quadratic : ∀ n, n ≠ 2 → ∀ α x, bare n α x = 0
  bare_bound : ‖bareState‖ ≤ C
  initial_difference : ‖state 0 - bareState‖ ≤ C * O.dBeta
  contracted_derivative : ∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
    O.prescribedHistory O.initialInteraction δ₀ a j
  selfLocal : ℕ → SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ)
  selfRemainder : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace
  branchLocal : ℕ → ((Fin 2 → Fin 2 → ℂ) × SourceRGRawSourceSpace) →L[ℂ] (Fin 2 → Fin 2 → ℂ)
  branchRemainder : ℕ → ((Fin 2 → Fin 2 → ℂ) × SourceRGRawSourceSpace) →L[ℂ] SourceRGRawSourceSpace
  self_quadratic : ∀ j v, (∀ i, i.1 ≠ 0 → v i = 0) →
    selfLocal j v = 0 ∧ selfRemainder j v = 0
  self_bound : ∀ j, ‖selfLocal j‖ ≤ C ∧ ‖selfRemainder j‖ ≤ 1 / 64
  branch_bound : ∀ j, ‖branchLocal j‖ ≤ C * O.dBeta ∧ ‖branchRemainder j‖ ≤ C * O.dBeta
  local_projection : ∀ j,
    let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
    let U := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a
    let mark := sourceRGRawMarkedContraction (sourceRGPairing D O.normalizedShells j)
      (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j).value U
    (O.prescribedHistory.normalization j)⁻¹ • sourceRGRawBilinearReadout mark =
      selfLocal j (state j) + branchLocal j (Γ j, state j)
  remainder_projection : ∀ j i,
    let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
    let carry := sourceRGRawNormalize (O.prescribedHistory.normalization j) (representative j)
    state (j + 1) i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
        carry (2 * i.1 + 2) i.2.1 i.2.2 +
      (selfRemainder j (state j) + branchRemainder j (Γ j, state j)) i

private theorem sampledOneSourceRate_lt : (19 / 32 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hpos : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hpow : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  by_contra! h
  have hp := pow_le_pow_left₀ hpos h (4 : ℕ)
  rw [hpow] at hp
  norm_num at hp

private theorem sourceFreeRemainderTrajectory_quadratic
    (H : JetKernelPrescribedHistory) (bare : SourceRGRawKernel)
    (hbare : ∀ n, n ≠ 2 → ∀ α x, bare n α x = 0) (j : ℕ) :
    ∀ n, n ≠ 2 → ∀ α x,
      sourceRGRawFreeRemainderTrajectory H (sourceRGRawMarginalRemainder bare) j n α x = 0 := by
  induction j with
  | zero =>
    intro n hn α x
    simp [sourceRGRawFreeRemainderTrajectory, sourceRGRawMarginalRemainder, hn, hbare n hn]
  | succ j ih =>
    intro n hn α x
    simp [sourceRGRawFreeRemainderTrajectory, sourceRGRawNormalize, ih n hn]

private theorem sampledOneSource_norm_comp_le
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) (I : U →L[ℂ] V) (hI : ‖I‖ ≤ 1) :
    ‖L.comp I‖ ≤ ‖L‖ :=
  (ContinuousLinearMap.opNorm_comp_le L I).trans
    (mul_le_of_le_one_right (norm_nonneg _) hI)

private theorem sampledOneSource_branch_apply_le
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) (I : U →L[ℂ] V) (hI : ‖I‖ ≤ 1) (v : U)
    {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (j : ℕ)
    (hL : ‖L‖ ≤ C * d) (hv : ‖v‖ ≤ (19 / 32 : ℝ) ^ j * C) :
    ‖L (I v)‖ ≤ (C + C ^ 2) * d * (19 / 32 : ℝ) ^ j := by
  have hL' : ‖L.comp I‖ ≤ C * d := (sampledOneSource_norm_comp_le L I hI).trans hL
  calc
    _ ≤ ‖L.comp I‖ * ‖v‖ := (L.comp I).le_opNorm v
    _ ≤ (C * d) * ((19 / 32 : ℝ) ^ j * C) :=
      mul_le_mul hL' hv (norm_nonneg v) (mul_nonneg hC hd)
    _ = C ^ 2 * d * (19 / 32 : ℝ) ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hd) (by positivity)

/-- Construct the differentiated step blocks and free trajectory from the
physical contraction projections. Only the branching maps contribute to
the free-carry defect and local readout. The output rate is fixed and the
output coefficient depends only on the supplied common bound C
(Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceGrowth_of_contractions
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) {κ ρ K C : ℝ}
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hdecay : O.dBeta ≤ 1) (hsmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hC : 1 ≤ C)
    (hbranch : C * O.dBeta ≤ 1 / 128)
    (hinitial : ‖coefficientRgPhysicalSourceReadout D O δ₀ a 0‖ ≤ C)
    (hδ₀ : ∀ n α x, DifferentiableAt ℂ (fun t : ℂ => δ₀ (t • a) n α x) 0)
    (A : HmsosSampledOneSourceContractionsAt D O δ₀ a κ ρ C) :
    ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O δ₀ a κ ρ
      K (C + C ^ 2) (19 / 32) blocks state free := by
  let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
  let E := Fin 2 → Fin 2 → ℂ
  let X := SourceRGRawSourceSpace
  let loc : E →L[ℂ] E × X := ContinuousLinearMap.inl ℂ E X
  let rem : X →L[ℂ] E × X := ContinuousLinearMap.inr ℂ E X
  have hd : 0 ≤ O.dBeta := by
    rw [O.dBeta_eq]
    positivity [O.movingConstant_pos]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hC' : C ≤ C + C ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hC₂ : C ≤ C ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hC hC₀
  have hcarry j := O.sourceAnchoredCarryOperator_of_causal hcausal hnorm hsmall
    (le_refl (0 : ℝ)) hκ hρ.le j
  dsimp only at hcarry
  choose T hT hTcoord using hcarry
  obtain ⟨_, free, hfree₀, hfree, _, hfreeNorm⟩ := O.sourceFreeRemainderChart_of_initialState
    hcausal hnorm hsmall (le_refl (0 : ℝ)) hκ hρ.le A.bare A.bareState A.bare_coordinate
  have hfreeStep j : T j (free j) = free (j + 1) := by
    apply Subtype.ext
    funext i
    exact (hTcoord j (free j) _ (hfree j) i).trans (hfree (j + 1) i).symm
  have hfreeQuad j : ∀ i : SourceRGRawSourceIndex, i.1 ≠ 0 → free j i = 0 := by
    intro i hi
    rw [hfree j i, sourceFreeRemainderTrajectory_quadratic _ _ A.bare_quadratic j
      _ (by omega), mul_zero]
  let S : SourceFlowBlocks E X :=
    { ζ := fun j => (O.prescribedHistory.normalization j)⁻¹
      α := fun j => (A.branchLocal j).comp loc
      b := fun j => A.selfLocal j + (A.branchLocal j).comp rem
      c := fun j => (A.branchRemainder j).comp loc
      t := fun j => T j + (A.selfRemainder j + (A.branchRemainder j).comp rem) }
  have hloc : ‖loc‖ ≤ 1 := norm_inl_le_one
  have hrem : ‖rem‖ ≤ 1 := norm_inr_le_one
  have hreadout := coefficientRgPhysicalSourceReadoutInputs_of_summableRows D O δ₀ a
    (O.prescribedNormalization_ne_zero_of_causal hcausal hnorm (hsmall.trans (by norm_num)))
    hδ₀ A.contracted_derivative (fun j => A.actual_rows j 0)
  have hstep : S.Solves Γ A.state := by
    intro j
    have hpair : ((Γ j, A.state j) : E × X) = loc (Γ j) + rem (A.state j) := by
      simp [loc, rem]
    have hlocal := coefficientRgPhysicalSourceReadout_succ_of_inputs
      D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ a hreadout j
    have hread := A.local_projection j
    dsimp only at hread
    refine ⟨?_, ?_⟩
    · have hread' : Γ (j + 1) = (O.prescribedHistory.normalization j)⁻¹ • Γ j +
          (A.selfLocal j (A.state j) + A.branchLocal j (Γ j, A.state j)) := by
        rw [← hread]
        funext w w'
        simpa only [Γ, coefficientRgPhysicalSourceReadout, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_add] using hlocal w w'
      rw [hread', hpair, map_add]
      simp only [S, ContinuousLinearMap.comp_apply, add_apply]
      abel
    · have hproj : A.state (j + 1) = T j (A.state j) +
          (A.selfRemainder j (A.state j) + A.branchRemainder j (Γ j, A.state j)) := by
        apply Subtype.ext
        funext i
        have hi := A.remainder_projection j i
        dsimp only at hi
        rw [← hTcoord j (A.state j) (A.representative j) (A.representative_coordinate j) i] at hi
        exact hi
      rw [hproj, hpair, map_add]
      simp only [S, ContinuousLinearMap.comp_apply, add_apply]
      abel
  have hfreeNorm' j : ‖free j‖ ≤ (19 / 32 : ℝ) ^ j * C := by
    refine (hfreeNorm j).trans (mul_le_mul ?_ A.bare_bound (norm_nonneg _) (by positivity))
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  refine ⟨S, A.state, free, ⟨hcausal, hnorm, ⟨hd, hdecay, hsmall.trans (by norm_num)⟩,
    ⟨hC.trans hC', by norm_num, sampledOneSourceRate_lt⟩, ?_, fun _ => rfl,
    hstep, hinitial.trans hC', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨A.origin, fun j => ?_⟩
    exact sourceRGRawMarkedRepresentative_of_centeredPairing D j A.origin _ (A.representative j)
      hκ hρ (A.state j) (A.representative_coordinate j) (A.actual_rows j) (A.representative_pairing j)
  · intro j
    exact ((sampledOneSource_norm_comp_le (A.branchLocal j) loc hloc).trans (A.branch_bound j).1).trans
      (mul_le_mul_of_nonneg_right hC' hd)
  · intro j
    exact ((sampledOneSource_norm_comp_le (A.branchRemainder j) loc hloc).trans (A.branch_bound j).2).trans
      (mul_le_mul_of_nonneg_right hC' hd)
  · intro j
    refine (norm_add_le _ _).trans (add_le_add (A.self_bound j).1
      ((sampledOneSource_norm_comp_le (A.branchLocal j) rem hrem).trans ((A.branch_bound j).1.trans ?_)))
    exact (mul_le_of_le_one_right hC₀ hdecay).trans hC₂
  · intro j
    refine (norm_add_le _ _).trans ((add_le_add (hT j)
      ((norm_add_le _ _).trans (add_le_add (A.self_bound j).2
        ((sampledOneSource_norm_comp_le (A.branchRemainder j) rem hrem).trans ((A.branch_bound j).2.trans hbranch))))).trans ?_)
    norm_num
  · rw [hfree₀]
    exact A.initial_difference.trans (mul_le_mul_of_nonneg_right hC' hd)
  · intro j
    simp only [S, add_apply, ContinuousLinearMap.comp_apply,
      hfreeStep j, (A.self_quadratic j (free j) (hfreeQuad j)).2, zero_add, add_sub_cancel_left]
    exact sampledOneSource_branch_apply_le (A.branchRemainder j) rem hrem (free j)
      hC₀ hd j (A.branch_bound j).2 (hfreeNorm' j)
  · intro j
    simp only [S, add_apply, ContinuousLinearMap.comp_apply,
      (A.self_quadratic j (free j) (hfreeQuad j)).1, zero_add]
    exact sampledOneSource_branch_apply_le (A.branchLocal j) rem hrem (free j)
      hC₀ hd j (A.branch_bound j).1 (hfreeNorm' j)

end TiltedIsing.Impl.RG
