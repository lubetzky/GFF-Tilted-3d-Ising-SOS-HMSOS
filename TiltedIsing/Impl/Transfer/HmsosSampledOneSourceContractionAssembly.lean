-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceGrowth
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCarryOperator
import Mathlib.Tactic

/-! # Iteration of the tested one-source step on one sampled member -/

public section

namespace TiltedIsing.Impl.RG

local notation "E" => (Fin 2 → Fin 2 → ℂ)
local notation "X" => SourceRGRawSourceSpace

/-- The centered representative and its state at one scale. The
outgoing tests are those of the running physical derivative. -/
structure HmsosSampledOneSourceChartAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ ρ : ℝ) (U : SourceRGRawKernel) where
  state : X
  representative : SourceRGRawKernel
  coordinate : ∀ i, state i =
    (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      representative (2 * i.1 + 2) i.2.1 i.2.2
  pairing : HmsosSampledSourceCenteredPairingAt D j U representative
  exterior : SourceRGRawExteriorField representative
  positive_even : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, representative n α x = 0

/-- An exact physical set of weighted coefficients supplies the
initial chart after restricting the representative to positive even
degrees. This restriction preserves the weighted coordinates. -/
theorem hmsosSampledOneSourceChartAt_of_exactCoordinates
    (D : AdaptedInfraredCutoffData) (j : ℕ) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (U : SourceRGRawKernel) (v : X)
    (hU : SourceRGRawExteriorField U)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      U (2 * i.1 + 2) i.2.1 i.2.2) :
    ∃ R : HmsosSampledOneSourceChartAt D j κ ρ U, R.state = v := by
  classical
  let V : SourceRGRawKernel := fun n α x => if ∃ k, n = 2 * k + 2 then U n α x else 0
  have he (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) x : V (2 * k + 2) α x = U (2 * k + 2) α x :=
    ite_eq_left ⟨k, rfl⟩
  have hV (i : SourceRGRawSourceIndex) :
      v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
        V (2 * i.1 + 2) i.2.1 i.2.2 := by rw [he, ← hv]
  have hExt : SourceRGRawExteriorField V := by
    refine ⟨fun n α x π => ?_, fun n α x hc => ?_⟩
    · by_cases h : ∃ k, n = 2 * k + 2
      · simp only [V, ite_eq_left h, hU.1 n α x π]
      · simp only [V, ite_eq_right h, mul_zero]
    · simp only [V, hU.2 n α x hc, ite_self]
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  refine ⟨⟨v, V, hV, ?_, hExt, ?_⟩, rfl⟩
  · intro k R φ _ _
    exact sourceRGRawOutgoingLowTest_pairing_of_weightedCoordinates hκ hρ hs U V v hv hV k φ
  · intro n hn α x
    exact ite_eq_right (fun ⟨k, hk⟩ => hn k hk)

/-- Bounded single-child and branching blocks, with their exact action
on any incoming state that represents the physical source. The maps
are chosen at the sampled member and scale before the incoming state
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
structure HmsosSampledOneSourceProjectedBlocksAt
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (origin : ℤ × ℤ) (κ ρ C : ℝ) where
  selfLocal : ℕ → X →L[ℂ] E
  selfRemainder : ℕ → X →L[ℂ] X
  branchLocal : ℕ → (E × X) →L[ℂ] E
  branchRemainder : ℕ → (E × X) →L[ℂ] X
  self_quadratic : ∀ j v, (∀ i, i.1 ≠ 0 → v i = 0) → selfLocal j v = 0 ∧ selfRemainder j v = 0
  self_bound : ∀ j, ‖selfLocal j‖ ≤ C ∧ ‖selfRemainder j‖ ≤ 1 / 64
  branch_bound : ∀ j, ‖branchLocal j‖ ≤ C * O.dBeta ∧ ‖branchRemainder j‖ ≤ C * O.dBeta
  projected : ∀ j,
    let U := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a
    let Uc : SourceRGRawKernel := fun n α x => U n α (fun l => x l + origin)
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a j
    ∀ R : HmsosSampledOneSourceChartAt D j κ ρ Uc,
      ζ⁻¹ • sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value U) =
        selfLocal j R.state + branchLocal j (Γ, R.state) ∧
      ∃ K : SourceRGRawKernel,
        HmsosSampledSourceCenteredPairingAt D (j + 1)
          (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g (V.recenterSource origin).value Uc)) K ∧
        (∀ i, (selfRemainder j R.state + branchRemainder j (Γ, R.state)) i =
          (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
            K (2 * i.1 + 2) i.2.1 i.2.2) ∧
        SourceRGRawExteriorField K ∧
        ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, K n α x = 0

set_option backward.isDefEq.respectTransparency false in
/-- Instantiate the running contraction packet from the chart at zero
and the tested single-shell action. Pairings, weighted coordinates and
exterior identities are carried together, at the same marked origin
and the same fixed source weight at every scale
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceContractions_of_projectedBlocks
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow K κ ρ C : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (origin : ℤ × ℤ)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hsmall : K * O.dBeta ^ 2 ≤ 1 / 32) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (A : HmsosSampledOneSourceProjectedBlocksAt D O δ₀ a origin κ ρ C)
    (hδ : ∀ j n α x, DifferentiableAt ℂ (fun t : ℂ =>
      sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀
        j (t • a) n α x) 0)
    (hderiv : ∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j)
    (hrows : ∀ j k α, Summable (sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a (2 * k + 2) α))
    (bare : SourceRGRawKernel) (bareState : X)
    (hbare : ∀ i, bareState i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell 0) i : ℂ) *
      bare (2 * i.1 + 2) i.2.1 i.2.2)
    (hbareDeg : ∀ n, n ≠ 2 → ∀ α x, bare n α x = 0) (hbareBound : ‖bareState‖ ≤ C) :
    let U (j : ℕ) : SourceRGRawKernel := fun n α x => sourceRGRawOneSource
      (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ j)
      a n α (fun l => x l + origin)
    ∀ R₀ : HmsosSampledOneSourceChartAt D 0 κ ρ (U 0),
      ‖R₀.state - bareState‖ ≤ C * O.dBeta →
      Nonempty (HmsosSampledOneSourceContractionsAt D O δ₀ a κ ρ C) := by
  classical
  intro U R₀ hinit
  have hcarry j := O.sourceAnchoredCarryOperator_of_causal hflow hnorm hsmall
    (le_refl (0 : ℝ)) hκ hρ j
  dsimp only at hcarry
  choose T hTbound hT using hcarry
  let chart (j : ℕ) := HmsosSampledOneSourceChartAt D j κ ρ (U j)
  let ζ := O.prescribedHistory.normalization
  let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
  let step (j : ℕ) (R : chart j) : chart (j + 1) := by
    let B := sourceRGRawNormalize (ζ j) (sourceRGRawMarkedContraction
      (sourceRGPairing D O.normalizedShells j)
      (JetKernel.recenterSource
        (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j) origin).value (U j))
    let v := A.selfRemainder j R.state + A.branchRemainder j (Γ j, R.state)
    let K := (A.projected j R).2.choose
    obtain ⟨hpair, hcoord, hext, hdeg⟩ := (A.projected j R).2.choose_spec
    have h := hmsosSampledSourceCenteredPairingAt_succ_of_exteriorContractedRepresentative
      D j (ζ j) (U j) R.representative B K R.pairing hpair κ ρ (T j R.state) v
      (hT j _ _ R.coordinate) hcoord R.exterior hext R.positive_even hdeg
    have hstep : U (j + 1) = sourceRGRawAdd (sourceRGRawNormalize (ζ j) (U j)) B := by
      have he : U (j + 1) = sourceRGRawNormalize (ζ j) (sourceRGRawAdd (U j)
          (sourceRGRawMarkedContraction (sourceRGPairing D O.normalizedShells j)
            (JetKernel.recenterSource
              (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j)
              origin).value (U j))) :=
        sourceRGRawOneSource_centered_succ_of_contractedDerivative D O.normalizedShells
          O.prescribedHistory O.initialInteraction δ₀ a j origin (hδ j) (hderiv j)
      rw [he]
      funext n α x
      simp only [B, sourceRGRawNormalize, sourceRGRawAdd, mul_add]
    exact ⟨T j R.state + v, sourceRGRawAdd (sourceRGRawNormalize (ζ j) R.representative) K,
      h.2.1, hstep.symm ▸ h.1, h.2.2.1, h.2.2.2⟩
  let R (j : ℕ) : chart j := Nat.rec R₀ step j
  refine ⟨{
    origin := origin
    state := fun j => (R j).state
    representative := fun j => (R j).representative
    representative_coordinate := fun j => (R j).coordinate
    actual_rows := hrows
    representative_pairing := fun j => (R j).pairing
    bare := bare
    bareState := bareState
    bare_coordinate := hbare
    bare_quadratic := hbareDeg
    bare_bound := hbareBound
    initial_difference := hinit
    contracted_derivative := hderiv
    selfLocal := A.selfLocal
    selfRemainder := A.selfRemainder
    branchLocal := A.branchLocal
    branchRemainder := A.branchRemainder
    self_quadratic := A.self_quadratic
    self_bound := A.self_bound
    branch_bound := A.branch_bound
    local_projection := fun j => (A.projected j (R j)).1
    remainder_projection := ?_ }⟩
  intro j i
  change T j (R j).state i + (A.selfRemainder j (R j).state +
      A.branchRemainder j (Γ j, (R j).state)) i = _
  rw [hT j _ _ (R j).coordinate]

/-- The per-edge growth conclusion in the sampled bulk wrapper.
The source chart weights are fixed independently of the matched
history weights. The support-indexed Taylor radius is chosen in the
other conjunct of the wrapper (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceGrowthAt_of_projectedBlocks
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow K κSource ρSource C : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (e : CoefficientRgEdge) (origin : ℤ × ℤ)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hdecay : O.dBeta ≤ 1) (hsmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κSource) (hρ : 0 < ρSource) (hC : 1 ≤ C)
    (hbranch : C * O.dBeta ≤ 1 / 128) :
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) kernel D.shell.p
    let a : CoefficientRgFiniteSource {e} := fun _ => 1
    let U₀ : SourceRGRawKernel := fun n α x =>
      sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ 0) a n α (fun l => x l + origin)
    ‖coefficientRgPhysicalSourceReadout D O δ₀ a 0‖ ≤ C →
    HmsosSampledOneSourceProjectedBlocksAt D O δ₀ a origin κSource ρSource C →
    (∀ j n α x, DifferentiableAt ℂ (fun t : ℂ =>
      sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀
        j (t • a) n α x) 0) →
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j) →
    (∀ j k α, Summable (sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a (2 * k + 2) α)) →
    ∀ (bare : SourceRGRawKernel) (bareState : X),
      (∀ i, bareState i =
        (sourceRGRawAnchoredRemainderWeight 0 κSource ρSource (infraredScale D.shell 0) i : ℂ) *
          bare (2 * i.1 + 2) i.2.1 i.2.2) →
      (∀ n, n ≠ 2 → ∀ α x, bare n α x = 0) → ‖bareState‖ ≤ C →
      ∀ R₀ : HmsosSampledOneSourceChartAt D 0 κSource ρSource U₀,
        ‖R₀.state - bareState‖ ≤ C * O.dBeta →
    ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O
      δ₀ a κSource ρSource K (C + C ^ 2) (19 / 32) blocks state free := by
  intro δ₀ a U₀ hinitial A hδ hderiv hrows bare bareState hbare hdeg hbound R₀ hdefect
  obtain ⟨B⟩ := hmsosSampledOneSourceContractions_of_projectedBlocks
    D O δ₀ a origin hflow hnorm hsmall hκ hρ.le A hδ hderiv hrows bare bareState hbare hdeg hbound R₀ hdefect
  exact hmsosSampledOneSourceGrowth_of_contractions
    D O δ₀ a hflow hnorm hdecay hsmall hκ hρ hC hbranch hinitial (hδ 0) B

end TiltedIsing.Impl.RG
