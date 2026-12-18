-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowSharpForcing
public import TiltedIsing.Impl.RG.RunningCurvatureSourceNode
import Mathlib.Tactic

/-! # Critical flow with the positive endpoint budget and the tree sums -/

public section
open Filter
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG

/-- Project the initial-beta clause from the endpoint
moment budget. The budget is measured on W before Taylor subtraction. -/
theorem sourceRGInitialBetaMemory_of_uniformShortMemory_and_momentBudget
    (D : AdaptedInfraredCutoffData) (κ c₁ cΓ : {x : ℝ // 0 < x})
    (hmem : ConditionalRenormalizedTreesUniformShortMemoryStatement D κ c₁ cΓ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
      (δ : ℝ), 0 ≤ δ → δ ≤ ε.val → InitialEndpointMomentBudget W ε D.shell.dStar κ δ →
    ∀ (j : ℕ) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory),
      SourceRGHistoryBounds D κ c₁ cΓ ε.val j g H →
      ConditionalRenormalizedTreesInitialBetaMemoryStatement D g H (hp ▸ W.toJetKernel) C δ j := by
  obtain ⟨_, ε₀, C, _, hε₀, _, hC, h⟩ := hmem
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro ε he W hp δ hd hde hm j g H hH
  have hn := hm.1
  rw [initialEndpoint_degreeBudget_sum] at hn
  exact (h ε he W hp δ hd hde hn j g H hH).2.1

/-- The smallness induction for the causal scalar sequence uses only
a prefix estimate at the current integration. All ratios are then
positive, and their deviations obey the same bound. -/
theorem sourceCriticalNormalization_ratio_of_prefix_scalar_bound
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (h : let R := sourceCriticalNormalization D initial quartics
      ∀ j, (∀ k ≤ j, |R.z k| ≤ b) →
        |criticalReferenceScalarReadout D j
          (criticalReferenceUnrescaled D initial quartics R.z j)| ≤ b) :
    let R := sourceCriticalNormalization D initial quartics
    (∀ j, 0 < R.Z j) ∧ ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b := by
  let R := sourceCriticalNormalization D initial quartics
  have he (j : ℕ) : R.z (j + 1) = criticalReferenceScalarReadout D j
      (criticalReferenceUnrescaled D initial quartics R.z j) := by
    have hp (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
        criticalExtendPrefix (fun i : Fin (j + 1) => u i.val) k = u k := by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    rw [(R.step j).1]
    change criticalReferenceScalarReadout D j
      (criticalReferenceUnrescaled D initial
        (criticalExtendPrefix (fun i : Fin (j + 1) => quartics i.val))
        (criticalExtendPrefix (fun i : Fin (j + 1) => R.z i.val)) j) = _
    rw [criticalReferenceUnrescaled_congr_prefix D initial j (hp quartics) (hp R.z)]
  have hz : ∀ k, |R.z k| ≤ b := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa only [R.z_zero, abs_zero] using hb₀
      | succ j =>
        rw [he j]
        exact h j fun l hl => ih l (Nat.lt_succ_of_le hl)
  have hr := criticalReferenceNormalization_ratio_of_jet_bound R hb₁ (fun j => hz (j + 1))
  exact ⟨hr.1, hr.2.2⟩

/-- Choose the radius coefficient and the two smallness thresholds
before t and δ, using one uniform two-history constant. -/
theorem sourceCriticalFlow_thresholds_from_force_constant {C : ℝ} (hC : 0 < C) :
    ∃ c > 0, ∃ smax > 0, ∃ emax > 0,
      (1 + criticalFlowHistoryDecayConstant) * c < 1 / 4 ∧
      ∀ s ε δ t : ℝ, 0 ≤ s → s ≤ smax → 0 < ε → ε ≤ emax →
        0 ≤ δ → δ ≤ ε ^ 2 → |t| ≤ c * ε →
        0 ≤ c * ε ∧ c * ε ≤ ε ∧
        |t| + criticalFlowHistoryDecayConstant * (c * ε) ≤ ε ∧
        criticalTailConstant * (C * (δ + ε * (c * ε + s) + ε ^ 2)) ≤ (c * ε) / 2 ∧
        criticalTailConstant * (C * (ε + s + δ / ε)) ≤ 1 / 2 := by
  have hcr : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let c := 1 / (8 * (1 + criticalFlowHistoryDecayConstant))
  have hc : 0 < c := by positivity
  have hK : 0 < criticalTailConstant :=
    zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨smax, hsmax, emax, hemax, hbounds⟩ :=
    criticalTail_thresholds_of_positive_constants hc hK hC
  have hmul : (1 + criticalFlowHistoryDecayConstant) * c = 1 / 8 := by
    dsimp [c]
    field_simp
  refine ⟨c, hc, smax, hsmax, emax, hemax, by rw [hmul]; norm_num, ?_⟩
  intro s ε δ t hs hs' he he' hd hd' ht
  have hc₁ : c ≤ 1 := by
    have h := mul_nonneg hcr hc.le
    nlinarith
  refine ⟨mul_nonneg hc.le he.le, mul_le_of_le_one_left he.le hc₁, ?_, hbounds s ε δ hs hs' he he' hd hd'⟩
  calc
    _ ≤ c * ε + criticalFlowHistoryDecayConstant * (c * ε) := add_le_add ht le_rfl
    _ = ((1 + criticalFlowHistoryDecayConstant) * c) * ε := by ring
    _ ≤ ε := by rw [hmul]; linarith

/-- The actual prescribed-history ball contains a unique real solution
with the sharp decay and the tree representation at every scale.
This is the fixed-point, estimate and representation part of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The normalization-ratio estimate is a separate obligation. -/
theorem sourceCriticalFlow_sharpRepresented_of_twoHistory_and_treeStatements
    (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (hV : V.PhysicalReal) (κ ρtree : ℝ)
    {ε ρ δ C C₁ t : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2)
    (hzero : ∀ e : ℝ, 0 < e → e ≤ ε →
      SourceCausalCriticalTwoHistory D (JetKernel.zero D.shell.p)
        e 0 0 C)
    (hrep : ∀ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ →
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) →
      let H := sourceCriticalHistoryOfCoordinates t x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
      ∀ j, ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρtree j ∧
        ConditionalRenormalizedTreesSourceRepresentationStatement D g A
          (JetKernel.zero D.shell.p) κ ρtree j ∧
        ConditionalRenormalizedTreesInitialBetaMemoryStatement D g A V C₁ δ j) :
    let B := sourceSampledCausalCriticalBeta D V
    let a := δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
    let K := (2 + criticalFlowHistoryDecayConstant) * (2 * (criticalTailConstant * max C (2 * C₁)))
    ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      (∃ ℓ : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
        Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 ℓ) ∧
        (∀ j, ‖criticalHistoryQuadratic x j‖ +
          |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
          |criticalHistoryQuartic t x.2.2 j - ℓ| ≤ K * a * criticalTailRatio ^ j) ∧
        |ℓ - t| ≤ K * a) ∧
      (let H := sourceCriticalHistoryOfCoordinates t x
       let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
       let Dh := criticalHalfCutoff D
       let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
         R.z R.Z false
       let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
       ∀ j, ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρtree j) := by
  have hcr : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have ht' : |t| ≤ ε := le_trans (le_add_of_nonneg_right (mul_nonneg hcr hρ)) ht
  have hreal : SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t 0) :=
    (sourceCriticalHistoryReal_iff_coordinates t 0).mpr (by simp [CriticalTailReal])
  have hflat := sourceCriticalFlatEndpoint_le_of_treeStatements_and_twoHistory
    D V κ ρtree hε hC hC₁ hδ ht' hzero
    (hrep 0 (by simpa using hρ) hreal)
  obtain ⟨x, hx, hr, hstep, huniq, hdecay⟩ :=
    sourceCriticalFlow_decay_of_twoHistory_and_flatBound D V hV
      hε hρ hρε hC hδ ht hest hsize hlip hflat
  exact ⟨x, hx, hr, hstep, huniq, hdecay, fun j => (hrep x hx hr j).1⟩

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### sourceRGInitialBetaMemory_of_uniformShortMemory_and_momentBudget

```lean
theorem sourceRGInitialBetaMemory_of_uniformShortMemory_and_momentBudget
    (D : AdaptedInfraredCutoffData) (κ c₁ cΓ : {x : ℝ // 0 < x})
    (hmem : ConditionalRenormalizedTreesUniformShortMemoryStatement D κ c₁ cΓ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
      (δ : ℝ), 0 ≤ δ → δ ≤ ε.val → InitialEndpointMomentBudget W ε D.shell.dStar κ δ →
    ∀ (j : ℕ) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory),
      SourceRGHistoryBounds D κ c₁ cΓ ε.val j g H →
      ConditionalRenormalizedTreesInitialBetaMemoryStatement D g H (hp ▸ W.toJetKernel) C δ j
```

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The budget is imposed on the same untranslated coefficient carrier W, with the physical Fermi points. The marked beta clause follows at each prescribed step.

### sourceCriticalNormalization_ratio_of_prefix_scalar_bound

```lean
theorem sourceCriticalNormalization_ratio_of_prefix_scalar_bound
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (h : let R := sourceCriticalNormalization D initial quartics
      ∀ j, (∀ k ≤ j, |R.z k| ≤ b) →
        |criticalReferenceScalarReadout D j
          (criticalReferenceUnrescaled D initial quartics R.z j)| ≤ b) :
    let R := sourceCriticalNormalization D initial quartics
    (∀ j, 0 < R.Z j) ∧ ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b
```

§5.4.1 [`sec:infrared-scales`]; Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The bound for the actual unrescaled prefix readout closes the smallness induction. The conclusion is positivity of Z and the ratio bound at every step.

### sourceCriticalFlow_sharpRepresented_of_twoHistory_and_treeStatements

```lean
theorem sourceCriticalFlow_sharpRepresented_of_twoHistory_and_treeStatements
    (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (hV : V.PhysicalReal) (κ ρtree : ℝ)
    {ε ρ δ C C₁ t : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2)
    (hzero : ∀ e : ℝ, 0 < e → e ≤ ε →
      SourceCausalCriticalTwoHistory D (JetKernel.zero D.shell.p)
        e 0 0 C)
    (hrep : ∀ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ →
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) →
      let H := sourceCriticalHistoryOfCoordinates t x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
      ∀ j, ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρtree j ∧
        ConditionalRenormalizedTreesSourceRepresentationStatement D g A
          (JetKernel.zero D.shell.p) κ ρtree j ∧
        ConditionalRenormalizedTreesInitialBetaMemoryStatement D g A V C₁ δ j) :
    let B := sourceSampledCausalCriticalBeta D V
    let a := δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
    let K := (2 + criticalFlowHistoryDecayConstant) * (2 * (criticalTailConstant * max C (2 * C₁)))
    ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      (∃ ℓ : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
        Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 ℓ) ∧
        (∀ j, ‖criticalHistoryQuadratic x j‖ +
          |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
          |criticalHistoryQuartic t x.2.2 j - ℓ| ≤ K * a * criticalTailRatio ^ j) ∧
        |ℓ - t| ≤ K * a) ∧
      (let H := sourceCriticalHistoryOfCoordinates t x
       let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
       let Dh := criticalHalfCutoff D
       let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
         R.z R.Z false
       let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
       ∀ j, ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρtree j)
```

Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The radius and reality constraints describe the source closed ball. The forward-step and uniqueness conjuncts are on the physical beta. The limit has the full three-term estimate. The last conjunct gives the representation along the selected history. This helper leaves the quantitative normalization clause open.
-/
