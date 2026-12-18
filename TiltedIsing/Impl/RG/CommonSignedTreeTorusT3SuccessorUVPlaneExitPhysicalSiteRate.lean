-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalColdAssembly
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumThinActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarActivity
import TiltedIsing.Impl.RG.CoefficientRgMovingSliceCriterion
import Mathlib.Tactic

/-! # A rate for the rooted planar activity of the envelopes

`vacuumTreeSplit_planarRootedActivity_eventually_of_packetOneEnvelopes` returns a fixed budget `d`
for the rooted sum of a planar activity dominated by the envelopes. Here the same
rooted sum is bounded by the stretched exponential `C * exp(-c₁ * β^(2/5))` of
`firstTreeInputSupportActivity_rate`, for activities that vanish on the free-source inputs.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Matrix Weak51
open scoped Classical ENNReal Topology

/-- Rate version of `vacuumTreeSplit_planarRootedActivity_eventually_of_packetOneEnvelopes` for an
activity vanishing at every free-source input. The constants `C`, `c₁` depend on the family, the
envelope constant `K` and the pressure only. -/
theorem vacuumTreeSplit_planarRootedActivity_rate_of_packetOneEnvelopes
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K pressure : ℝ) (hK : 0 ≤ K) (hp : 0 < pressure) :
    ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange),
      ∀ A : TorusFirstTreesPlanarInput → ℝ≥0∞,
      (∀ p, A (.inl p) ≤ firstTreeInputPatternActivity (F.slice β) β K ξ pressure p) →
      (∀ e : VacuumPlanarFreeEdge, A (.inr e) = 0) →
      ∀ x : HexVertex, (∑' p : TorusFirstTreesPlanarInput, if x ∈ p.support then
        A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) p.support
        else 0) ≤ ENNReal.ofReal (C * Real.exp (-c₁ * Real.rpow β (2/5))) := by
  obtain ⟨C, c₁, hC, hc₁, hrate⟩ := firstTreeInputSupportActivity_rate F.bulkDiagonal K pressure hp
  refine ⟨C, c₁, hC, hc₁, ?_⟩
  filter_upwards [hrate] with β hβ
  intro hb ξ hξ A hpatt hf x
  have hsup :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeInputSupportActivity (F.slice β) β K ξ pressure S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) S.val) ≤
        ENNReal.ofReal (C * Real.exp (-c₁ * Real.rpow β (2/5))) := by
    refine le_trans ?_ (hβ (F.bulkDiagonal_mem_betaRange hb) ξ (F.mem_parameterRange_of_slice hξ) x)
    simp_rw [← firstTreeInputPatternActivity_pushforward]
    apply ENNReal.tsum_le_tsum
    intro S
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply firstSourceSupportActivity_mono
    intro P
    unfold firstTreeInputPatternActivity
    exact add_le_add (firstTreeThinPatternActivity_slice_le_bulkDiagonal F hb hK P)
      (firstTreeFatPatternActivity_slice_eq_bulkDiagonal F β ξ pressure P).le
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hinr : (∑' e : VacuumPlanarFreeEdge, if x ∈ TorusFirstTreesPlanarInput.support (.inr e) then
      A (.inr e) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16))
        (TorusFirstTreesPlanarInput.support (.inr e)) else 0) = 0 := by
    simp [hf]
  rw [hinr, add_zero]
  rw [← firstTreeInputPatternActivity_pushforward, firstTreeSupportActivity_rooted_sum] at hsup
  apply (ENNReal.tsum_le_tsum (fun p : RGPlanarPattern => ?_)).trans hsup
  by_cases he : x ∈ rgPlanarPatternSupportFinset p
  · rw [if_pos (show x ∈ TorusFirstTreesPlanarInput.support (.inl p) from he), if_pos he]
    exact mul_le_mul_of_nonneg_right (hpatt p) bot_le
  · rw [if_neg (show x ∉ TorusFirstTreesPlanarInput.support (.inl p) from he), if_neg he]

/-- The reserved planar activity of the member at the pressure `p` is bounded, at every
vertex, by the stretched exponential `C * exp(-c₁ * β^(2/5))`, together with the determinant
regularity of the canonical split. The radius `ρ` of the size reserve is at most `p/8`; the
activity has local mass `0`, vanishes on the free-source inputs, and is stated for every Gram
representation at the level `u = sqrt (p/16)`. All constants precede the temperature, the
parameter and the member of the weight set. -/
theorem uvPlaneExit_siteActivity_rate_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) {p : ℝ} (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρp : ρ ≤ p / 8) :
    ∃ u : ℝ, 0 < u ∧ ∃ (L : ℕ+) (M : W.weights → Dimers.PlaneHoneycombMatching) (C c₁ : ℝ),
    0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (z : DressedSourceParameter s.val b)
      (Wg : HexCoord → CorrectGramSpace) (Bg : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation (P.K i).covariance (P.K i).weights z
      (3 * P.C.ordinaryMass) u Wg Bg →
    (∀ π c, vacuumPlanarSplitCoefficient Q (P.K i).weights c π ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c π).2.2 (P.K i).weights).det ≠ 0) ∧
    ∀ x : HexVertex, (∑' π : TorusFirstTreesPlanarInput, if x ∈ π.support then
      (ENNReal.ofReal (Real.exp (ρ * π.edges.card)) *
        ∑ c, vacuumPlanarSplitActivity Q (P.K i).weights L (M i) Bg u 0 0 c π) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 4 / 16)) π.support else 0) ≤
      ENNReal.ofReal (C * Real.exp (-c₁ * Real.rpow β (2 / 5))) := by
  let weight (i : W.weights) := i.val
  let C₀ := P.C
  let u := Real.sqrt (p / 16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u ^ 2 = p / 16 := Real.sq_sqrt (by positivity)
  let patchCost := max 1 ((3 * C₀.ordinaryMass) / u)
  let η := p / (16 * (1 + Real.log patchCost))
  have hlog : 0 ≤ Real.log patchCost := Real.log_nonneg (le_max_left _ _)
  have hden : 0 < 16 * (1 + Real.log patchCost) := by positivity
  have hη : 0 < η := div_pos hp hden
  have hηeq : η * (1 + Real.log patchCost) = p / 16 := by dsimp [η]; field_simp
  obtain ⟨ε, R, L, hgain⟩ := firstIntegrationAnchoredFatGain_uniform_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η hη
  choose M hM using fun i => hgain (weight i)
  let base := vacuumPlanarThinBase C₀ u 0
  have hbase : 0 < base :=
    mul_pos (Real.exp_pos _) ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _))
  obtain ⟨C, c₁, hC, hc₁, hroot⟩ := vacuumTreeSplit_planarRootedActivity_rate_of_packetOneEnvelopes F
    (2 * base * Real.exp ρ) (p / 4) (by positivity) (by positivity)
  have heps : ∀ᶠ β : ℝ in atTop, (F.slice β).epsilon β < min ε.val (p / 32) :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property (by positivity))
  have hrad : ∀ᶠ β : ℝ in atTop, 2 * R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  have hlarge : ∀ᶠ β : ℝ in atTop,
      Real.log (1 + (p / 8)⁻¹) ≤ (p / 8) * (F.bulkDiagonal.c₀ * Real.sqrt β) := by
    have hc : 0 < (p / 8) * F.bulkDiagonal.c₀ := mul_pos (by positivity) F.bulkDiagonal.c₀_pos
    filter_upwards [(tendsto_atTop.1 Real.tendsto_sqrt_atTop)
      (Real.log (1 + (p / 8)⁻¹) / ((p / 8) * F.bulkDiagonal.c₀))] with β hb
    rw [← mul_assoc]
    exact (div_le_iff₀' hc).mp hb
  refine ⟨u, hu, L, M, C, c₁, hC, hc₁, ?_⟩
  filter_upwards [heps, hrad, hroot, hlarge] with β heps hrad hroot hlarge
  intro D hβ ξ hξ Q i z Wg Bg hGram
  let J := P.K i
  have hw : J.weights = weight i := P.weight_eq i
  have hpack (π : RGPlanarPattern) (hπ : Q.planarFatPart π ≠ 0) :
      let S := (vacuumPlanarInputPatch L (M i) true (.inl π)).2.2
      Real.exp ((freeDimerPressure J.weights - η) * (rgPlanarPatternSize π : ℝ)) ≤
        ‖(selectedPatchMatrix S J.weights).det‖ ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η * (rgPlanarPatternSize π : ℝ) := by
    have hf := firstNodePattern_isFat_of_fat D β hβ ξ hξ π (Q.planar_fat_support π hπ)
      ε R (heps.le.trans (min_le_left _ _)) (by linarith)
    obtain ⟨n, t, S, heq, _, _, _, hd, _, hc⟩ := hM i (firstNodePattern π) hf
    rw [firstNodePattern_card] at hd hc
    let gain (J' : Σ n t, SelectedPatchSupport n t) : Prop :=
      Real.exp ((freeDimerPressure (weight i) - η) * (rgPlanarPatternSize π : ℝ)) ≤
        ‖(selectedPatchMatrix J'.2.2 (weight i)).det‖ ∧
      (Fintype.card J'.2.2.dual.Residual : ℝ) ≤ η * (rgPlanarPatternSize π : ℝ)
    have h : gain ⟨n, t, S⟩ := ⟨hd, hc⟩
    dsimp only
    rw [hw]
    exact (congrArg gain heq).mp h
  have hsize (π : RGPlanarPattern) (hπ : Q.planarFatPart π ≠ 0) :
      Real.log (1 + (p / 8)⁻¹) ≤ (p / 8) * (rgPlanarPatternSize π : ℝ) := by
    apply hlarge.trans
    exact mul_le_mul_of_nonneg_left
      ((F.bulkDiagonal.fatSize_lower β (F.bulkDiagonal_mem_betaRange hβ)).trans
        (D.planar_fat_size β hβ ξ hξ π (Q.planar_fat_support π hπ))) (by positivity)
  have hmargin : 2 * D.epsilon β - (freeDimerPressure J.weights - η) +
      (u ^ 2 / 2 + 10 * (0 : ℝ)) + η * Real.log (max 1 ((3 * C₀.ordinaryMass) / u)) ≤ -p / 2 := by
    have hp' := hpressure i
    rw [hw]
    rw [hu₂]
    have he := heps.le.trans (min_le_right _ _)
    dsimp only [D] at *
    nlinarith only [hηeq, he, hp', hp]
  have hdet : ∀ π c, vacuumPlanarSplitCoefficient Q J.weights c π ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c π).2.2 J.weights).det ≠ 0 := by
    intro π c hn
    cases π with
    | inl π =>
      cases c
      · change (selectedPatchMatrix (firstTreeCanonicalInputData L (M i) (π, false)).2.2
          J.weights).det ≠ 0
        rw [firstTreeCanonicalInputData_thin_matrix, det_one]
        exact one_ne_zero
      · have hπ : Q.planarFatPart π ≠ 0 := by
          intro hz
          exact hn (by simp [vacuumPlanarSplitCoefficient, firstTreeCanonicalInputCoefficient, hz])
        exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (hpack π hπ).1)
    | inr e =>
      have he : selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c (.inr e)).2.2 J.weights = 1 := by
        ext z w
        fin_cases z
        fin_cases w
        simp [selectedPatchMatrix, vacuumPlanarInputPatch]
      rw [he, det_one]
      exact one_ne_zero
  refine ⟨hdet, ?_⟩
  obtain ⟨hpatt, hfree⟩ := vacuumPlanarSplitActivity_withSizeReserve_le_of_gram_and_packing
    Q J z u 0 0 p η le_rfl le_rfl hp Wg Bg hGram L (M i) hmargin hpack hsize hρ hρp
  refine hroot hβ ξ hξ _ hpatt (fun e => ?_)
  have := hfree e
  simpa using this

/-- The primitive activity budget `d` of `hsite` at the rate `C * exp(-c₁ * β^(2/5))`, together with a
Gram representation for every member and the determinant regularity of the canonical split. The
activity is `uvPlaneExitActivity` at local mass `0`, radius `t`, exponent `η` and external mass `Mx`,
whenever its total size reserve `η + 2 * (((t * max 1 Mx) * 2) * e)` is at most `p/8`. -/
theorem uvPlaneExit_hsite_rate_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {sm : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support sm b) {p : ℝ} (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (κ s c η t Mx : ℝ) (hη : 0 < η) (ht : 0 ≤ t)
    (hrad : η + 2 * (((t * max 1 Mx) * 2) * Real.exp 1) ≤ p / 8) :
    ∃ (u : ℝ) (L : ℕ+) (M : W.weights → Dimers.PlaneHoneycombMatching) (C c₁ : ℝ),
    0 < u ∧ 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (z : DressedSourceParameter sm.val b),
    ∃ (Wg : HexCoord → CorrectGramSpace) (Bg : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation (P.K i).covariance (P.K i).weights z
      (3 * P.C.ordinaryMass) u Wg Bg ∧
    (∀ π c', vacuumPlanarSplitCoefficient Q (P.K i).weights c' π ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c' π).2.2 (P.K i).weights).det ≠ 0) ∧
    ∀ x : HexVertex, (∑' π : TorusFirstTreesPlanarInput, if x ∈ π.support then
      uvPlaneExitActivity Q (P.K i).weights L (M i) Bg u 0 t κ s c η Mx π *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 4 / 16)) π.support else 0) ≤
      ENNReal.ofReal (Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * η)) * C *
        Real.exp (-c₁ * Real.rpow β (2 / 5))) := by
  have hρ : 0 ≤ η + 2 * (((t * max 1 Mx) * 2) * Real.exp 1) := by
    have : 0 ≤ max 1 Mx := (zero_le_one).trans (le_max_left _ _)
    positivity
  obtain ⟨u, hu, L, M, C, c₁, hC, hc₁, hR⟩ := uvPlaneExit_siteActivity_rate_on_member F hexistence
    hparity P hp hpressure hρ hrad
  refine ⟨u, L, M, C, c₁, hu, hC, hc₁, ?_⟩
  filter_upwards [hR] with β hR
  intro D hβ ξ hξ Q i z
  obtain ⟨Wg, Bg, hGram, -⟩ := firstStepFamily_uniformGram (P.K i).covariance (P.K i).weights u hu z
  obtain ⟨hdet, hsum⟩ := hR hβ ξ hξ Q i z Wg Bg hGram
  refine ⟨Wg, Bg, hGram, hdet, fun x => ?_⟩
  set E0 := Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s / (2 * η)) with hE0
  have hE0pos : 0 < E0 := Real.exp_pos _
  have hterm : ∀ π : TorusFirstTreesPlanarInput,
      uvPlaneExitActivity Q (P.K i).weights L (M i) Bg u 0 t κ s c η Mx π =
        ENNReal.ofReal E0 * (ENNReal.ofReal (Real.exp ((η + 2 * (((t * max 1 Mx) * 2) *
          Real.exp 1)) * π.edges.card)) *
          ∑ c', vacuumPlanarSplitActivity Q (P.K i).weights L (M i) Bg u 0 0 c' π) := by
    intro π
    unfold uvPlaneExitActivity
    rw [ENNReal.ofReal_mul hE0pos.le, mul_assoc]
    congr 1
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    ring
  have hle := hsum x
  calc (∑' π : TorusFirstTreesPlanarInput, if x ∈ π.support then
      uvPlaneExitActivity Q (P.K i).weights L (M i) Bg u 0 t κ s c η Mx π *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 4 / 16)) π.support else 0)
      = ENNReal.ofReal E0 * ∑' π : TorusFirstTreesPlanarInput, if x ∈ π.support then
        (ENNReal.ofReal (Real.exp ((η + 2 * (((t * max 1 Mx) * 2) * Real.exp 1)) *
          π.edges.card)) * ∑ c', vacuumPlanarSplitActivity Q (P.K i).weights L (M i) Bg u 0 0 c' π) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 4 / 16)) π.support else 0 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun π => ?_
        by_cases hx : x ∈ π.support
        · simp only [hx, if_true, hterm π, mul_assoc]
        · simp [hx]
    _ ≤ ENNReal.ofReal E0 * ENNReal.ofReal (C * Real.exp (-c₁ * Real.rpow β (2 / 5))) :=
        mul_le_mul_of_nonneg_left hle bot_le
    _ = _ := by
        rw [← ENNReal.ofReal_mul hE0pos.le, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

