-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCarryReserve
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCarryDegree
import Mathlib.Tactic

/-! # Source-jet estimates for irrelevant sampled marked words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The degree-two part with zero total derivative order. Its spatial
localization is obtained by applying the signed anchor collapse. -/
@[expose] def witnessEndpointSampledIsQuadraticJet
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype Q[Γ]] {d : ℕ}
    (i : FiniteVolumeBBFSiteWordIndex Γ d) : Prop :=
  i.1.val + 2 = 2 ∧ ∑ l, (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2 l).1.2.order = 0

private theorem irrelevantCarryFactor_le {a : ℝ} (ha : 0 ≤ a)
    (hfield : a ^ 2 ≤ 48 / 95) (degree order : ℕ) (hdegree : 2 ≤ degree)
    (hirrelevant : 4 ≤ degree ∨ 1 ≤ order) :
    2 * a ^ degree * (1 / 2 : ℝ) ^ order ≤ 25 / 48 := by
  have ha₁ : a ≤ 1 := by nlinarith only [hfield, ha]
  have horder₀ : 0 ≤ (1 / 2 : ℝ) ^ order := by positivity
  rcases hirrelevant with hfour | hderiv
  · have hpow := (pow_le_pow_of_le_one ha ha₁ hfour).trans
      (show a ^ 4 ≤ (48 / 95 : ℝ) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hfield 2)
    calc
      _ ≤ 2 * (48 / 95 : ℝ) ^ 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num))
          (pow_le_one₀ (by norm_num) (by norm_num)) horder₀ (by positivity)
      _ ≤ _ := by norm_num
  · have hpow := (pow_le_pow_of_le_one ha ha₁ hdegree).trans hfield
    have hhalf : (1 / 2 : ℝ) ^ order ≤ 1 / 2 := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) hderiv
    calc
      _ ≤ 2 * (48 / 95 : ℝ) * (1 / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hhalf horder₀ (by positivity)
      _ ≤ _ := by norm_num

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A positive even marked word outside the
undifferentiated quadratic sector gains a factor (25/48) per shell
in source-jet units. This holds from any creation shell of the sampled
matched member and uses its actual field rescalings. The factor is
independent of the word length, torus, anchor and spatial support. -/
theorem witnessEndpoint_sampledIrrelevantCarry_le_of_normalization
    {D : AdaptedInfraredCutoffData} (g : SourceRGNormalizedShells)
    (Zref : ℕ → ℝ) (hZref : ∀ j, 0 < Zref j)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D g
      (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ))
      H lo P)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ} (anchor : Q[Γ])
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hm : ∀ i, m i ≠ 0 → Even (i.1.val + 2) ∧ ¬ witnessEndpointSampledIsQuadraticJet i)
    (k : ℕ) :
    let Z := Zref
    let t (j : ℕ) : ℂ := Real.sqrt (Z j / Z (j + 1))
    let s := infraredScale D.shell
    let W (j : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let carried (j : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      (∏ a ∈ Finset.Ico k j, t a) ^ (i.1.val + 2) * m i
    ∀ j, k ≤ j →
      s j * (∑ i, W j i * ‖carried j i‖) ≤
        (25 / 48 : ℝ) ^ (j - k) * (s k * ∑ i, W k i * ‖m i‖) := by
  intro Z t s W carried j hkj
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hfield (j : ℕ) : ‖t j / (Real.sqrt 2 : ℝ)‖ ^ 2 ≤ 48 / 95 := by
    rw [norm_div, div_pow, show ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 from
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h := witnessEndpoint_sampledFieldRescale_norm_sq_le_of_normalization g Zref hZref H lo P hbudget j
    change ‖t j‖ ^ 2 ≤ 96 / 95 at h
    linarith
  have hstep (j : ℕ) (hj : k ≤ j) :
      s (j + 1) * (∑ i, W (j + 1) i * ‖carried (j + 1) i‖) ≤
        (25 / 48 : ℝ) * (s j * ∑ i, W j i * ‖carried j i‖) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : m i = 0
    · simp [carried, hi]
    let row := finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
    let degree := i.1.val + 2
    let order := ∑ l, (row l).1.2.order
    have hdeg : 2 ≤ degree := by dsimp [degree]; omega
    obtain ⟨he, hjet⟩ := hm i hi
    have hirr : 4 ≤ degree ∨ 1 ≤ order := by
      change ¬ (degree = 2 ∧ order = 0) at hjet
      obtain ⟨l, hl⟩ := he
      change degree = l + l at hl
      omega
    have hcarry : carried (j + 1) i = (t j) ^ degree * carried j i := by
      simp only [carried, Finset.prod_Ico_succ_top hj, mul_pow, degree]
      ring
    have hhalf : s (j + 1) = s j / 2 := infraredScale_succ D.shell j
    have hW : 0 ≤ W j i := by
      unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
      positivity
    have hfactor := irrelevantCarryFactor_le (norm_nonneg _) (hfield j) degree order hdeg hirr
    have hrow := witnessEndpoint_sampledCarryWeight_le Γ κ ρ (s j) hκ hρ (hs j)
      anchor row (t j) (carried j i)
    rw [hcarry]
    simp only [W, hhalf]
    calc
      _ ≤ (s j / 2) * ((4 * ‖t j / (Real.sqrt 2 : ℝ)‖ ^ degree * (1 / 2 : ℝ) ^ order) *
          (W j i * ‖carried j i‖)) := mul_le_mul_of_nonneg_left hrow (half_pos (hs j)).le
      _ = (2 * ‖t j / (Real.sqrt 2 : ℝ)‖ ^ degree * (1 / 2 : ℝ) ^ order) *
          (s j * (W j i * ‖carried j i‖)) := by ring
      _ ≤ (25 / 48 : ℝ) * (s j * (W j i * ‖carried j i‖)) :=
        mul_le_mul_of_nonneg_right hfactor (mul_nonneg (hs j).le (mul_nonneg hW (norm_nonneg _)))
      _ = _ := by ring
  induction j, hkj using Nat.le_induction with
  | base => simp [carried]
  | succ j hj ih =>
    refine (hstep j hj).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq ?_)
    rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ]
    ring

/-- The irrelevant carry bound for a sampled matched output. -/
theorem witnessEndpoint_sampledIrrelevantCarry_le
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H lo P)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ} (anchor : Q[Γ])
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (hm : ∀ i, m i ≠ 0 → Even (i.1.val + 2) ∧ ¬ witnessEndpointSampledIsQuadraticJet i)
    (k : ℕ) :
    let Z := O.referenceNormalization
    let t (j : ℕ) : ℂ := Real.sqrt (Z j / Z (j + 1))
    let s := infraredScale D.shell
    let W (j : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let carried (j : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      (∏ a ∈ Finset.Ico k j, t a) ^ (i.1.val + 2) * m i
    ∀ j, k ≤ j →
      s j * (∑ i, W j i * ‖carried j i‖) ≤
        (25 / 48 : ℝ) ^ (j - k) * (s k * ∑ i, W k i * ‖m i‖)
    := witnessEndpoint_sampledIrrelevantCarry_le_of_normalization
      O.normalizedShells O.referenceNormalization O.referenceNormalization_pos H lo P hbudget
      Γ anchor κ ρ hκ hρ m hm k

end TiltedIsing.Impl.Transfer
