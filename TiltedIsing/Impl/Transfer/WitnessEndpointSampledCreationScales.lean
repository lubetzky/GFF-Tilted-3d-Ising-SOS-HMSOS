-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledDisplacementReserve
import Mathlib.Tactic

/-! # Summing one localized internal-line readout over creation scales -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem witnessCreationScale_sum_le {r : ℝ} (hr : 1 / 2 < r) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - k) * r ^ k ≤
      (r / (r - 1 / 2)) * r ^ j := by
  have hden : 0 < r - 1 / 2 := sub_pos.mpr hr
  have hC : 1 ≤ r / (r - 1 / 2) := (le_div_iff₀ hden).2 (by linarith)
  induction j with
  | zero => simpa using hC
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hOld : (∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j + 1 - k) * r ^ k) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - k) * r ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ]
      ring
    rw [hOld, Nat.sub_self, pow_zero, one_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2))
      le_rfl).trans_eq ?_
    rw [pow_succ r j]
    have hden' : -1 + r * 2 ≠ 0 := by linarith
    field_simp [hden.ne']
    ring_nf
    field_simp [hden']
    ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The localized line readout at shell `j` sums
over all incoming marked rows grouped by the shell at which they were
produced. If their weighted masses have the stated decay in the creation
scale, the line differences retain that decay across the sum. The estimate
keeps the engineering factor of the line and loses half the incoming
spatial exponent. Its constants precede the grid, twist and row supports. -/
theorem witnessEndpoint_sampledLineCreationSum_le_of_rowBudgets
    (D : AdaptedInfraredCutoffData) (κ : ℝ) (hκ : 0 < κ) (m m' : JetMultiIndex) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ c ≤ κ / 8 ∧
    ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
      O.FlowIsCausal → ∀ j : ℕ,
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
        (∀ a ≤ j, |R.z a| ≤ ε) →
        jetWickAdaptedRadius D j < Real.pi →
        ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
          (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w x, ‖τ w x‖ = 1) →
          ∀ (w : Fin 2) (cGram ρ : ℝ), 0 < cGram →
          ∀ {I : Type*} (rows : Fin (j + 1) → Finset I) {l : ℕ} (anchor : Q[Γ])
            (row : Fin (j + 1) → I → Fin l → JetLeg × Q[Γ])
            (slot : Fin (j + 1) → I → Fin l),
          let s := infraredScale D.shell
          let G (q : Q[Γ]) := finiteVolumeJetBBFUnitPairing Γ τ (O.normalizedShells j) (s j)
            (cGram * s j) ((jetBlackLabel w, m), q) ((jetWhiteLabel w, m'), 0)
          let W pos k i := witnessEndpointSampledRetainedAnchorWeight Γ pos ρ (s k.val)
            anchor l (row k i)
          ∃ v : Fin (j + 1) → I → ℤ × ℤ,
            (∀ k i, (v k i : Q[Γ]) = (row k i (slot k i)).2 - anchor) ∧
            (∀ k i, ‖rgIntegerDisplacement (v k i)‖ =
              finiteVolumeJetDistance Γ ((row k i (slot k i)).2 - anchor)) ∧
            ∀ (A : Fin (j + 1) → I → ℂ) (q : ℝ), 0 ≤ q →
            (∀ k, ∑ i ∈ rows k, W κ k i * ‖A k i‖ ≤ q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * k.val)) →
            (∑ k, ∑ i ∈ rows k, W (κ / 2) k i * ‖A k i‖ *
                (∑ p : Q[Γ], ‖(τ w (v k i))⁻¹ * G (p + (v k i : Q[Γ])) - G p‖ *
                  finiteVolumeJetBBFLineWeight Γ (c / 2) (s j) p)) ≤
              (C / (cGram * (s j) ^ 2)) * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  obtain ⟨ε, L, c, hε, hL, hc, hcap, hLine⟩ :=
    witnessEndpoint_sampledMatchedLineRowMass_le D κ hκ m m'
  let r := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr : 1 / 2 < r := by
    change 1 / 2 < (2 : ℝ) ^ (-(3 / 4 : ℝ))
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let K := (4 * L / (κ / 2 - c * Real.sqrt 2) ^ 2) * (r / (r - 1 / 2))
  have hgap : 0 < κ / 2 - c * Real.sqrt 2 := by
    have hs : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h := mul_le_mul hcap hs (Real.sqrt_nonneg _) (by positivity : 0 ≤ κ / 8)
    linarith
  refine ⟨ε, K, c, hε, by dsimp [K]; positivity, hc, hcap, ?_⟩
  intro κ₀ ρ₀ O hO j R hz hrad Γ _ τ hτ w cGram ρ hGram I rows l anchor row slot s G W
  choose v hv hDist bounds using fun k : Fin (j + 1) =>
    hLine O hO j k.val (Nat.lt_succ_iff.mp k.isLt) hz hrad Γ τ hτ w cGram ρ hGram
      (rows k) anchor (row k) (slot k)
  refine ⟨v, hv, hDist, ?_⟩
  intro A q hq hBudget
  let L' := 4 * L / ((κ / 2 - c * Real.sqrt 2) ^ 2 * cGram * (s j) ^ 2)
  have hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hL' : 0 ≤ L' := by dsimp only [L']; positivity
  have hrPow (k : ℕ) : r ^ k = (2 : ℝ) ^ (-(3 / 4 : ℝ) * k) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ ∑ k : Fin (j + 1), L' * (1 / 2 : ℝ) ^ (j - k.val) * (q * r ^ k.val) := by
      refine Finset.sum_le_sum fun k _ => (bounds k (A k)).trans ?_
      rw [hrPow]
      exact mul_le_mul_of_nonneg_left (hBudget k) (by positivity)
    _ = (L' * q) * ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - k) * r ^ k := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ (L' * q) * ((r / (r - 1 / 2)) * r ^ j) := by
      exact mul_le_mul_of_nonneg_left (witnessCreationScale_sum_le hr j) (mul_nonneg hL' hq)
    _ = _ := by
      rw [← hrPow]
      dsimp only [L', K]
      field_simp [hgap.ne', hGram.ne', hs.ne', (sub_pos.mpr hr).ne']

end TiltedIsing.Impl.Transfer
