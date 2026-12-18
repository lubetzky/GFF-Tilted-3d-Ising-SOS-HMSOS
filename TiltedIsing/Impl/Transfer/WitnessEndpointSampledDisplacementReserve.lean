-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedInternalLine
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledInternalLine
import Mathlib.Tactic

/-! # Spatial reserve for a marked contraction between two sampled scales -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem witnessDisplacement_momentumNorm_le (u : ℝ × ℝ) :
    momentumNorm u ≤ 2 * ‖u‖ :=
  (momentumNorm_le_sqrt_two_mul_productNorm u).trans
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
      (norm_nonneg u))

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Moving one field to the anchor uses the spatial
reserve of its incoming retained row. The weight at the scale where
the row was produced loses only part of its spatial exponent and keeps
its degree and derivative factors. The bound is uniform in the number
and positions of the row's fields. -/
theorem witnessEndpoint_sampledRowDisplacementReserve
    (Γ : AddSubgroup (ℤ × ℤ)) {l : ℕ} (anchor : Q[Γ]) (row : Fin l → JetLeg × Q[Γ])
    (i : Fin l) {κ κ' c ρ s₀ s : ℝ} (hc : 0 ≤ c)
    (hgap : c * Real.sqrt 2 < κ - κ') (hs₀ : 0 < s₀) (hs : 0 ≤ s) (hle : s ≤ s₀) :
    ∃ v : ℤ × ℤ, (v : Q[Γ]) = (row i).2 - anchor ∧
      ‖rgIntegerDisplacement v‖ = finiteVolumeJetDistance Γ ((row i).2 - anchor) ∧
      let d := momentumNorm (rgIntegerDisplacement v)
      witnessEndpointSampledRetainedAnchorWeight Γ κ' ρ s₀ anchor l row *
          (s * d * Real.exp (c * Real.sqrt (s * d))) ≤
        (4 / (κ - κ' - c * Real.sqrt 2) ^ 2) * (s / s₀) *
          witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s₀ anchor l row := by
  obtain ⟨v, hv, hdist⟩ := finiteVolumeJetDistance_attained Γ ((row i).2 - anchor)
  refine ⟨v, hv, hdist.symm, ?_⟩
  intro d
  let p := (Fin.cons anchor (fun j => (row j).2) : Fin (l + 1) → Q[Γ])
  let D := finiteVolumeJetDiameter Γ p
  have hD : 0 ≤ D := NNReal.coe_nonneg _
  have hp : finiteVolumeJetDistance Γ ((row i).2 - anchor) ≤ D := by
    unfold D finiteVolumeJetDiameter
    have h := Finset.le_sup (s := Finset.univ)
      (f := fun ij : Fin (l + 1) × Fin (l + 1) =>
        Real.toNNReal (finiteVolumeJetDistance Γ (p ij.1 - p ij.2))) (Finset.mem_univ (i.succ, 0))
    simpa only [← NNReal.coe_le_coe, Real.coe_toNNReal _ (finiteVolumeJetDistance_nonneg _ _),
      p, Fin.cons_succ, Fin.cons_zero] using h
  have hd : 0 ≤ d := momentumNorm_nonneg _
  have hd' : d ≤ 2 * D :=
    (witnessDisplacement_momentumNorm_le _).trans (by rw [← hdist]; gcongr)
  have hexp : c * Real.sqrt (s * d) ≤ (c * Real.sqrt 2) * Real.sqrt (s * D) := by
    rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ hc
    apply Real.sqrt_le_sqrt
    calc
      s * d ≤ s * (2 * D) := mul_le_mul_of_nonneg_left hd' hs
      _ = _ := by ring
  have hmoment := witnessEndpoint_sampledInternalLine_scaleRatio_le
    (mul_nonneg hc (Real.sqrt_nonneg _)) hgap hs hs₀ hle hD
  have hshift :
      s * d * Real.exp (c * Real.sqrt (s * d)) ≤
        (4 / (κ - κ' - c * Real.sqrt 2) ^ 2) * (s / s₀) *
          Real.exp ((κ - κ') * Real.sqrt (s₀ * D)) := by
    calc
      _ ≤ 2 * (s * D * Real.exp ((c * Real.sqrt 2) * Real.sqrt (s * D))) := by
        rw [← mul_assoc, show 2 * (s * D) = s * (2 * D) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hd' hs) (Real.exp_le_exp.mpr hexp)
          (Real.exp_pos _).le (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmoment (by norm_num)).trans_eq (by ring)
  unfold witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
  change ((s₀ ^ 2)⁻¹ * Real.exp (κ' * Real.sqrt (s₀ * D)) * _) * _ ≤
    _ * ((s₀ ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s₀ * D)) * _)
  refine (mul_le_mul_of_nonneg_left hshift (by positivity)).trans_eq ?_
  generalize Real.sqrt (s₀ * D) = z
  rw [show κ * z = κ' * z + (κ - κ') * z by ring, Real.exp_add]
  ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A marked tree line in the sampled shell at `j`
pays `2 ^ (-(j - k))` relative to its engineering factor `sⱼ⁻²`
when moving a slot in a row produced at `k ≤ j`. The estimate sums
over the incoming rows and retains half of their spatial exponent.
The constants precede the shell, finite quotient, character and rows. -/
theorem witnessEndpoint_sampledMatchedLineRowMass_le
    (D : AdaptedInfraredCutoffData) (κ : ℝ) (hκ : 0 < κ) (m m' : JetMultiIndex) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ c ≤ κ / 8 ∧
    ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
      O.FlowIsCausal → ∀ (j k : ℕ), k ≤ j →
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
        (∀ a ≤ j, |R.z a| ≤ ε) →
        jetWickAdaptedRadius D j < Real.pi →
        ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
          (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w x, ‖τ w x‖ = 1) →
          ∀ (w : Fin 2) (cGram ρ : ℝ), 0 < cGram →
            ∀ {I : Type*} (S : Finset I) {l : ℕ} (anchor : Q[Γ])
              (row : I → Fin l → JetLeg × Q[Γ]) (slot : I → Fin l),
            let s := infraredScale D.shell
            let J (q : Q[Γ]) := finiteVolumeJetBBFUnitPairing Γ τ (O.normalizedShells j) (s j)
              (cGram * s j) ((jetBlackLabel w, m), q) ((jetWhiteLabel w, m'), 0)
            let W pos i := witnessEndpointSampledRetainedAnchorWeight Γ pos ρ (s k) anchor l (row i)
            ∃ v : I → ℤ × ℤ,
              (∀ i, (v i : Q[Γ]) = (row i (slot i)).2 - anchor) ∧
              (∀ i, ‖rgIntegerDisplacement (v i)‖ =
                finiteVolumeJetDistance Γ ((row i (slot i)).2 - anchor)) ∧
              ∀ A : I → ℂ,
                (∑ i ∈ S, W (κ / 2) i * ‖A i‖ *
                  (∑ q : Q[Γ], ‖(τ w (v i))⁻¹ * J (q + (v i : Q[Γ])) - J q‖ *
                    finiteVolumeJetBBFLineWeight Γ (c / 2) (s j) q)) ≤
                  (4 * C / ((κ / 2 - c * Real.sqrt 2) ^ 2 * cGram * (s j) ^ 2)) *
                    (1 / 2 : ℝ) ^ (j - k) * ∑ i ∈ S, W κ i * ‖A i‖ := by
  obtain ⟨ε, C, c, hε, hC, hc, hcκ, hline⟩ :=
    witnessEndpoint_sampledMatchedInternalLine_le_of_smallHistory D m m' (κ / 8) (by positivity)
  refine ⟨ε, C, c, hε, hC, hc, hcκ, ?_⟩
  intro κ₀ ρ₀ O hO j k hkj R hz hrad Γ _ τ hτ w cGram ρ hGram I S l anchor row slot s J W
  have hroot : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hgap : c * Real.sqrt 2 < κ - κ / 2 := by
    have h := mul_le_mul hcκ hroot (Real.sqrt_nonneg _) (by positivity : 0 ≤ κ / 8)
    linarith
  have hsj : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hsk : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have hsplit : j = k + (j - k) := (Nat.add_sub_of_le hkj).symm
  have hscale : s j = s k * (1 / 2 : ℝ) ^ (j - k) := by
    unfold s infraredScale
    conv_lhs => rw [hsplit, pow_add]
    rw [div_pow, one_pow, div_mul_eq_div_div, div_eq_mul_inv (_ / _), one_div]
  have hratio : s j / s k = (1 / 2 : ℝ) ^ (j - k) := by
    rw [hscale, mul_comm, mul_div_cancel_right₀ _ hsk.ne']
  have hle : s j ≤ s k := by
    rw [hscale]
    exact mul_le_of_le_one_right hsk.le (pow_le_one₀ (by norm_num) (by norm_num))
  choose v hv hdist hreserve using fun i =>
    witnessEndpoint_sampledRowDisplacementReserve Γ anchor (row i) (slot i) hc.le hgap hsk hsj.le hle
  refine ⟨v, hv, hdist, fun A => ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let d := momentumNorm (rgIntegerDisplacement (v i))
  have h := hline O hO j hz hrad Γ τ hτ w cGram hGram (v i)
  change (∑ q : Q[Γ], ‖(τ w (v i))⁻¹ * J (q + (v i : Q[Γ])) - J q‖ *
    finiteVolumeJetBBFLineWeight Γ (c / 2) (s j) q) ≤
    (C / cGram) * (s j * d) / (s j) ^ 2 * Real.exp (c * Real.sqrt (s j * d)) at h
  have hW : 0 ≤ W (κ / 2) i := by
    unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    positivity
  have hconst : 0 ≤ C / (cGram * (s j) ^ 2) := by positivity
  have hreserve' := hreserve i
  change W (κ / 2) i * (s j * d * Real.exp (c * Real.sqrt (s j * d))) ≤
    (4 / (κ - κ / 2 - c * Real.sqrt 2) ^ 2) * (s j / s k) * W κ i at hreserve'
  calc
    _ ≤ W (κ / 2) i * ‖A i‖ *
        ((C / cGram) * (s j * d) / (s j) ^ 2 * Real.exp (c * Real.sqrt (s j * d))) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg hW (norm_nonneg _))
    _ = (C / (cGram * (s j) ^ 2) * ‖A i‖) *
        (W (κ / 2) i * (s j * d * Real.exp (c * Real.sqrt (s j * d)))) := by ring
    _ ≤ (C / (cGram * (s j) ^ 2) * ‖A i‖) *
        ((4 / (κ - κ / 2 - c * Real.sqrt 2) ^ 2) * (s j / s k) * W κ i) :=
      mul_le_mul_of_nonneg_left hreserve' (mul_nonneg hconst (norm_nonneg _))
    _ = _ := by
      rw [hratio, show κ - κ / 2 = κ / 2 by ring]
      have hden : κ / 2 - c * Real.sqrt 2 ≠ 0 := by linarith
      field_simp [hsj.ne', hGram.ne', hden]

end TiltedIsing.Impl.Transfer
