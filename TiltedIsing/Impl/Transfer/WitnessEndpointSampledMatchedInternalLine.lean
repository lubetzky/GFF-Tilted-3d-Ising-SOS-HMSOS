-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledInternalLine
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Internal contraction differences on the sampled matched history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ContDiff

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the sampled history, the normalized tree
line formed by moving a field from its Taylor anchor has an additional
factor `s * d` relative to the ordinary `s⁻²` line bound. This estimate
uses the actual shell of the member, with its causal normalization and
the same derivative labels. Fix the chart and the spatial reserve before
the history, torus, character, and displacement. -/
theorem witnessEndpoint_sampledMatchedInternalLine_le_of_smallHistory
    (D : AdaptedInfraredCutoffData) (m m' : JetMultiIndex) (cMax : ℝ) (hcMax : 0 < cMax) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ c ≤ cMax ∧
      ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
        (_ : O.FlowIsCausal) (j : ℕ),
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
        (∀ k ≤ j, |R.z k| ≤ ε) →
        jetWickAdaptedRadius D j < Real.pi →
        ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
          (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w x, ‖τ w x‖ = 1) →
          ∀ (w : Fin 2) (cGram : ℝ), 0 < cGram → ∀ v : ℤ × ℤ,
            let s := infraredScale D.shell j
            let d := momentumNorm (rgIntegerDisplacement v)
            let J (q : Q[Γ]) := finiteVolumeJetBBFUnitPairing Γ τ (O.normalizedShells j) s
              (cGram * s) ((jetBlackLabel w, m), q) ((jetWhiteLabel w, m'), 0)
            (∑ q : Q[Γ], ‖(τ w v)⁻¹ * J (q + (v : Q[Γ])) - J q‖ *
              finiteVolumeJetBBFLineWeight Γ (c / 2) s q) ≤
              (C / cGram) * (s * d) / s ^ 2 * Real.exp (c * Real.sqrt (s * d)) := by
  classical
  obtain ⟨ε₀, t₀, A, B, hε₀, -, ht₀, hA, hB, hjets⟩ := criticalRescaledRunningShell_jets D
  obtain ⟨ε₁, hε₁, -, hnorm⟩ := criticalNormalization_regime D.shell.dStar.property ht₀ hε₀
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hbounds⟩ := sourceRGShellBounds_of_rescaledJets D A B hA hB
  obtain ⟨C, c, hC, hc, hreserve, hline⟩ :=
    witnessEndpoint_sampledInternalLineDifference_le_of_rescaledJets D A B hA hB m m' cMax hcMax
  refine ⟨min ε₀ ε₁, C, c, lt_min hε₀ hε₁, hC, hc, hreserve, ?_⟩
  intro κ₀ ρ₀ O hO j R hz hrad Γ _ τ hτ w cGram hGram v s d J
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hreg : CriticalRunningRegime D j ε₀ t₀ (criticalRunningShellParameter D j (R.Z (j - 1)) false) := by
    simp only [criticalRunningShellParameter, Bool.false_eq_true, ite_false]
    cases j with
    | zero =>
        exact Or.inr ⟨1, by simpa using hε₀.le, by simp [R.Z_zero]⟩
    | succ k =>
        obtain ⟨hpos, hr⟩ := hnorm R.z R.Z R.Z_zero (fun i => (R.step i).2) k
          (fun i hi => (hz i (by omega)).trans (min_le_right _ _))
        simp only [Nat.add_sub_cancel]
        rcases hr with h | h
        · exact Or.inr ⟨R.Z k, h, rfl⟩
        · exact Or.inl ⟨div_nonneg hs.le hpos.le, (div_le_iff₀ hpos).mpr h⟩
  have hjet (w' : Fin 2) :=
    hjets j w' (R.z j) _ ((hz j le_rfl).trans (min_le_left _ _)) hreg
  have heq := O.normalizedShells_eq_gridMultiplier_of_causal hO j
  change O.normalizedShells j = fun w' => jetWickAdaptedRunningMultiplier D j w'
    (fun q => 1 + (R.z j : ℂ) * (adaptedInfraredCutoff D j q : ℂ))
    (R.Z (j - 1)) (1 + (R.z j : ℂ)) false at heq
  have hcont (w' : Fin 2) : ContDiff ℝ ∞ (O.normalizedShells j w') := by
    rw [heq]
    dsimp only
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    exact contDiff_const.mul ((hjet w').1.comp (contDiff_id.const_smul _))
  have hsupp (w' : Fin 2) : Function.support (O.normalizedShells j w') ⊆
      adaptedInfraredMomentumAnnulus D j := by
    rw [heq]
    exact jetWickAdaptedRunningMultiplier_support D j w' _ _ _ false
  have hsc (w' : Fin 2) : ShellRescaledGevreyJets (O.normalizedShells j w') s A B := by
    have he : shellRescaledMultiplier (O.normalizedShells j w') s =
        criticalRescaledRunningShell D j w' (R.z j) (criticalRunningShellParameter D j (R.Z (j - 1)) false) := by
      funext u
      rw [heq]
      exact jetWickAdaptedRunningMultiplier_rescaled D j w' (R.z j) (R.Z (j - 1)) false u
    unfold ShellRescaledGevreyJets
    rw [he]
    exact (hjet w').2
  let G := finiteVolumeJetGaugeShell Γ (τ w) (O.normalizedShells j w) w m m'
  let a := cGram * s * s ^ (m.order + m'.order)
  have ha : 0 < a := by dsimp [a]; positivity
  have hJ (q : Q[Γ]) : J q = (a : ℂ)⁻¹ * G q := by
    fin_cases w <;> simp [J, G, a, finiteVolumeJetBBFUnitPairing, jetBlackLabel,
      jetWhiteLabel, infraredLabelFlavor]
  have hraw := hline j (O.normalizedShells j) κ c₁ cΓ (hbounds j _ hcont hsupp hsc)
    hrad w (hcont w) (hsupp w) (hsc w) Γ (τ w) (hτ w) v
  change (∑ q : Q[Γ], ‖(τ w v)⁻¹ * G (q + (v : Q[Γ])) - G q‖ *
      finiteVolumeJetBBFLineWeight Γ (c / 2) s q) ≤
    C * s ^ (m.order + m'.order) * d * Real.exp (c * Real.sqrt (s * d)) at hraw
  simp_rw [hJ, show ∀ q : Q[Γ], (τ w v)⁻¹ * ((a : ℂ)⁻¹ * G (q + (v : Q[Γ]))) -
    ((a : ℂ)⁻¹ * G q) = (a : ℂ)⁻¹ * ((τ w v)⁻¹ * G (q + (v : Q[Γ])) - G q) by
      intro q; ring, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    mul_assoc, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr ha.le)).trans_eq ?_
  dsimp only [a]
  field_simp

end TiltedIsing.Impl.Transfer
