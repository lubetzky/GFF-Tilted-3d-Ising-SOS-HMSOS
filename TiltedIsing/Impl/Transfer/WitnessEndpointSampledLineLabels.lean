-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedInternalLine
import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-! # One internal-line bound for every sampled jet label -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. A single choice of constants works for all
derivative labels of the sampled covariance. Pairs of incompatible
labels have zero covariance. The remaining pairs use the two
moving-shell phases with the same reserve as the marked-line estimate. -/
theorem witnessEndpoint_sampledMatchedLine_le_of_smallHistory
    (D : AdaptedInfraredCutoffData) (cMax : ℝ) (hcMax : 0 < cMax) :
    ∃ ε L c : ℝ, 0 < ε ∧ 0 < L ∧ 0 < c ∧ c ≤ cMax ∧
      ∀ {κ₀ ρ₀ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀),
        O.FlowIsCausal → ∀ j : ℕ,
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
        (∀ k ≤ j, |R.z k| ≤ ε) →
        jetWickAdaptedRadius D j < Real.pi →
        ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
          (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w x, ‖τ w x‖ = 1) →
          ∀ (cGram : ℝ), 0 < cGram → ∀ (l r : JetLeg) (v : ℤ × ℤ),
            let s := infraredScale D.shell j
            let d := momentumNorm (rgIntegerDisplacement v)
            let J (q : Q[Γ]) := finiteVolumeJetBBFUnitPairing Γ τ (O.normalizedShells j) s
              (cGram * s) (l, q) (r, 0)
            (∑ q : Q[Γ], ‖(τ (infraredLabelFlavor l.1) v)⁻¹ * J (q + (v : Q[Γ])) - J q‖ *
              finiteVolumeJetBBFLineWeight Γ (c / 2) s q) ≤
              (L / cGram) * (s * d) / s ^ 2 * Real.exp (cMax * Real.sqrt (s * d)) := by
  classical
  let A := JetMultiIndex × JetMultiIndex
  let S : Finset A := Finset.univ
  have hS : S.Nonempty := ⟨(JetMultiIndex.zero, JetMultiIndex.zero), Finset.mem_univ _⟩
  choose ε₀ L₀ c₀ hε₀ hL₀ hc₀ hcCap hBounds using fun p : A =>
    witnessEndpoint_sampledMatchedInternalLine_le_of_smallHistory D p.1 p.2 cMax hcMax
  let ε := S.inf' hS ε₀
  let L := S.sup' hS L₀
  let c := S.inf' hS c₀
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 (fun _ _ => hε₀ _)
  have hL : 0 < L := hS.elim fun p hp => (hL₀ p).trans_le (Finset.le_sup' L₀ hp)
  have hc : 0 < c := (Finset.lt_inf'_iff _).2 (fun _ _ => hc₀ _)
  have hcap : c ≤ cMax := hS.elim fun p hp => (Finset.inf'_le c₀ hp).trans (hcCap p)
  refine ⟨ε, L, c, hε, hL, hc, hcap, ?_⟩
  intro κ₀ ρ₀ O hO j R hz hRad Γ _ τ hτ cGram hGram l r v s d J
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hd : 0 ≤ d := momentumNorm_nonneg _
  by_cases h : l.1.val % 2 = 0 ∧ r.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor r.1
  · let p : A := (l.2, r.2)
    have hp : p ∈ S := Finset.mem_univ _
    let w := infraredLabelFlavor l.1
    have hblack (α : Fin 4) (hα : α.val % 2 = 0) :
        jetBlackLabel (infraredLabelFlavor α) = α := by
      fin_cases α <;> first | rfl | contradiction
    have hwhite (α : Fin 4) (hα : α.val % 2 = 1) :
        jetWhiteLabel (infraredLabelFlavor α) = α := by
      fin_cases α <;> first | rfl | contradiction
    have hleft : (jetBlackLabel w, p.1) = l := Prod.ext (hblack l.1 h.1) rfl
    have hright : (jetWhiteLabel w, p.2) = r :=
      Prod.ext ((congrArg jetWhiteLabel h.2.2).trans (hwhite r.1 h.2.1)) rfl
    have hc' : c ≤ c₀ p := Finset.inf'_le c₀ hp
    have hk' : L₀ p ≤ L := Finset.le_sup' L₀ hp
    have hline := @hBounds p κ₀ ρ₀ O hO j
      (fun i hi => (hz i hi).trans (Finset.inf'_le ε₀ hp)) hRad Γ _ τ hτ w cGram hGram v
    rw [hleft, hright] at hline
    calc
      _ ≤ ∑ q : Q[Γ], ‖(τ w v)⁻¹ * J (q + (v : Q[Γ])) - J q‖ *
          finiteVolumeJetBBFLineWeight Γ (c₀ p / 2) s q := by
        apply Finset.sum_le_sum
        intro q _
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        unfold finiteVolumeJetBBFLineWeight
        gcongr
      _ ≤ (L₀ p / cGram) * (s * d) / s ^ 2 * Real.exp (c₀ p * Real.sqrt (s * d)) :=
        hline
      _ ≤ _ := by gcongr; exact hcCap p
  · have hz (q : Q[Γ]) : J q = 0 := by
      change (ite _ _ _ : ℂ) = _
      rw [ite_eq_right h]
    simp only [hz, mul_zero, sub_zero, norm_zero, zero_mul, Finset.sum_const_zero]
    positivity

end TiltedIsing.Impl.Transfer
