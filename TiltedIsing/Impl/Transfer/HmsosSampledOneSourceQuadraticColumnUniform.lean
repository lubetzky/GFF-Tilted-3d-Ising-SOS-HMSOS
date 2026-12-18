-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticOutgoingCount
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticSeries
import Mathlib.Tactic

/-! # Uniform signed outgoing sum of a centered quadratic column -/

public section

namespace TiltedIsing.Impl.RG

/-- Sum the signed centered quadratic column over all positive outgoing
degrees, arities and marked slots at the actual causal shell. The uniform
complete-degree estimate pays the displacement from the existing first
moment on each column. The result carries one ordinary factor
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceQuadraticSeries_of_uniformShellRows
    {M J L : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hL : 0 ≤ L) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ → ∃ B : ℝ, 0 < B ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
    ∀ {κFlow ρFlow K ρ c₁ cΓ C A : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (max C c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2)
    (j : ℕ) (α : Fin 2 → JetLeg) (hα : jetWordOrder α = 0)
    (x : Fin 2 → ℤ × ℤ) (_hx : x ≠ 0),
    let s := infraredScale D.shell j
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let U := sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩
    let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
    let Q (z : I) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
    let valid (z : I) := z.2.2 z.2.1 = 2 ∧ ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
    HmsosSampledCenteredSourceShell D j g κ c₁ cΓ C L →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ A * O.dBeta →
    ∃ raw : (z : {z : I // valid z}) → (q : Q z.val) →
        (Fin q.datum.external → JetLeg) → (Fin q.datum.external → ℤ × ℤ) → ℂ,
      (∀ (z : {z : I // valid z}) (q : Q z.val),
        SourceRGBilinearOutgoingRepresents D j g q.datum z.val.2.1
          (finCongr (by
            rw [q.datum.length]
            change 2 = z.val.2.2 z.val.2.1 - 2 + 2
            rw [z.property.1]))
          (Function.update (fun _ => V.value) z.val.2.1 U) (raw z q)) ∧
      let Fiber (z : {z : I // valid z}) := Σ q : Q z.val,
        (Fin (2 * q.orderExcess + 2) → JetLeg) × (Fin (2 * q.orderExcess + 2) → ℤ × ℤ)
      let F (u : Σ z : {z : I // valid z}, Fiber z) :=
        sourceRGBilinearOutgoingTerm (raw u.1 u.2.1) ζ κ ρ s u.2.1.orderExcess u.2.2
      Summable F ∧ (∑' u, F u) ≤ (2 * B * (max C c₁ / cΓ) * A) * O.dBeta * (4 * Real.exp 1 * Real.sqrt 2) := by
  obtain ⟨κ₀, hκ₀, hResult⟩ :=
    hmsosSampledOneSourceQuadraticCompleteBlock_of_uniformShellRows hM hJ hL
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hcap
  obtain ⟨B, hB, hblock⟩ := hResult hκ hcap
  refine ⟨B, hB, ?_⟩
  intro D hDM hDJ hcut κFlow ρFlow K ρ c₁ cΓ C A O hcausal hnorm hnormSmall hρ hdegree
    hsmall j α hα x hx s g ζ V U I Q valid H hV hVbound
  have hlam : 0 ≤ max C c₁ / cΓ :=
    div_nonneg (H.control.line_pos.le.trans (le_max_right _ _)) H.control.gram_pos.le
  refine hmsosSampledOneSourceQuadraticSeries_of_completeBlocks O hcausal hnorm hnormSmall
    hρ hdegree hlam hB.le hsmall j α hα x hx hV hVbound ?_
  intro b hb mass hmass P z hz
  exact hblock D hDM hDJ hcut j hb hρ H ζ V ⟨0, α, x⟩ hα hV hmass
    (by omega) z.2.2 z.2.1 hz.1 hz.2

end TiltedIsing.Impl.RG
