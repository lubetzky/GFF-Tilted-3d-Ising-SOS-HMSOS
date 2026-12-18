-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOrdinaryBudget
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingSeries
import Mathlib.Tactic

/-! # Absolute branching sums in the sampled one-source chart -/

public section

namespace TiltedIsing.Impl.RG

/-- Sum signed branching data, including their output positions, with one
factor of the actual ordinary input mass. A complete-degree block may
include several outgoing rows or a separate localized row in its fiber.
The absolute bound permits regrouping before taking the local readout or
testing the remainder (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceBranchingSum_of_countedFiberMass
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    {κ ρ cΓ lam B M : ℝ} (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hd : lam * (M * O.dBeta) ≤ 1 / 2) (j : ℕ)
    (P : ℕ → ℝ) (hP₀ : ∀ n, 0 ≤ P n) (hP : Summable P) :
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let ζ := O.prescribedHistory.normalization j
    let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
    let N := V.oneStepInputDegreeMass κ ρ s
    let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρ
    let C (z : I) := jetKernelOneStepCountedBranching z.2.2 a τ lam *
      ∏ l, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P l (z.2.2 l)
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    ∀ (X : I → Type*) (T : (z : I) → X z → ℂ),
      (∀ z, Summable (fun x => ‖T z x‖) ∧ (∑' x, ‖T z x‖) ≤ B * C z) →
      Summable (fun u : Σ z, X z => ‖T u.1 u.2‖) ∧
        (∑' u : Σ z, X z, ‖T u.1 u.2‖) ≤
          (2 * B * lam * M) * O.dBeta * ∑' n, P n := by
  intro s V ζ I N a τ C hV hVbound X T hX
  obtain ⟨ha, hτ, hreserve⟩ :=
    O.bilinearOutgoingReserve_of_causal hcausal hnorm hnormSmall hρ hdegree j
  have hNsum : (∑' n, N n) = (V.normAt κ ρ s).toReal := hV.tsum_oneStepInputDegreeMass
  have hsmall : lam * (∑' n, N n) ≤ 1 / 2 := by
    rw [hNsum]
    exact (mul_le_mul_of_nonneg_left hVbound hlam).trans hd
  let G (z : I) := ∑' x, ‖T z x‖
  have hG (z : I) : ‖(G z : ℂ)‖ = G z := by
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  obtain ⟨hGsum, hGbound⟩ :=
    sourceFlowBranchingSeries_of_counted_bound ha hτ hlam hB hreserve
      (V.oneStepInputDegreeMass_nonneg κ ρ s) hP₀ hV.oneStepInputDegreeMass_summable hP hsmall
      (fun r i f => (G ⟨r, i, f⟩ : ℂ))
      (fun r i f => (hG ⟨r, i, f⟩).trans_le (hX ⟨r, i, f⟩).2)
  change Summable (fun z : I => ‖(G z : ℂ)‖) at hGsum
  change (∑' z : I, ‖(G z : ℂ)‖) ≤ B * (2 * (lam * (∑' n, N n)) * ∑' n, P n) at hGbound
  simp only [hG] at hGsum hGbound
  have hsum : Summable (fun u : Σ z, X z => ‖T u.1 u.2‖) :=
    (summable_sigma_of_nonneg (fun u : Σ z, X z => norm_nonneg (T u.1 u.2))).mpr
      ⟨fun z => (hX z).1, hGsum⟩
  refine ⟨hsum, ?_⟩
  rw [Summable.tsum_sigma' (fun z => (hX z).1) hsum]
  calc
    _ ≤ B * (2 * (lam * (V.normAt κ ρ s).toReal) * ∑' n, P n) := by
      rw [← hNsum]
      exact hGbound
    _ = (2 * B * lam) * (V.normAt κ ρ s).toReal * ∑' n, P n := by ring
    _ ≤ (2 * B * lam) * (M * O.dBeta) * ∑' n, P n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVbound (by positivity)) (tsum_nonneg hP₀)
    _ = _ := by ring

end TiltedIsing.Impl.RG
