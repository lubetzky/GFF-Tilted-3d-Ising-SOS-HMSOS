-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetTransport
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceParentAxis
import Mathlib.Tactic

/-! # The marked parent row in rescaled jet coordinates -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The ordinary and displaced endpoints of an axis difference have
the same jet orders. The common row rescaling can be taken outside the
entire axis sum (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedAxisRow_rescaleJets
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {κ s : ℝ}
    (hs : 0 < s) (l m : JetLeg × (ℤ × ℤ)) (black : Bool) (u : ℤ × ℤ) :
    sourceRGSelectedAxisRow (sourceRGRescaledPairing g s) κ s (l, m) black u =
      (s ^ (l.1.2.order + m.1.2.order))⁻¹ *
        sourceRGSelectedAxisRow g κ s (l, m) black u := by
  unfold sourceRGSelectedAxisRow
  simp only [sourceRGRescaledPairing, jetKernelOneStepJetPairing, ← mul_sub,
    norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    pow_add, mul_inv_rev, mul_add, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

/-- Selected rows of the actual matched shell have a uniform spatial
budget in the same rescaled jet coordinates as their moved Wick history
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_rescaledParentAxisRow_of_causal (D : AdaptedInfraredCutoffData) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
      ∀ {κFlow ρ K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρ),
        O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
        ∀ (j : ℕ) {κ : ℝ}, κ ≤ c / 2 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
          (v : {v : Fin (r + 1) // v ≠ root}) (black : Bool) (u : ℤ × ℤ),
          let s := infraredScale D.shell j
          let g := sourceRGRescaledPairing (sourceRGPairing D O.normalizedShells j) s
          let endpoints := jetKernelOneStepParentEndpoints a h root pivot y v
          let row t := sourceRGSelectedAxisRow g κ s (endpoints t) black u
          Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖) := by
  obtain ⟨ε, C, c, hε, hC, hc, H⟩ := matchedBulkFlow_parentAxisRow_of_causal D
  refine ⟨ε, C, c, hε, hC, hc, ?_⟩
  intro κFlow ρ K O hflow hnorm hsmall j κ hκ r q n a h root pivot y v black u s g endpoints row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let g₀ := sourceRGPairing D O.normalizedShells j
  let row₀ t := sourceRGSelectedAxisRow g₀ κ s (endpoints t) black u
  let d := (endpoints 0).1.1.2.order + (endpoints 0).2.1.2.order
  let A := (s ^ d)⁻¹
  have hrow : row = fun t => A * row₀ t := by
    funext t
    have h₁ : (endpoints t).1.1 = (endpoints 0).1.1 := rfl
    have h₂ : (endpoints t).2.1 = (endpoints 0).2.1 := rfl
    simpa only [row, row₀, g, g₀, A, d, h₁, h₂] using
      sourceRGSelectedAxisRow_rescaleJets g₀ (κ := κ) hs
        (endpoints t).1 (endpoints t).2 black u
  obtain ⟨hS, hM⟩ := H O hflow hnorm hsmall j hκ a h root pivot y v black u
  change Summable row₀ at hS
  change (∑' t, row₀ t) ≤
    C * s ^ (1 + (endpoints 0).1.1.2.order + (endpoints 0).2.1.2.order) *
      (s * ‖rgIntegerDisplacement u‖) at hM
  rw [Nat.add_assoc] at hM
  change (∑' t, row₀ t) ≤ C * s ^ (1 + d) * (s * ‖rgIntegerDisplacement u‖) at hM
  rw [hrow]
  refine ⟨hS.mul_left A, ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hM (by dsimp only [A]; positivity)).trans_eq
  rw [pow_add, pow_one]
  dsimp only [A]
  field_simp [hs.ne']

end TiltedIsing.Impl.RG
