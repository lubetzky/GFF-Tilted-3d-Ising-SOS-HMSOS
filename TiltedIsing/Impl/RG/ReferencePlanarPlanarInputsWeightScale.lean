-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBlockPlacementLimit
public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparisonWeightScale
import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointSupport
import Mathlib.Tactic

/-! # Finite-size history error with the actual planar inputs -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The normalized torus contraction of the signed periodizations of the
planar inputs differs from the corresponding planar placement readout
by the three capped per-history errors. This compares the same placement
and external ordering as in the fixed-cutoff shell identity. -/
theorem referencePlanar_p115_placedShell_planarInputs_error_of_weightScale
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < κ₀ ∧
    ∀ {b d f q : ℕ} (w : ℝ) (N : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)],
    h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σw → σw ≤ (2 : ℝ)^h →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ κ₀ →
    ∀ (r' f' q' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (χ' : ∀ i, Fin (q' i) → Bool)
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (_heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (_hF : Measurable F) (K : ℝ), 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K *
      referenceUV_torusSteinerWeight (σw * L) δ (fun i => σw • x i)) →
    ∀ (degree : ℕ) (root : Fin b),
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    let D (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance L hL (h-1) h M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let μ (i : Fin b) := referencePlanar_widthCoefficient (r := r' i) w (χ' i) (β i) h N (j₀ i)
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let B₀ := ContinuousLinearMap.mul ℝ ℂ
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))
    let ν := (τ.withDensity D B₀).map keep
    let I := {i : Fin b // i ≠ root}
    let s := (2 : ℝ)^h
    let m₀ := m-(b-1)
    let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖
    let mass (i : Fin b) := ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun j => σw • x j) ∂(μ i).variation
    let E₁ := ENNReal.ofReal (A * (B*s)^m₀) *
      (∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₁ * (2 : ℝ)^(-h) * Real.exp (-c₁ * √(s * L)))
        else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h)))
    let E₂ := ENNReal.ofReal A *
      (ENNReal.ofReal ((C₂*s)^m₀ * (K₂ * Real.exp (-c₂ * √(σw*(L/4))))) *
        ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)))
    let E₃ := ENNReal.ofReal ((B₃*s)^m₀ * A) *
      (∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₃ * (2 : ℝ)^(-h) * Real.exp (-c₃ * √(s * (L/2))))
        else ENNReal.ofReal (C₃ * (2 : ℝ)^(-h)))
    (∀ i, mass i < ⊤) → m₀ ≤ degree →
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
      ENNReal.ofReal ((4 / 5 : ℝ)^degree) *
        ‖((L : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[B₀; referenceUV_wrappedCoefficientReanchor L j ν]) -
          referencePlanar_p115_placementHistoryPair w h N r' f' q' j₀ χ' β κ t
            E u j hc L F root p‖ₑ ≤
        ∑ S ∈ wickSpanningTrees, ∑ _H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ENNReal.ofReal K * (E₁ + E₂ + E₃) * ∏ i, mass i := by
  classical
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hκ₀, hbound⟩ :=
    referencePlanar_placedShell_pair_sub_planarHistories_le_of_weightScale cstar cmax hcstar hcmax
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hκ₀, ?_⟩
  intro b d f q w N L _ hL hL₁ M h σw _ hh hstop hσw hσws δ hδ hδ₀
    r' f' q' _ χ' j₀ β κ e t E u j heven hc F hF K hK hFw degree root
  cases b with
  | zero => exact Fin.elim0 root
  | succ r =>
    intro role m n σ pick a E' D μ W keep B₀ τ ν I s m₀ A mass E₁ E₂ E₃ hmass hd p hp
    haveI (i : Fin (r+1)) : Nonempty (Fin (f' i) ⊕ Fin (q' i)) := ⟨j₀ i⟩
    haveI (i : Fin (r+1)) : IsFiniteMeasure (μ i).variation := by
      constructor
      rw [← lintegral_one]
      refine (lintegral_mono (fun x => ?_)).trans_lt (hmass i)
      exact referencePlanar_steinerWeight_one_le _ (by linarith) _
    have hpin (i : Fin (r+1)) : ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0 :=
      referencePlanar_widthCoefficient_anchor_ae w (χ' i) (β i) h N (j₀ i)
    have hd' : m-r ≤ degree := by
      simpa only [m₀, Nat.add_sub_cancel] using hd
    have hcmp := hbound L hL hL₁ M h σw hh hstop hσw hσws δ hδ hδ₀ f' q' μ j₀ hpin
      β κ e t E u j heven hc F hF K hK hFw degree root hmass hd' p hp
    simp only [referenceUV_squareCellLift_zero] at hcmp
    dsimp only [referencePlanar_p115_placementHistoryPair, Nat.casesAuxOn, m₀]
    exact hcmp

end TiltedIsing.Impl.RG
