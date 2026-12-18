-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPlanarInputsWeightScale
public import TiltedIsing.Impl.RG.ReferencePlanarPlacedInputWeightScale
public import TiltedIsing.Impl.RG.ReferencePlanarPlacementQuotientInputs
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
import Mathlib.Tactic

/-! # Actual torus–planar placement bound at fixed upper cutoff -/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The tested actual torus placement differs from its planar history
readout by one telescoped incoming quotient defect or one marked
finite-size defect. Both budgets use the same shell and slot order. -/
theorem referencePlanar_p115_actualPlacement_error_of_weightScale
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < Cmix ∧ 0 < Bmix ∧ 0 < κ₀ ∧
    ∀ {r d f q : ℕ} (w : ℝ) (N : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (_hv : Continuous v)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)],
    h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σw → σw ≤ (2 : ℝ)^h →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ κ₀ →
    ∀ (r' f' q' : Fin (r+1) → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (χ' : ∀ i, Fin (q' i) → Bool)
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (_heven : ∀ i, Even (f' i)) (_hEvenOut : Even f)
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (_hF : Measurable F) (K : ℝ), 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K *
      referenceUV_torusSteinerWeight (σw * L) δ (fun i => σw • x i)) →
    ∀ (root : Fin (r+1)),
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
    let μ (i : Fin (r+1)) := referencePlanar_widthCoefficient (r := r' i) w (χ' i) (β i) h N (j₀ i)
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let B₀ := ContinuousLinearMap.mul ℝ ℂ
    let T i := referenceUV_torusCoefficient (r := r' i) L hL v (χ' i) (β i) M h N (j₀ i)
    let τ := referenceUV_coefficientProduct (fun i =>
      referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ' i) (β i) M h N (j₀ i))
    let ν := (τ.withDensity D B₀).map keep
    let I := {i : Fin (r+1) // i ≠ root}
    let s := (2 : ℝ)^h
    let m₀ := m-r
    let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖
    let mass (i : Fin (r+1)) := ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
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
    let mix (i k : Fin (r+1)) := if k = i then T k - W k else if k < i then T k else W k
    let mixMass i k := ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ (fun l => σw • x l)
      ∂(mix i k).variation
    let MixBudget := ∑ i : Fin (r+1), ∑ S ∈ wickSpanningTrees,
      ∑ _ ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        (ENNReal.ofReal (K * ((Cmix*s)^(m-S.toList.length) * A)) *
          ∏ _ : I, ENNReal.ofReal (Bmix * (2 : ℝ)^(-h))) * ∏ k, mixMass i k
    (∀ i, mass i < ⊤) →
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
      ENNReal.ofReal ((4 / 5 : ℝ)^m₀) *
        ‖((L : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[B₀; referenceUV_wrappedCoefficientReanchor L j (referenceUV_wrappedCoefficientReanchor L j ν)]) -
          referencePlanar_p115_placementHistoryPair w h N r' f' q' j₀ χ' β κ t
            E u j hc L F root p‖ₑ ≤
        MixBudget + ∑ S ∈ wickSpanningTrees,
          ∑ _H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
            ENNReal.ofReal K * (E₁ + E₂ + E₃) * ∏ i, mass i := by
  classical
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₁,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hκ₁, hcommon⟩ :=
    referencePlanar_p115_placedShell_planarInputs_error_of_weightScale cstar cmax hcstar hcmax
  obtain ⟨Cmix, Bmix, κ₂, hCmix, hBmix, hκ₂, hmixed⟩ :=
    referencePlanar_placedShell_pair_sub_le_of_weightScale cstar hcstar
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, min κ₁ κ₂,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hCmix, hBmix,
    lt_min hκ₁ hκ₂, ?_⟩
  intro r d f q w N L _ hL hL₁ v hv M h σw _ hh hstop hσw hσws δ hδ hδ₀ r' f' q' _
    χ' j₀ β κ e t E u j heven hEvenOut hc F hF K hK hFw root
    role m n σ pick a E' D μ W keep B₀ T τ ν I s m₀ A mass E₁ E₂ E₃ mix mixMass MixBudget hmass p hp
  have (i : Fin (r+1)) : Nonempty (Fin (f' i) ⊕ Fin (q' i)) := ⟨j₀ i⟩
  have (i : Fin (r+1)) : IsFiniteMeasure (μ i).variation := by
    constructor
    rw [← lintegral_one]
    refine (lintegral_mono (fun x => ?_)).trans_lt (hmass i)
    exact referencePlanar_steinerWeight_one_le _ (by linarith) _
  have (i : Fin (r+1)) : IsFiniteMeasure (T i).variation :=
    referenceUV_torusCoefficient_finiteVariation _ _ _ _ _ _ _ _ _
  have (i : Fin (r+1)) : IsFiniteMeasure (W i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ i) (μ i))
  have hT (i : Fin (r+1)) : ∀ᵐ x ∂(T i).variation, x (j₀ i) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae L hL v hv (χ' i) (β i) M h N (j₀ i)
  have hW (i : Fin (r+1)) : ∀ᵐ x ∂(W i).variation, x (j₀ i) = 0 :=
    referencePlanar_wrappedCoefficient_anchor_ae L (j₀ i) (μ i)
  have hD : Continuous D :=
    referenceUV_torusPlacedCumulant_continuous L hL M (h-1) h β κ E ((monomialBasis d).coord u)
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  let P (V : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
    wrap (((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L
      (referenceUV_wrappedCoefficientReanchor L (j₀ i) (V i)))).withDensity D B₀).map keep)
  have hident : wrap (wrap ν) = P T ∧ P W = P μ :=
    referencePlanar_torusPlacement_eq_of_quotientInputs r' f' q' L hL M h N v hv χ' β μ
      j₀ j heven hEvenOut D keep
  have hm : ‖((L : ℂ)^2)⁻¹ * ∫ᵛ x, F x ∂[B₀; P T - P W]‖ₑ ≤ MixBudget :=
    hmixed L hL hL₁ M h σw hh hstop hσw hσws δ hδ (hδ₀.trans (min_le_right _ _))
      f' q' T W j₀ hT hW β κ e t E u j heven hc F hF K hK hFw root
  let ρ := ENNReal.ofReal ((4 / 5 : ℝ)^m₀)
  let PP := referencePlanar_p115_placementHistoryPair w h N r' f' q' j₀ χ' β κ t E u j hc L F root p
  let commonBudget := ∑ S ∈ wickSpanningTrees,
    ∑ _H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      ENNReal.ofReal K * (E₁ + E₂ + E₃) * ∏ i, mass i
  have hcommon' : ρ * ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, F x ∂[B₀; P μ]) - PP‖ₑ ≤ commonBudget :=
    hcommon w N L hL hL₁ M h σw hh hstop hσw hσws δ hδ (hδ₀.trans (min_le_left _ _))
      r' f' q' χ' j₀ β κ e t E u j heven hc F hF K hK hFw m₀ root hmass le_rfl p hp
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  obtain ⟨K₀, hK₀, hBound⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin f ⊕ Fin q) (σw*L) δ
  have hFb (x) : ‖F x‖ ≤ K*K₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hK]
    exact (hFw x).trans (mul_le_mul' le_rfl (hBound _))
  have hI (V : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (V i).variation] : (P V).Integrable F := by
    let Y i := referenceUV_wrappedCoefficientReanchor L (j₀ i) (V i)
    have (i : Fin (r+1)) : IsFiniteMeasure (Y i).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ i) (V i))
    let product := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (Y i))
    let image := (product.withDensity D B₀).map keep
    have hd : product.Integrable D := referenceUV_torusRestoreProduct_integrable L Y D hD
    have : IsFiniteMeasure (product.withDensity D B₀).variation :=
      referenceUV_withComplexDensity_finiteVariation _ _ hd
    have : IsFiniteMeasure image.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    have : IsFiniteMeasure (P V).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j image)
    exact Integrable.of_bound hF.aestronglyMeasurable (K*K₀) (Eventually.of_forall hFb)
  have hρ : ρ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))
  change ρ * ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, F x ∂[B₀; wrap (wrap ν)]) - PP‖ₑ ≤ MixBudget + commonBudget
  rw [hident.1]
  let c := ((L : ℂ)^2)⁻¹
  let xT := ∫ᵛ x, F x ∂[B₀; P T]
  let xW := ∫ᵛ x, F x ∂[B₀; P W]
  let xP := ∫ᵛ x, F x ∂[B₀; P μ]
  rw [VectorMeasure.integral_sub_vectorMeasure (hI T) (hI W)] at hm
  have hx : xW = xP := by
    change (∫ᵛ x, F x ∂[B₀; P W]) = (∫ᵛ x, F x ∂[B₀; P μ])
    rw [hident.2]
  change ‖c * (xT - xW)‖ₑ ≤ MixBudget at hm
  change ρ * ‖c*xP-PP‖ₑ ≤ commonBudget at hcommon'
  change ρ * ‖c*xT-PP‖ₑ ≤ _
  rw [show c*xT-PP = c*(xT-xW) + (c*xP-PP) by rw [hx]; ring]
  refine (mul_le_mul' le_rfl (enorm_add_le _ _)).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_of_le_one_left' hρ).trans hm) hcommon'

end TiltedIsing.Impl.RG
