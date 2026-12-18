-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputPlacementWindingCapped
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputPlaneBlock
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockCount
import TiltedIsing.Impl.RG.FirstTreesExternalWords

/-! # History counting for a balanced placement of the native residual -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- Count the balanced placement error with its actual history multiplicity.
The output color matches the chosen retained labels, so the same budget
can be summed over colors with the existing placement count. -/
theorem nativeUVC3PinnedInputPlacement_error_le_historyBudget (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
    ∀ {b d f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ (M h : ℕ), h+1 ≤ M → ∀ (δ' : ℝ), 0 ≤ δ' → δ' ≤ δ →
    ∀ (f' q' : Fin b → ℕ), (∀ i, 0 < f' i + q' i) →
    ∀ (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)),
    (∀ i, ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0) →
    ∀ (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin 0 ≃ Σ i, Fin (q' i))
    (hk : referenceUV_hasUniquePlacementLabels κ) (α : Fin f → Bool × Bool)
    (ha : ∀ i, α i = β (e i).1 (e i).2.val) (he : e = referenceUV_placedSlotEquiv κ hk)
    (g : Fin f → Fin (2*d)) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin 0),
    (∀ i, Even (f' i)) →
    ∀ (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ), Measurable F →
    (∀ x, ‖F x‖ₑ ≤ referenceUV_torusSteinerWeight L δ' x) →
    ∀ root : Fin b,
      let mass i := ∫⁻ x, referencePlanar_steinerWeight (δ'+c/2) x ∂(μ i).variation
      (∀ i, mass i < ⊤) →
      let p := (referencePlanar_placedHistory_externalOrder β κ hc e).choose
      let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ g
      let V := nativeUVC3PinnedInputPlacement L hL M h (h+1 : ℕ) β κ e t E u
        (fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i))
      ‖((L : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_wrappedCoefficientReanchor L j V]) -
        nativeUVC3PlanarPlacementReadoutOnArity f' q' β κ E u hc L (h+1 : ℕ) j F root p μ‖ₑ ≤
        referenceUV_torusPlacementHistoryBudget f' (10800 * (2 : ℝ)^(h+1))
          (ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ))))
          (ENNReal.ofReal (B * Real.exp (-c*√(L/4))) * ∏ i, mass i) α β κ := by
  classical
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, H⟩ :=
    nativeUVC3PinnedInputPlacement_pair_sub_plane_le_of_rate_cap cmax hcmax
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, ?_⟩
  intro b d f
  cases b with
  | zero =>
    intro L _ hL hside M h hM δ' hδ' hsmall f' q' hf μ _ j₀ hμ β κ e t hk α ha he g u j
      heven hb F hF hFw root
    exact Fin.elim0 root
  | succ b =>
    intro L _ hL hside M h hM δ' hδ' hsmall f' q' hf μ _ j₀ hμ β κ e t hk α ha he g u j
      heven hb F hF hFw root mass hmass p E V
    subst e
    have hp := (referencePlanar_placedHistory_externalOrder β κ hb (referenceUV_placedSlotEquiv κ hk)).choose_spec
    have htest x : ‖F x‖ₑ ≤ ENNReal.ofReal 1 * referenceUV_torusSteinerWeight L δ' x := by
      simpa only [ENNReal.ofReal_one, one_mul] using hFw x
    have hpair := H L hL hside M h hM δ' hδ' hsmall f' q' hf μ j₀ hμ β κ
      (referenceUV_placedSlotEquiv κ hk) t E u j heven hb F hF 1 zero_le_one htest root hmass p hp
    dsimp only at hpair
    refine hpair.trans ?_
    unfold referenceUV_torusPlacementHistoryBudget
    simp only [dite_eq_left hk, ite_eq_left ha, dite_eq_left hb]
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let pick := (firstTreeBalancedRoleEnum role hb).trans (jetKernelOneStepInputEnum f').symm
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    have he' : E' = (Pi.basisFun ℂ (Fin (2*d))) ∘ (g ∘ p) := by
      funext i
      dsimp only [E']
      rw [hp i, referenceUV_placedSlotEquiv_apply κ hk]
      rfl
    have hcoord : ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖ ≤ 1 := by
      rw [he']
      exact (firstTreeExternalBasisWord_coord_norm (g ∘ p) u).trans (by split_ifs <;> norm_num)
    apply Finset.sum_le_sum
    intro S hS
    have hlen : S.toList.length = b := by
      rw [Finset.length_toList]
      have ht := wickSpanningTrees_card hS
      rw [Fintype.card_fin] at ht
      omega
    apply Finset.sum_le_sum
    intro _ _
    rw [hlen, Nat.succ_sub_one]
    simp only [one_mul]
    let G := (10800 * (2 : ℝ)^(h+1))^(m-b)
    let W := Real.exp (-c * √(L/4))
    have hfactor :
        ENNReal.ofReal (‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖ * (B*G*W)) ≤
          ENNReal.ofReal (B*W) * ENNReal.ofReal G := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hB.le (Real.exp_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 1 * (B*G*W) := mul_le_mul_of_nonneg_right hcoord (by positivity)
        _ = _ := by ring
    refine (mul_le_mul' (mul_le_mul' hfactor le_rfl) le_rfl).trans_eq ?_
    dsimp only [G, W, m, role, mass]
    ac_rfl

end TiltedIsing.Impl.Reference
