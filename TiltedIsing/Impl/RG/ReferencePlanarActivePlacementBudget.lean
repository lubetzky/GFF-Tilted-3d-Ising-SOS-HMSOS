-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActualPlacementWeightScale
public import TiltedIsing.Impl.RG.ReferencePlanarTestedActivePlacements
import Mathlib.Tactic

/-! # Test-independent bounds for active placements -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The sum of the mixed incoming defect and the three planar-history
finite-size defects for one active placement, with the reserve divided out. -/
@[expose] noncomputable def referencePlanar_p115_activePlacementBudget
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {b d f : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (N : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ)
    (σw : ℝ) [Fact (0 < σw * L)] (δ : ℝ)
    (r' f' q' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (χ' : ∀ i, Fin (q' i) → Bool) (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (root : Fin b) : ℝ≥0∞ :=
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    let μ (i : Fin b) := referencePlanar_widthCoefficient (r := r' i) w (χ' i) (β i) h N (j₀ i)
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let T (i : Fin b) := referenceUV_torusCoefficient (r := r' i) L hL v (χ' i) (β i) M h N (j₀ i)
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
    let mix (i k : Fin b) := if k = i then T k - W k else if k < i then T k else W k
    let mixMass i k := ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ (fun l => σw • x l)
      ∂(mix i k).variation
    let MixBudget := ∑ i : Fin b, ∑ S ∈ wickSpanningTrees,
      ∑ _ ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        (ENNReal.ofReal ((Cmix*s)^(m-S.toList.length) * A) *
          ∏ _ : I, ENNReal.ofReal (Bmix * (2 : ℝ)^(-h))) * ∏ k, mixMass i k
    (MixBudget + ∑ S ∈ wickSpanningTrees,
      ∑ _H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        (E₁ + E₂ + E₃) * ∏ i, mass i) / ENNReal.ofReal ((4 / 5 : ℝ)^m₀)

set_option backward.isDefEq.respectTransparency false in
/-- With the wrapping side equal to the torus side, each active placement
has a budget independent of the test. The placement reserve is divided
out explicitly so the budget can be summed over incoming blocks.
The spatial scale in the incoming weights may be capped in the ultraviolet. -/
theorem referencePlanar_p115_activePlacement_error_of_weightedInputs
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < Cmix ∧ 0 < Bmix ∧ 0 < κ₀ ∧
    ∀ {b d f q : ℕ} (w : ℝ) (N : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (_hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (_hv : Continuous v)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)],
    h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σw → σw ≤ (2 : ℝ)^h →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ κ₀ →
    0 < b →
    ∀ (r' f' q' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (χ' : ∀ i, Fin (q' i) → Bool)
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (_heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (root : Fin b),
    (∀ i, (∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
        (fun j => σw • x j)
        ∂(referencePlanar_widthCoefficient (r := r' i) w (χ' i) (β i) h N (j₀ i)).variation) < ⊤) →
    ∀ (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ), Measurable F →
      (∀ x, ‖F x‖ₑ ≤
        referenceUV_torusSteinerWeight (σw*L) δ (fun i => σw • x i)) →
    let p := (referencePlanar_placedHistory_externalOrder β κ hc e).choose
    ‖referencePlanar_p115_activePlacementPair L hL M h N v r' f' q' χ' j₀ t E u j β κ e L F -
        referencePlanar_p115_placementHistoryPair w h N r' f' q' j₀ χ' β κ t E u j hc L F root p‖ₑ ≤
      referencePlanar_p115_activePlacementBudget
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL N v M h σw δ r' f' q' χ' j₀ β κ E u hc root := by
  classical
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hCmix, hBmix, hκ₀, hplace⟩ :=
    referencePlanar_p115_actualPlacement_error_of_weightScale cstar cmax hcstar hcmax
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hCmix, hBmix, hκ₀, ?_⟩
  intro b d f q w N L instL hL hL₁ v hv M h σw instScaled hh hstop hσw hσws δ hδ hδ₀ hb
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  intro r' f' q' instOcc χ' j₀ β κ e t E u j heven hc root
    hmass F hF hFw p
  have hp := (referencePlanar_placedHistory_externalOrder β κ hc e).choose_spec
  have hn : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .external = f := by simpa only [Fintype.card_fin] using Fintype.card_congr p
  have hf : Even f := hn ▸ referencePlanar_placedHistory_external_even β κ hc heven
  unfold referencePlanar_p115_activePlacementBudget
  dsimp only
  have hρ : ENNReal.ofReal ((4 / 5 : ℝ)^(firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack - (r.succ-1))) ≠ 0 := by positivity
  apply (ENNReal.le_div_iff_mul_le (Or.inl hρ) (Or.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm]
  have htest (x) : ‖F x‖ₑ ≤ ENNReal.ofReal (1 : ℝ) *
      referenceUV_torusSteinerWeight (σw*L) δ (fun i => σw • x i) := by
    simpa only [ENNReal.ofReal_one, one_mul] using hFw x
  have H := hplace w N L hL hL₁ v hv M h σw hh hstop hσw hσws δ hδ hδ₀ r' f' q' χ' j₀ β κ
    e t E u j heven hf hc F hF 1 zero_le_one htest root hmass p hp
  unfold referencePlanar_p115_activePlacementPair
  simpa only [Nat.succ_sub_one, one_mul, ENNReal.ofReal_one] using H

end TiltedIsing.Impl.RG
