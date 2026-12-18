-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAritySeries
import Mathlib.Tactic

/-! # Joint-order estimate for the actual nonlinear finite-size shell budget -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- At each nonlinear arity the joint shell budget is controlled by
one incoming defect times ordinary incoming masses, plus the
finite-size forcing times planar masses. -/
theorem referencePlanar_p115_assembledArityBudget_summedNorm_le
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    (b : ℕ) (d : ℕ → ℕ → ℕ) (γ ζ : ℝ≥0∞) (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (G J a A : ℝ) (D : ℝ≥0∞)
    (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hD₁ : ENNReal.ofReal (Real.exp (-c₁ * √((2 : ℝ)^h * L))) ≤ D)
    (hD₂ : ENNReal.ofReal (Real.exp (-c₂ * √(σw * (L/4)))) ≤ D)
    (hD₃ : ENNReal.ofReal (Real.exp (-c₃ * √((2 : ℝ)^h * (L/2)))) ≤ D)
    (hb : 2 ≤ b) (hΓ : 1 ≤ (G * (2 : ℝ)^h)/(4/5))
    (ha : 0 ≤ a) (hreserve : a + 4 * Real.sqrt ((G * (2 : ℝ)^h)/(4/5)) ≤ A) :
    let Γ := (G * (2 : ℝ)^h)/(4/5)
    let η := J * (2 : ℝ)^(-h)
    let E := (2 * (↑(b-1) : ℝ≥0∞) + ENNReal.ofReal K₂) * D
    let P (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referencePlanar_widthCoefficient (r := r) w χ β h N j
    let W r q f χ β j := referenceUV_wrappedCoefficientReanchor L j (P r q f χ β j)
    let T (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referenceUV_torusCoefficient (r := r) L hL v χ β M h N j
    let torusMass (q f : ℕ) (K : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ (fun l => σw • x l) ∂K.variation
    let planar r q f χ β j := ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun l => σw • x l) ∂(P r q f χ β j).variation
    let both r q f χ β j := torusMass q f (T r q f χ β j) + torusMass q f (W r q f χ β j)
    let diff r q f χ β j := torusMass q f (T r q f χ β j - W r q f χ β j)
    let k (r q : ℕ) := 2*(r+q)
    let Z (r q : ℕ) := if hp : 0 < r+q then
      letI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
      letI : DecidablePred (fun S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) (k r q)) =>
        referenceUV_fullIncomingFamily S) := Classical.decPred _
      let V := {S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) (k r q)) //
        referenceUV_fullIncomingFamily S}
      ∑ S : V, if S.val.card = b then
        ∑ u ∈ U r q, ENNReal.ofReal (a^u.card) *
          ∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
            referencePlanar_p115_assembledBlockBudget (r := r) (q := q)
              C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val
              (referenceUV_incomingBlockEnumeration (r := r) (q := q) S.val S.property)
              (referencePlanar_p115_fullIncomingFamily_nonempty S.property) χ u α
      else 0
    else 0
    let mass X := referenceUV_uvJointMass γ ζ (referencePlanar_p115_inputMass A X)
    (b.factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * Z r q) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (η/Γ)^(b-1)) *
        ((b : ℝ≥0∞) * (mass diff * (mass both)^(b-1)) + E * (mass planar)^b) := by
  classical
  intro Γ η E P W T torusMass planar both diff k Z mass
  apply referencePlanar_p115_aritySeries_le_of_allocationBounds b k γ ζ _ E
    (referencePlanar_p115_inputMass A both) (referencePlanar_p115_inputMass A diff)
    (referencePlanar_p115_inputMass A planar) Z
  intro r q
  by_cases hp : 0 < r+q
  · let : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
    simpa only [Z, dite_eq_left hp] using
      referencePlanar_p115_assembledArityBudget_weighted_le (r := r) (q := q) (k := k r q)
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix b w L hL M h σw N δ v (U r q) (hU r q)
        G J a A D hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃
        hb hΓ ha hreserve
  · simp only [Z, dite_eq_right hp, mul_zero, zero_le]

end TiltedIsing.Impl.RG
