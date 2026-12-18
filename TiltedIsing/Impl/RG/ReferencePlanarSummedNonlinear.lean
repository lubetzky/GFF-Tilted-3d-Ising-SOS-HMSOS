-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSummedArity
import TiltedIsing.Impl.RG.ReferencePlanarBranchingSeries
import TiltedIsing.Impl.RG.ReferencePlanarCommonForcing
import Mathlib.Tactic

/-! # The summed nonlinear part of the actual finite-size shell budget -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- With small incoming masses the entire nonlinear shell budget
sums on the common quotient chart. Its finite-size term has one
exponential at the capped spatial scale. -/
theorem referencePlanar_p115_nonlinearBudget_summedNorm_le_of_small
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ c > 0, ∀ (d : ℕ → ℕ → ℕ) (γ ζ : ℝ≥0∞) (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (G J a A : ℝ)
    (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hσ : 0 ≤ σw) (hσs : σw ≤ (2 : ℝ)^h)
    (_hΓ : 1 ≤ (G * (2 : ℝ)^h)/(4/5))
    (_ha : 0 ≤ a) (_hreserve : a + 4 * Real.sqrt ((G * (2 : ℝ)^h)/(4/5)) ≤ A),
    let Γ := (G * (2 : ℝ)^h)/(4/5)
    let η := J * (2 : ℝ)^(-h)
    let e := ENNReal.ofReal (Real.exp (-c * √(σw * L)))
    let η₀ := ENNReal.ofReal (η/Γ)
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
    let Z (b r q : ℕ) := if hp : 0 < r+q then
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
    η₀ * mass both ≤ 1 → η₀ * mass planar ≤ 1 →
    (∑' b : ℕ, ∑' r, ∑' q, γ^r * ζ^q * Z (b+2) r q) ≤
      η₀ * mass both * mass diff + (2+ENNReal.ofReal K₂) * e * mass planar * (η₀ * mass planar) := by
  classical
  obtain ⟨c, hc, H⟩ := referencePlanar_p115_commonFiniteSizeForcing c₁ c₂ c₃ hc₁ hc₂ hc₃
  refine ⟨c, hc, ?_⟩
  intro d γ ζ w L instL hL M h σw instScaled N δ v U hU G J a A
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hσ hσs hΓ ha hreserve
    Γ η e η₀ P W T torusMass planar both diff k Z mass hM hP
  obtain ⟨hD₁, hD₂, hD₃⟩ := H L ((2 : ℝ)^h) σw hL.le hσ hσs
  have hη : 0 ≤ η := mul_nonneg hJ (by positivity)
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  refine referencePlanar_p115_branchingSeries_le_of_arityBounds η₀ (mass both) (mass planar)
    (mass diff) (ENNReal.ofReal K₂) e (fun b => ∑' r, ∑' q, γ^r * ζ^q * Z (b+2) r q) hM hP ?_
  intro b
  have hb : 2 ≤ b+2 := by omega
  have hs := referencePlanar_p115_assembledArityBudget_summedNorm_le
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix (b+2) d γ ζ w L hL M h σw N δ v U hU G J a A e
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ hb hΓ ha hreserve
  change ((b+2).factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * Z (b+2) r q) ≤
    ENNReal.ofReal (((b+2-2).factorial : ℝ) / (4 : ℝ)^(b+2) * (η/Γ)^(b+2-1)) *
      (((b+2 : ℕ) : ℝ≥0∞) * (mass diff * (mass both)^(b+2-1)) +
        (2 * ((b+2-1 : ℕ) : ℝ≥0∞) + ENNReal.ofReal K₂) * e * (mass planar)^(b+2)) at hs
  rw [Nat.add_sub_cancel, show b+2-1 = b+1 by omega,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (b.factorial : ℝ) / (4 : ℝ)^(b+2)),
    ENNReal.ofReal_pow (div_nonneg hη hΓ₀), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_ofNat] at hs
  exact hs

end TiltedIsing.Impl.RG
