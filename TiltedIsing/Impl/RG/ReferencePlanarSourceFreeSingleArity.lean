-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSourceFreeSingleBlock
public import TiltedIsing.Impl.RG.ReferencePlanarCanonicalExteriors
import TiltedIsing.Impl.RG.ReferencePlanarScaleReserves
import Mathlib.Tactic

/-! # The source-free one-block degree estimate at a fixed coupling order -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The one-block families at a fixed source-free coupling order
have distinct incoming degrees, so their norm sum costs only the
original incoming mass with the single-pair reserve. -/
theorem referencePlanar_p115_sourceFree_singleArity_weightedBudget_le
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    (r : ℕ) (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (G J ε : ℝ) (D : ℝ≥0∞)
    (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hD₁ : ENNReal.ofReal (Real.exp (-c₁ * √((2 : ℝ)^h * L))) ≤ D)
    (hD₂ : ENNReal.ofReal (Real.exp (-c₂ * √(σw * (L/4)))) ≤ D)
    (hD₃ : ENNReal.ofReal (Real.exp (-c₃ * √((2 : ℝ)^h * (L/2)))) ≤ D)
    (hε : 0 < ε) (hsmall : Real.sqrt (G/(4/5)) * ε ≤ 1/64) :
    let P (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referencePlanar_widthCoefficient (r := r) w χ β h N j
    let W r q f χ β j := referenceUV_wrappedCoefficientReanchor L j (P r q f χ β j)
    let T (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referenceUV_torusCoefficient (r := r) L hL v χ β M h N j
    let torusMass (q f : ℕ) (K : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ (fun l => σw • x l) ∂K.variation
    let planar r q f χ β j := ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun l => σw • x l) ∂(P r q f χ β j).variation
    let diff r q f χ β j := torusMass q f (T r q f χ β j - W r q f χ β j)
    let A := referenceUV_fermionFugacity ε h
    let a := referenceUV_fermionFugacity ε (h-1)
    let U := referencePlanar_p115_canonicalExteriors r
    let families := referenceUV_incomingFamilies (r := r) (q := 0)
    let V := {S : families // S.val.card = 1}
    let hne (S : V) : S.val.val.Nonempty := Finset.card_pos.mp (S.property.symm ▸ Nat.one_pos)
    let χ : Fin 0 → Bool := Fin.elim0
    let D₁ := ENNReal.ofReal K₂ * D
    (∑ S : V, ∑ u ∈ U, ENNReal.ofReal (a^u.card) *
      ∑ α : Fin u.card → Bool × Bool,
        referencePlanar_p115_assembledBlockBudget (r := r) (q := 0)
          C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val.val
          (referenceUV_incomingBlockEnumeration (r := r) (q := 0) S.val.val (referenceUV_incomingFamily_full S.val))
          (hne S) χ u α) ≤
      (1/32 : ℝ≥0∞) * ((∑' f, referencePlanar_p115_inputMass A diff r 0 f) +
        D₁ * ∑' f, referencePlanar_p115_inputMass A planar r 0 f) := by
  classical
  intro P W T torusMass planar diff A a U families V hne χ D₁
  let Z (S : V) := ∑ u ∈ U, ENNReal.ofReal (a^u.card) *
    ∑ α : Fin u.card → Bool × Bool,
      referencePlanar_p115_assembledBlockBudget (r := r) (q := 0)
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val.val
        (referenceUV_incomingBlockEnumeration (r := r) (q := 0) S.val.val (referenceUV_incomingFamily_full S.val))
        (hne S) χ u α
  let root (S : V) : S.val.val := ⟨(hne S).choose, (hne S).choose_spec⟩
  let f (S : V) := (root S).val.2.val
  have hsing (S : V) : S.val.val = {(root S).val} := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp S.property
    have hx' : x = (root S).val := (Finset.mem_singleton.mp (hx ▸ (root S).property)).symm
    rwa [← hx']
  have hinj : Function.Injective f := by
    intro S S' hf
    apply Subtype.ext
    apply Subtype.ext
    rw [hsing S, hsing S']
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      have hlabel (T : V) :=
        (referenceUV_singleIncomingBlock_orders (r := r) (q := 0) T.val.val
          (referenceUV_incomingFamily_full T.val) T.property
          (referenceUV_incomingBlockEnumeration (r := r) (q := 0) T.val.val
            (referenceUV_incomingFamily_full T.val)) (root T)).1
      exact (hlabel S).trans (hlabel S').symm
    · exact Fin.ext hf
  obtain ⟨hA, _, hreserve, hgram⟩ := referencePlanar_p115_scaleReserves_of_small G ε hG hε h hsmall
  have ha : 0 ≤ a := by dsimp [a, referenceUV_fermionFugacity]; positivity
  have ha' : a = A / Real.sqrt 2 := referenceUV_fermionFugacity_pred ε h
  let X f := referencePlanar_p115_inputMass A diff r 0 f +
    D₁ * referencePlanar_p115_inputMass A planar r 0 f
  have hZ (S : V) : Z S ≤ (1/32 : ℝ≥0∞) * X (f S) := by
    refine (referencePlanar_p115_sourceFree_singleBlock_weightedBudget_le (r := r)
      C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val.val
      (referenceUV_incomingFamily_full S.val)
      (referenceUV_incomingBlockEnumeration (r := r) (q := 0) S.val.val (referenceUV_incomingFamily_full S.val))
      (hne S) U (referencePlanar_p115_canonicalExteriors_card_inj r) G J a A D hG hJ hB hC₂ hB₃ hCmix
      hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ S.property ha hA (ha'.symm ▸ hreserve)).trans ?_
    exact mul_le_mul' hgram le_rfl
  change (∑ S : V, Z S) ≤ _
  calc
    _ ≤ ∑ S : V, (1/32 : ℝ≥0∞) * X (f S) := Finset.sum_le_sum fun S _ => hZ S
    _ = (1/32 : ℝ≥0∞) * ∑' S : V, X (f S) := by rw [tsum_fintype, Finset.mul_sum]
    _ ≤ (1/32 : ℝ≥0∞) * ∑' j, X j :=
      mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hinj X)
    _ = _ := by simp only [X, ENNReal.tsum_add, ENNReal.tsum_mul_left]

end TiltedIsing.Impl.RG
