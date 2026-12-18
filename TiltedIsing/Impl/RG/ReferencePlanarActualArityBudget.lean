-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarArityAllocation
import Mathlib.Tactic

/-! # The summed nonlinear arity of the actual finite-size budget -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- An incoming normalized mass uses the canonical pin. Nonlinear
connected histories with zero fermion degree have zero tree count. -/
@[expose] noncomputable def referencePlanar_p115_inputMass (A : ℝ)
    (X : ∀ (_r q f : ℕ), (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) → ℝ≥0∞)
    (r q f : ℕ) : ℝ≥0∞ := by
  classical
  exact if hf : 2 ≤ f ∧ Even f then
    ENNReal.ofReal (A ^ f) * ∑ χ, ∑ β, X r q f χ β (finSumFinEquiv.symm ⟨0, by omega⟩)
  else 0

/-- A full incoming family has a block owning any chosen bare label. -/
theorem referencePlanar_p115_fullIncomingFamily_nonempty {m k : ℕ} [Nonempty (Fin m)]
    {S : Finset (ReferenceUVIncomingBlock (Fin m) k)}
    (hS : referenceUV_fullIncomingFamily S) : S.Nonempty := by
  let order : ReferenceUVOrderedIncomingFamilies (Fin m) k (Fintype.card S) :=
    ⟨⟨S, hS⟩, (Fintype.equivFin S).symm⟩
  let i := referenceUV_orderedIncomingOwner order (Classical.choice inferInstance)
  exact ⟨(order.2 i).val, (order.2 i).property⟩

set_option backward.isDefEq.respectTransparency false in
/-- At fixed nonlinear arity the actual finite-size budget is bounded
by a marked incoming allocation and an unmarked planar allocation. -/
theorem referencePlanar_p115_assembledArityBudget_weighted_le
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {r q k d : ℕ} [Nonempty (Fin (r+q))] (b : ℕ) (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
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
    let mass X r q (f : Fin (2*k+1)) := referencePlanar_p115_inputMass A X r q f
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    letI : DecidablePred (fun S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k) =>
      referenceUV_fullIncomingFamily S) := Classical.decPred _
    let V := {S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k) // referenceUV_fullIncomingFamily S}
    let Z (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k))
        (hS : referenceUV_fullIncomingFamily S) :=
      ∑ u ∈ U, ENNReal.ofReal (a^u.card) *
        ∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
          referencePlanar_p115_assembledBlockBudget (r := r) (q := q)
            C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S
            (referenceUV_incomingBlockEnumeration (r := r) (q := q) S hS)
            (referencePlanar_p115_fullIncomingFamily_nonempty hS) χ u α
    let C := ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (η/Γ)^(b-1))
    (b.factorial : ℝ≥0∞) * (∑ S : V, if S.val.card = b then Z S.val S.property else 0) ≤ C *
      (∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*k+1),
        (referenceUV_markedAllocationProduct (fun i => mass both (e i) (s i) (f i))
          (fun i => mass diff (e i) (s i) (f i)) + E * ∏ i, mass planar (e i) (s i) (f i))) := by
  classical
  intro Γ η E P W T torusMass planar both diff mass R Q V Z C
  refine referencePlanar_p115_arityBudget_le_of_blockBounds (r := r) (q := q) b C E (mass both) (mass diff) (mass planar) Z ?_
  intro S hS
  dsimp only [Z]
  let layout := referenceUV_incomingBlockEnumeration (r := r) (q := q) S.val S.property
  let hne := referencePlanar_p115_fullIncomingFamily_nonempty S.property
  let t := Fintype.card S.val
  let ι : Fin t ≃ S.val := (Fintype.equivFin S.val).symm
  let R' (i : Fin t) := layout.couplingOrder (ι i)
  let Q' (i : Fin t) := layout.sourceOrder (ι i)
  let F (i : Fin t) := (ι i).val.2.val
  have ht : t = b := (Fintype.card_coe S.val).trans hS
  have hsize : 2 ≤ t := ht.symm ▸ hb
  by_cases hocc : ∀ i, 0 < F i + Q' i ∧ Even (F i)
  swap
  · dsimp only [F, Q', t, ι, layout] at hocc
    simp only [referencePlanar_p115_assembledBlockBudget, dite_eq_right hocc,
      Finset.sum_const_zero, mul_zero, zero_le]
  by_cases hpos : ∀ i, 2 ≤ F i
  swap
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have even_lt_two (x : ℕ) (h₁ : x < 2) (h₂ : Even x) : x = 0 := by
      obtain ⟨a₀, ha₀⟩ := h₂
      omega
    have hf : F i = 0 := even_lt_two (F i) hi (hocc i).2
    have hzero (u : Finset (Fin (2*d))) (χ : Fin q → Bool) :
        (∑ α : Fin u.card → Bool × Bool, referencePlanar_p115_assembledBlockBudget (r := r) (q := q)
          C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val layout hne χ u α) = 0 := by
      apply le_antisymm _ zero_le
      have H := referencePlanar_p115_assembledBlockBudget_sum_colors_le_of_occupied (r := r) (q := q)
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val layout hne χ u G J D
        hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ hocc
      dsimp only at H
      rw [referenceUV_torusRetainedSubsetBudget_zero_of_zero_degree
        hsize F i hf, mul_zero] at H
      exact H
    have hzero' (u : Finset (Fin (2*d))) (χ : Fin q → Bool) :
        (∑ α : Fin u.card → Bool × Bool, referencePlanar_p115_assembledBlockBudget (r := r) (q := q)
          C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val
          (referenceUV_incomingBlockEnumeration (r := r) (q := q) S.val S.property)
          (referencePlanar_p115_fullIncomingFamily_nonempty S.property) χ u α) = 0 := hzero u χ
    simp only [hzero', Finset.sum_const_zero, mul_zero, zero_le]
  have H := referencePlanar_p115_assembledBlockBudget_weighted_le_of_occupied (r := r) (q := q)
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S.val layout hne U hU G J a A D
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ (by rwa [hS])
    hΓ ha hreserve hocc
  dsimp only at H
  refine H.trans_eq ?_
  have hfact : (∏ i, ((R' i).factorial : ℝ)*((Q' i).factorial : ℝ)) =
      ∏ i : S.val, ((layout.couplingOrder i).factorial : ℝ)*((layout.sourceOrder i).factorial : ℝ) :=
    Equiv.prod_comp ι (fun i => ((layout.couplingOrder i).factorial : ℝ)*((layout.sourceOrder i).factorial : ℝ))
  rw [hfact, congrArg (· - 2) ht, congrArg ((4 : ℝ) ^ ·) ht, congrArg (· - 1) ht]
  let j₀ (i : Fin t) : Fin (F i) ⊕ Fin (Q' i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
  let raw (X : ∀ (_r q f : ℕ), (Fin q → Bool) → (Fin f → Bool × Bool) →
      (Fin f ⊕ Fin q) → ℝ≥0∞) (i : Fin t) :=
    ENNReal.ofReal (A ^ F i) * ∑ χ, ∑ β, X (R' i) (Q' i) (F i) χ β (j₀ i)
  let pinned (X : ∀ (_r q f : ℕ), (Fin q → Bool) → (Fin f → Bool × Bool) →
      (Fin f ⊕ Fin q) → ℝ≥0∞) (i : S.val) :=
    mass X (layout.couplingOrder i) (layout.sourceOrder i) i.val.2
  have hm (X : ∀ (_r q f : ℕ), (Fin q → Bool) → (Fin f → Bool × Bool) →
      (Fin f ⊕ Fin q) → ℝ≥0∞) : raw X = pinned X ∘ ι := by
    funext i
    simp only [raw, pinned, mass, referencePlanar_p115_inputMass,
      dite_eq_left (And.intro (hpos i) (hocc i).2), j₀, Function.comp_def, F, R', Q']
  let pol := ENNReal.ofReal ((∏ i : S.val, ((layout.couplingOrder i).factorial : ℝ) *
    ((layout.sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ)))
  change C * (pol * (referenceUV_markedAllocationProduct (raw both) (raw diff) +
      E * ∏ i, raw planar i)) =
    C * (pol * (referenceUV_markedAllocationProduct (pinned both) (pinned diff) +
      E * ∏ i, pinned planar i))
  rw [hm both, hm diff, hm planar, referenceUV_markedAllocationProduct_relabel ι]
  simp only [Function.comp_def, Equiv.prod_comp ι (pinned planar)]

end TiltedIsing.Impl.RG
