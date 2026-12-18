-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActualWeightedSingleBlock
public import TiltedIsing.Impl.RG.ReferencePlanarActualArityBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusSelfShellNorm
import Mathlib.Tactic

/-! # Identifying the incoming mass of the source-free single block -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- A full singleton family carries the external coupling order. Its
weighted budget is bounded by the incoming norm of that very order,
with the quotient subtraction inside variation. -/
theorem referencePlanar_p115_sourceFree_singleBlock_weightedBudget_le
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {r k d : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) k))
    (hfull : referenceUV_fullIncomingFamily S)
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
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
    (hOne : S.card = 1)
    (ha : 0 ≤ a) (hA : 0 < A)
    (hreserve : a/A + Real.sqrt ((G * (2 : ℝ)^h)/(4/5))/A ≤ 4/5) :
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
    let χ : Fin 0 → Bool := Fin.elim0
    let f := hS.choose.2.val
    let D₁ := ENNReal.ofReal K₂ * D
    let gramReserve := ENNReal.ofReal (25 * (Real.sqrt ((G * (2 : ℝ)^h)/(4/5))/A)^2)
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) * ∑ α : Fin u.card → Bool × Bool,
      referencePlanar_p115_assembledBlockBudget (r := r) (q := 0)
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ u α) ≤
      gramReserve * (referencePlanar_p115_inputMass A diff r 0 f +
        D₁ * referencePlanar_p115_inputMass A planar r 0 f) := by
  classical
  intro P W T torusMass planar diff χ f D₁ gramReserve
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let root := ι.symm ⟨hS.choose, hS.choose_spec⟩
  have hb : b = 1 := (Fintype.card_coe S).trans hOne
  letI : Unique (Fin b) := {
    default := root
    uniq := fun j => ((finCongr hb).injective (Subsingleton.elim (finCongr hb j) (finCongr hb root))) }
  have hR (i : Fin b) : R i = r :=
    (referenceUV_singleIncomingBlock_orders (r := r) (q := 0) S hfull hOne layout (ι i)).2.1
  have hQ (i : Fin b) : Q i = 0 :=
    (referenceUV_singleIncomingBlock_orders (r := r) (q := 0) S hfull hOne layout (ι i)).2.2
  have hF : F root = f := by
    change (ι (ι.symm ⟨hS.choose, hS.choose_spec⟩)).val.2.val = _
    rw [ι.apply_symm_apply]
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · dsimp only [F, Q, ι, b] at hocc
    simp only [referencePlanar_p115_assembledBlockBudget, dite_eq_right hocc,
      Finset.sum_const_zero, mul_zero, zero_le]
  have H := referencePlanar_p115_assembledSingleBlockBudget_weighted_le_of_occupied (r := r) (q := 0)
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ U hU G J a A D
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ hOne ha hA hreserve hocc
  dsimp only at H
  refine H.trans_eq ?_
  have hpol : (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ)*(Nat.factorial 0 : ℝ)) = 1 := by
    have hd : (default : Fin b) = root := Subsingleton.elim _ _
    rw [Fintype.prod_unique, hd, hR root, hQ root, div_self (by positivity)]
  let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
  let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
  let X (g : ∀ (_r q f : ℕ), (Fin q → Bool) → (Fin f → Bool × Bool) →
      (Fin f ⊕ Fin q) → ℝ≥0∞) (β : Fin (F root) → Bool × Bool) :=
    g (R root) (Q root) (F root) (χ' root) β (j₀ root)
  have hpos : 0 < F root := by
    have hx := (hocc root).1
    simpa only [hQ root, Nat.add_zero] using hx
  have hEven : Even (F root) := (hocc root).2
  have hnorm (g : ∀ (_r q f : ℕ), (Fin q → Bool) → (Fin f → Bool × Bool) →
      (Fin f ⊕ Fin q) → ℝ≥0∞) :
      ENNReal.ofReal (A^f) * ∑ β, X g β = referencePlanar_p115_inputMass A g r 0 f := by
    have hh : 2 ≤ F root := by
      obtain ⟨m,hm⟩ := hEven
      omega
    have hsum (v₁ v₂ v₃ : ℕ) (e₁ : v₁ = r) (e₂ : v₂ = 0) (e₃ : v₃ = f)
        (hf : 2 ≤ v₃ ∧ Even v₃) (vχ : Fin v₂ → Bool) (j : Fin v₃ ⊕ Fin v₂)
        (hj : j = finSumFinEquiv.symm ⟨0, by omega⟩) :
        ENNReal.ofReal (A^f) * (∑ β, g v₁ v₂ v₃ vχ β j) =
          referencePlanar_p115_inputMass A g r 0 f := by
      subst v₁ v₂ v₃
      rw [referencePlanar_p115_inputMass, dite_eq_left hf]
      let j' : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      rw [Fintype.sum_subsingleton (fun c : Fin 0 → Bool => ∑ β, g r 0 f c β j') vχ]
      exact congrArg (fun p => ENNReal.ofReal (A^f) * ∑ β, g r 0 f vχ β p) hj
    exact hsum _ _ _ (hR root) (hQ root) hF ⟨hh,hEven⟩ (χ' root) (j₀ root) rfl
  let M₀ (β : ∀ i, Fin (F i) → Bool × Bool) :=
    ∑ l : Fin b, ∏ i, torusMass (Q i) (F i)
      (if i = l then T (R i) (Q i) (F i) (χ' i) (β i) (j₀ i) -
          W (R i) (Q i) (F i) (χ' i) (β i) (j₀ i)
       else if i < l then T (R i) (Q i) (F i) (χ' i) (β i) (j₀ i)
       else W (R i) (Q i) (F i) (χ' i) (β i) (j₀ i))
  let P₀ (β : ∀ i, Fin (F i) → Bool × Bool) :=
    ∏ i, planar (R i) (Q i) (F i) (χ' i) (β i) (j₀ i)
  change gramReserve * (ENNReal.ofReal (A^f) * (ENNReal.ofReal _ *
      ∑ β, (M₀ β + (2 * (↑(b-1) : ℝ≥0∞) + ENNReal.ofReal K₂) * D * P₀ β))) = _
  rw [hpol, ENNReal.ofReal_one, one_mul, show b-1 = 0 from congrArg (· - 1) hb]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hfold (β : ∀ i, Fin (F i) → Bool × Bool) :
      M₀ β + D₁ * P₀ β = X diff (β root) + D₁ * X planar (β root) := by
    simp only [M₀, P₀, Fintype.sum_unique, Fintype.prod_unique, X, diff]
    rfl
  change gramReserve * (ENNReal.ofReal (A^f) * ∑ β, (M₀ β + D₁ * P₀ β)) = _
  simp_rw [hfold]
  let Y (β : Fin (F root) → Bool × Bool) := X diff β + D₁ * X planar β
  have hY : (∑ β : ∀ i, Fin (F i) → Bool × Bool, Y (β root)) = ∑ β, Y β :=
    Fintype.sum_equiv (Equiv.piUnique (fun i => Fin (F i) → Bool × Bool)) _ _ (fun _ => rfl)
  change gramReserve * (ENNReal.ofReal (A^f) * ∑ β : ∀ i, Fin (F i) → Bool × Bool, Y (β root)) = _
  rw [hY]
  simp only [Y, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add, mul_left_comm (ENNReal.ofReal (A^f)) D₁, hnorm diff, hnorm planar]

end TiltedIsing.Impl.RG
