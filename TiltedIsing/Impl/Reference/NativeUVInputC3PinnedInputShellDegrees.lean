-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderedNorm

/-! # Outgoing-degree summation of the native shell input difference -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The pinned coefficients used as inputs of a native shell. -/
abbrev NativeUVC3PinnedCoefficients :=
  (r q f : ℕ) → (Fin q → Bool) → (Fin f → Bool × Bool) →
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ

/-- The contribution at a specified coupling order, source order and field
degree to the native fermion norm. -/
@[expose] noncomputable def nativeUVC3PinnedInputMass
    (L : ℝ) [Fact (0 < L)] (δ A : ℝ) (K : NativeUVC3PinnedCoefficients)
    (r q f : ℕ) : ℝ≥0∞ :=
  if 2 ≤ f ∧ Even f then
    ENNReal.ofReal (A^f) * ∑ χ, ∑ β,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K r q f χ β).variation
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- The one-child difference for a nonlinear occupied family sums over
selected outgoing degrees with the native factorial and degree reserve. -/
theorem nativeUVC3PinnedInputShellBlock_summedDegrees_le
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (K J : NativeUVC3PinnedCoefficients)
    (hK : ∀ r q f χ β, IsFiniteMeasure (K r q f χ β).variation)
    (hJ : ∀ r q f χ β, IsFiniteMeasure (J r q f χ β).variation)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : 2 ≤ S.card)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ) :
    let Γ : ℝ := 1000 * (2 : ℝ)^h
    let b := S.card
    let ι := (Fintype.equivFin S).symm
    let U' (V : NativeUVC3PinnedCoefficients) (u : U) (χ : Fin q → Bool) α :=
      nativeUVC3PinnedInputShellBlock L hL (M+1) ((h : ℤ)-1) h S layout u.val α
        (fun β i => V (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (χ ∘ layout.sourceLabels (ι i)) (β i))
    let norm := nativeUVC3PinnedInputMass L δ A
    (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        (((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
          (U' K u χ α - U' J u χ α)).variation) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) *
      (ENNReal.ofReal ((∏ i : S, ((layout.couplingOrder i).factorial : ℝ) *
        ((layout.sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ))) *
        referenceUV_markedAllocationProduct
          (fun i : S => norm K (layout.couplingOrder i) (layout.sourceOrder i) i.val.2.val +
            norm J (layout.couplingOrder i) (layout.sourceOrder i) i.val.2.val)
          (fun i : S => norm (fun r q f χ β => K r q f χ β - J r q f χ β)
            (layout.couplingOrder i) (layout.sourceOrder i) i.val.2.val)) := by
  classical
  intro Γ b ι U' norm
  let k := Fintype.card S
  have hkb : k = b := Fintype.card_coe S
  have hk : 2 ≤ k := hkb ▸ hS
  have hpos : S.Nonempty := Finset.card_pos.mp (by omega)
  let R (i : Fin k) := layout.couplingOrder (ι i)
  let Q (i : Fin k) := layout.sourceOrder (ι i)
  let F (i : Fin k) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin k, Fin (Q i) := layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  let c := ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ)))
  let G (t : ℕ) := referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ)
  let C (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
        (U' K u χ α - U' J u χ α)).variation)
  change (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α, C u χ α) ≤ _
  have hT (i : Fin k) (l : Fin (Q i)) : T.symm ⟨i,l⟩ = layout.sourceLabels (ι i) l := by
    change layout.sourceSlots.symm ⟨ι i,l⟩ = _
    let z : Σ s : S, Fin (layout.sourceOrder s) := ⟨ι i,l⟩
    exact (layout.sourceSlots_label (layout.sourceSlots.symm z)).symm.trans
      (congrArg (fun x : Σ s : S, Fin (layout.sourceOrder s) => layout.sourceLabels x.1 x.2)
        (layout.sourceSlots.apply_symm_apply z))
  have hχ (χ : Fin q → Bool) (i : Fin k) :
      χ ∘ layout.sourceLabels (ι i) = fun l => χ (T.symm ⟨i,l⟩) :=
    funext fun l => congrArg χ (hT i l).symm
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · have hb0 (V : NativeUVC3PinnedCoefficients) (u : U) (χ : Fin q → Bool)
        (α : Fin u.val.card → Bool × Bool) : U' V u χ α = 0 := by
      unfold U' nativeUVC3PinnedInputShellBlock
      dsimp only
      rw [ite_eq_right hocc]
    have hz (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) : C u χ α = 0 := by
      simp only [C, hb0, sub_zero, map_zero, smul_zero, VectorMeasure.variation_zero, lintegral_zero_measure]
    simp only [hz, Finset.sum_const_zero, mul_zero, zero_le]
  let normAt (i : Fin k) (μ : VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂μ.variation
  let B₀ (i : Fin k) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
    normAt i (K (R i) (Q i) (F i) χ β) + normAt i (J (R i) (Q i) (F i) χ β)
  let E (i : Fin k) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
    normAt i (K (R i) (Q i) (F i) χ β - J (R i) (Q i) (F i) χ β)
  let W₁ (l i : Fin k) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
    if i = l then E i χ β else B₀ i χ β
  let W := ∑ l, ∏ i, ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool, W₁ l i χ β
  have hC (u : U) : (∑ χ, ∑ α, C u χ α) ≤ c * W * G u.val.card := by
    let P (χ : Fin q → Bool) (β : ∀ i, Fin (F i) → Bool × Bool) (l : Fin k) :=
      ∏ i, W₁ l i (fun j => χ (T.symm ⟨i,j⟩)) (β i)
    calc
      _ ≤ ∑ χ : Fin q → Bool, c * (∑ β, ∑ l, P χ β l) * G u.val.card := by
        refine Finset.sum_le_sum fun χ _ => ?_
        let I (V : NativeUVC3PinnedCoefficients) (i : Fin k) (β : Fin (F i) → Bool × Bool) :=
          V (R i) (Q i) (F i) (χ ∘ layout.sourceLabels (ι i)) β
        let U₁ (l i : Fin k) (β : Fin (F i) → Bool × Bool) :=
          if i = l then I K i β - I J i β else if i < l then I K i β else I J i β
        have he := nativeUVC3PinnedInputShellBlock_summedVariation_le L hL hL₁ M h hM
          S hpos layout u.val (j u) δ hδ (ENNReal.ofReal μ) hη hocc
          (fun β i => I K i (β i)) (fun β i => I J i (β i))
          (fun _ _ => hK _ _ _ _ _) (fun _ _ => hJ _ _ _ _ _)
        have hbnd : (∑ α, C u χ α) ≤ c *
            (∑ β : ∀ i, Fin (F i) → Bool × Bool, ∑ l, ∏ i, normAt i (U₁ l i (β i))) *
            G u.val.card := he
        refine hbnd.trans (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)
        refine Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun l _ => ?_
        change (∏ i, normAt i (U₁ l i (β i))) ≤
          ∏ i, W₁ l i (fun j => χ (T.symm ⟨i,j⟩)) (β i)
        refine Finset.prod_le_prod fun i _ => ?_
        by_cases hi : i = l
        · rw [show U₁ l i (β i) = I K i (β i) - I J i (β i) from ite_eq_left hi]
          rw [show W₁ l i _ (β i) = E i _ (β i) from ite_eq_left hi]
          unfold E I
          rw [hχ]
        · rw [show W₁ l i _ (β i) = B₀ i _ (β i) from ite_eq_right hi]
          unfold U₁ B₀
          rw [ite_eq_right hi]
          unfold I
          rw [hχ]
          split
          · exact le_self_add
          · exact le_add_self
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hs (χ : Fin q → Bool) : (∑ β, ∑ l, P χ β l) = ∑ l, ∑ β, P χ β l :=
          Finset.sum_comm
        simp_rw [hs]
        rw [Finset.sum_comm]
        congr 2
        exact Finset.sum_congr rfl fun l _ => referenceUV_orderedSourceColors_sum_product Q F T (W₁ l)
  by_cases hn : ∀ i, 2 ≤ F i
  swap
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hz : F i = 0 := by obtain ⟨l, hl⟩ := (hocc i).2; omega
    have hG (t) : G t = 0 :=
      referenceUV_torusRetainedSubsetBudget_zero_of_zero_degree hk F i hz t Γ (ENNReal.ofReal μ)
    exact (Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hC u)).trans (by simp [hG])
  let D := ((k-2).factorial : ℝ) / (4 : ℝ)^k * (μ/Γ)^(k-1)
  have hΓ : 1 ≤ Γ := by
    have hp : (1 : ℝ) ≤ (2 : ℝ)^h := one_le_pow₀ (by norm_num)
    dsimp [Γ]
    linarith
  have hdeg := referenceUV_torusRetainedSubsetBudget_sum_degree_le_sharp hk F (U.image Finset.card)
    Γ μ a A hΓ hμ ha hreserve
  have hA : 0 ≤ A := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hreserve
  have hD : 0 ≤ D := by dsimp [D, Γ]; positivity
  have hpower : ENNReal.ofReal (A^(∑ i, F i)) = ∏ i, ENNReal.ofReal (A^(F i)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => pow_nonneg hA _]
  let N (s : S) := norm K (layout.couplingOrder s) (layout.sourceOrder s) s.val.2.val +
    norm J (layout.couplingOrder s) (layout.sourceOrder s) s.val.2.val
  let V (s : S) := norm (fun r q f χ β => K r q f χ β - J r q f χ β)
    (layout.couplingOrder s) (layout.sourceOrder s) s.val.2.val
  have hmass (l i : Fin k) :
      ENNReal.ofReal (A^(F i)) * (∑ χ, ∑ β, W₁ l i χ β) =
        if i = l then V (ι i) else N (ι i) := by
    have hi : 2 ≤ (ι i).val.2.val ∧ Even (ι i).val.2.val := ⟨hn i, (hocc i).2⟩
    by_cases hil : i = l
    · simp only [W₁, ite_eq_left hil, V, norm, nativeUVC3PinnedInputMass, ite_eq_left hi,
        E, normAt, R, Q, F]
    · simp only [W₁, ite_eq_right hil, N, norm, nativeUVC3PinnedInputMass, ite_eq_left hi,
        B₀, normAt, R, Q, F, Finset.sum_add_distrib, mul_add]
  calc
    _ ≤ ∑ u : U, ENNReal.ofReal (a^u.val.card) * (c * W * G u.val.card) :=
      Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hC u)
    _ = c * W * ∑ t ∈ U.image Finset.card, ENNReal.ofReal (a^t) * G t := by
      calc
        _ = ∑ u : U, c * W * (ENNReal.ofReal (a^u.val.card) * G u.val.card) :=
          Finset.sum_congr rfl fun _ _ => by ac_rfl
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_image hU]
          apply congrArg (fun x : ℝ≥0∞ => c * W * x)
          exact Finset.sum_coe_sort U (fun u : Finset (Fin (2*d)) =>
            ENNReal.ofReal (a^u.card) * G u.card)
    _ ≤ c * W * ENNReal.ofReal (D * A^(∑ i, F i)) := mul_le_mul' le_rfl hdeg
    _ = _ := by
      have hW : ENNReal.ofReal (A^(∑ i, F i)) * W = referenceUV_markedAllocationProduct N V := by
        rw [hpower]
        unfold W
        rw [Finset.mul_sum, ← referenceUV_markedAllocationProduct_relabel ι N V]
        unfold referenceUV_markedAllocationProduct
        exact Finset.sum_congr rfl fun l _ => by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i = l
          · simpa only [ite_eq_left hi, Function.comp_apply] using hmass l i
          · simpa only [ite_eq_right hi, Function.comp_apply] using hmass l i
      have hD' : D = ((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1) :=
        congrArg (fun k => ((k-2).factorial : ℝ) / (4 : ℝ)^k * (μ/Γ)^(k-1)) hkb
      have hfact : (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) =
          ∏ i : S, ((layout.couplingOrder i).factorial : ℝ) *
            ((layout.sourceOrder i).factorial : ℝ) :=
        Equiv.prod_comp ι (fun i => ((layout.couplingOrder i).factorial : ℝ) *
          ((layout.sourceOrder i).factorial : ℝ))
      rw [ENNReal.ofReal_mul hD]
      calc
        _ = ENNReal.ofReal D * (c * (ENNReal.ofReal (A^(∑ i, F i)) * W)) := by ac_rfl
        _ = _ := by rw [hW, hD']; unfold c; rw [hfact]

end TiltedIsing.Impl.Reference
