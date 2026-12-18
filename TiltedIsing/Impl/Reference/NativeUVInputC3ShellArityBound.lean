-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockBound
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderedNorm

/-! # Outgoing-degree bound for transported C.3 occupied blocks -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The dimension-weighted mass of an incoming positive field coefficient. -/
@[expose] noncomputable def nativeUVC3TopSteinerInputMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M h : ℕ) (δ A : ℝ) (r q f : ℕ) : ℝ≥0∞ :=
  if hf : 2 ≤ f ∧ Even f then
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    ENNReal.ofReal (A^f) *
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (nativeUVC3TopCoefficient L width hL hw top h M r χ β j).variation
  else 0

/-- A nonlinear family of transported upper-band coefficients obeys the
retained-degree reserve after summing its source and fermion colors.
The coupling and source factorials remain those of the occupied family. -/
theorem nativeUVC3TopShellBlock_summedDegrees_le
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (width : ℝ) (hw : 0 < width) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hv' : v = nativeUVTorusPotential L width hL hw)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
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
    (∑ u : U, ENNReal.ofReal (a^u.val.card) *
      ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
        ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
          ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
            (nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h v S layout
              χ u.val α)).variation)) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1)) *
      (ENNReal.ofReal ((∏ i : S, ((layout.couplingOrder i).factorial : ℝ) *
        ((layout.sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ))) *
        ∏ i : S, nativeUVC3TopSteinerInputMass L width hL hw top M h δ A
          (layout.couplingOrder i) (layout.sourceOrder i) i.val.2.val) := by
  classical
  intro Γ b
  let k := Fintype.card S
  have hkb : k = b := Fintype.card_coe S
  have hk : 2 ≤ k := hkb ▸ hS
  have hpos : S.Nonempty := Finset.card_pos.mp (by omega)
  let ι : Fin k ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin k) := layout.couplingOrder (ι i)
  let Q (i : Fin k) := layout.sourceOrder (ι i)
  let F (i : Fin k) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin k, Fin (Q i) := layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  let c := ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ)))
  let J (i : Fin k) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
    if hj : 0 < F i + Q i then
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (nativeUVC3TopCoefficient L width hL hw top h M (R i) χ β
          (finSumFinEquiv.symm ⟨0,hj⟩)).variation
    else 0
  let W := ∏ i, ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool, J i χ β
  let G (t : ℕ) := referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ)
  let C (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
        (nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h v S layout
          χ u.val α)).variation)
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
  have hC (u : U) : (∑ χ, ∑ α, C u χ α) ≤ c * W * G u.val.card := by
    calc
      _ ≤ ∑ χ : Fin q → Bool, c *
          (∑ β : ∀ i, Fin (F i) → Bool × Bool, ∏ i, J i (fun l => χ (T.symm ⟨i,l⟩)) (β i)) *
          G u.val.card := by
        refine Finset.sum_le_sum fun χ _ => ?_
        have he := nativeUVC3TopShellBlock_summedVariation_le L hL hL₁ width hw v hv hv' top M h hM
          S hpos layout χ u.val (j u) δ hδ (ENNReal.ofReal μ) hη
        dsimp only at he
        simpa only [C, R, Q, F, k, ι, J, c, G, Γ, ← hχ] using he
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, referenceUV_orderedSourceColors_sum_product Q F T J]
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · have hb0 (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
        nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h v S layout χ u.val α = 0 := by
      unfold nativeUVC3TopShellBlockContraction
      dsimp only
      rw [dite_eq_right hocc]
    have hz (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) : C u χ α = 0 := by
      simp only [C, hb0, map_zero, smul_zero, VectorMeasure.variation_zero, lintegral_zero_measure]
    simp only [hz, Finset.sum_const_zero, mul_zero, zero_le]
  by_cases hn : ∀ i, 2 ≤ F i
  swap
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hz : F i = 0 := by obtain ⟨l, hl⟩ := (hocc i).2; omega
    have hG (t) : G t = 0 :=
      referenceUV_torusRetainedSubsetBudget_zero_of_zero_degree hk F i hz t Γ (ENNReal.ofReal μ)
    exact (Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hC u)).trans (by simp [hG])
  let D := ((k-2).factorial : ℝ) / (2 : ℝ)^k * (μ/Γ)^(k-1)
  have hΓ : 1 ≤ Γ := by
    have hp : (1 : ℝ) ≤ (2 : ℝ)^h := one_le_pow₀ (by norm_num)
    dsimp [Γ]
    linarith
  have hdeg := referenceUV_torusRetainedSubsetBudget_sum_degree_le hk F (U.image Finset.card)
    Γ μ a A hΓ hμ ha hreserve
  have hA : 0 ≤ A := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hreserve
  have hD : 0 ≤ D := by dsimp [D, Γ]; positivity
  have hpower : ENNReal.ofReal (A^(∑ i, F i)) = ∏ i, ENNReal.ofReal (A^(F i)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => pow_nonneg hA _]
  have hmass (i : Fin k) :
      ENNReal.ofReal (A^(F i)) * (∑ χ, ∑ β, J i χ β) =
        nativeUVC3TopSteinerInputMass L width hL hw top M h δ A (R i) (Q i) (F i) := by
    have hi : 2 ≤ F i ∧ Even (F i) := ⟨hn i, (hocc i).2⟩
    simp only [nativeUVC3TopSteinerInputMass, dite_eq_left hi, J,
      dite_eq_left (hocc i).1]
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
      rw [ENNReal.ofReal_mul hD, hpower]
      calc
        _ = ENNReal.ofReal D * (c * ∏ i, ENNReal.ofReal (A^(F i)) *
            (∑ χ, ∑ β, J i χ β)) := by rw [Finset.prod_mul_distrib]; dsimp [W]; ac_rfl
        _ = _ := by
          simp_rw [hmass]
          have hD' : D = ((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1) :=
            congrArg (fun k => ((k-2).factorial : ℝ) / (2 : ℝ)^k * (μ/Γ)^(k-1)) hkb
          have hfact : (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) =
              ∏ i : S, ((layout.couplingOrder i).factorial : ℝ) * ((layout.sourceOrder i).factorial : ℝ) :=
            Equiv.prod_comp ι (fun i => ((layout.couplingOrder i).factorial : ℝ) *
              ((layout.sourceOrder i).factorial : ℝ))
          have hprod : (∏ i, nativeUVC3TopSteinerInputMass L width hL hw top M h δ A (R i) (Q i) (F i)) =
              ∏ i : S, nativeUVC3TopSteinerInputMass L width hL hw top M h δ A
                (layout.couplingOrder i) (layout.sourceOrder i) i.val.2.val :=
            Equiv.prod_comp ι (fun i => nativeUVC3TopSteinerInputMass L width hL hw top M h δ A
              (layout.couplingOrder i) (layout.sourceOrder i) i.val.2.val)
          unfold c
          rw [hD', hfact, hprod]

end TiltedIsing.Impl.Reference
