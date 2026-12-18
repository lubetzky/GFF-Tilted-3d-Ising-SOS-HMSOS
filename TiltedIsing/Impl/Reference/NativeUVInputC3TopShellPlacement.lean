-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import Mathlib.Tactic

/-! # Fourier placement readout for finite measures on the central cell -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Each coordinate of a placed incoming word is integrable against its
restored coefficient, with any measurable test bounded in norm by one.
The same holds for the connected density on the product of the blocks. -/
private theorem uvShellPlacement_integrable_of_cell
    {b d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (q f : Fin b → ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ)
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    (hμfin : ∀ i, IsFiniteMeasure (μ i).variation)
    (hμcell : ∀ i, ∀ᵐ x ∂(μ i).variation, ∀ l, x l ∈ Metric.closedBall 0 (L/2))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    {t : ℕ} (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d))
    (read : Algebra d →ₗ[ℂ] ℂ)
    (F : ∀ i, ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → ℂ)
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    let W := fun i (x : (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) =>
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => (κ i l).elim
        (referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x (.inl l)), 0)
        (fun a => (0, e a)))
    let D := fun (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant
      (C) (fun i => W i (x i)))
    (∀ i l, (μ i).Integrable (fun x => F i x • basis.coord l (W i x))) ∧
      (referenceUV_coefficientProduct μ).Integrable D := by
  classical
  intro W D
  have (i : Fin b) : IsFiniteMeasure (μ i).variation := hμfin i
  let K (i : Fin b) : Set ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) :=
    Set.pi Set.univ fun _ => Metric.closedBall 0 (L/2)
  have hK (i : Fin b) : IsCompact (K i) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hμ (i : Fin b) : ∀ᵐ x ∂(μ i).variation, x ∈ K i :=
    (hμcell i).mono fun _ hx l _ => hx l
  have hW (i : Fin b) (l : J) : Continuous (fun x => basis.coord l (W i x)) := by
    apply wedgeCoord_continuous
    intro a
    cases h : κ i a with
    | none =>
      simpa only [h, Option.elim_none, Function.comp_def] using
        ((referenceUV_positionFieldVector_continuous L hL M (β i a).1 (β i a).2).comp
          (continuous_apply (.inl a : Fin (f i) ⊕ Fin (q i)))).prodMk
          (continuous_const (y := (0 : GeneratorSpace d)))
    | some j =>
      simp only [h, Option.elim_some]
      exact continuous_const
  refine ⟨fun i l => integrable_of_ae_compact (μ i) (K i) (hK i) (hμ i) _ _
    (hF i) (hb i) (hW i l), ?_⟩
  let G := read.compMultilinearMap (firstSourceCumulantMultilinear
    (externalCovarianceFunctional (d := d) (C)) (V := Fin b))
  have hD (x) : D x = ∑ a : Fin b → J,
      (∏ i, basis.coord (a i) (W i (x i))) * G (fun i => basis (a i)) := by
    change read (gaussianCovarianceJointCumulant _ _) = _
    rw [← firstSourceCumulantMultilinear_gaussian]
    change G (fun i => W i (x i)) = _
    conv_lhs => rw [← funext (fun i : Fin b => basis.sum_repr (W i (x i)))]
    simp only [G.map_sum, G.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  have hDc : Continuous D := by
    rw [funext hD]
    exact continuous_finsetSum _ fun a _ =>
      (continuous_finsetProd _ fun i _ => (hW i (a i)).comp (continuous_apply i)).mul continuous_const
  let τ := referenceUV_coefficientProduct μ
  have : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite μ
  have hτ : ∀ᵐ x ∂τ.variation, x ∈ Set.pi Set.univ K := by
    filter_upwards [referenceUV_coefficientProduct_ae_forall μ (fun i x => x ∈ K i)
      (fun i => (hK i).isClosed.measurableSet) hμ] with x hx i _
    exact hx i
  simpa only [one_smul] using integrable_of_ae_compact τ _ (isCompact_univ_pi hK) hτ
    (fun _ => 1) D measurable_const (fun _ => by simp) hDc

/-- The full substituted incoming word is integrable in each exterior
coordinate. The estimate uses the compact cell carrying the incoming
measure and applies before the expansion into placements. -/
private theorem uvSubstitutedWord_integrable_of_cell
    {q f d : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hμcell : ∀ᵐ x ∂μ.variation, ∀ l, x l ∈ Metric.closedBall 0 (L/2))
    (β : Fin f → Bool × Bool)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d))
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    let Q := fun l x => referenceUV_positionFieldVector L hL M (β l).1 (β l).2 x
    let W := fun (x : (Fin f ⊕ Fin q) → ℝ × ℝ) =>
      ExteriorAlgebra.ιMulti ℂ f (fun l => (Q l (x (.inl l)), P (Q l (x (.inl l)))))
    ∀ l, μ.Integrable (fun x => F x • basis.coord l (W x)) := by
  intro Q W l
  let K : Set ((Fin f ⊕ Fin q) → ℝ × ℝ) := Set.pi Set.univ fun _ => Metric.closedBall 0 (L/2)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hμ : ∀ᵐ x ∂μ.variation, x ∈ K :=
    hμcell.mono fun _ hx l _ => hx l
  apply integrable_of_ae_compact μ K hK hμ F _ hF hb
  apply wedgeCoord_continuous
  intro a
  have hQ : Continuous (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => Q a (x (.inl a))) :=
    (referenceUV_positionFieldVector_continuous L hL M (β a).1 (β a).2).comp (continuous_apply _)
  exact hQ.prodMk (P.continuous_of_finiteDimensional.comp hQ)

/-- For one choice of incoming words, their Fourier-tested substituted
cumulant pairs exactly with the sum of retained-slot pushforwards.
The complete placement expansion discards repeated, missing and
mismatched fermion labels. -/
theorem nativeUVShellWord_pair_fourier_eq_placements_of_cell
    {b q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (q' f' : Fin b → ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ)
    (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    (hμfin : ∀ i, IsFiniteMeasure (μ i).variation)
    (hμcell : ∀ i, ∀ᵐ x ∂(μ i).variation, ∀ l, x l ∈ Metric.closedBall 0 (L/2))
    (β : ∀ i, Fin (f' i) → Bool × Bool) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode L hL M)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ a, Measurable (φ a)) (bφ : ∀ a y, ‖φ a y‖ ≤ 1)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let P := referenceUV_fourierTestMap L hL M α p E
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let Q := fun i (x : X i) l => referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x (.inl l))
    let F := fun i (x : X i) => ∏ a : Fin (q' i), φ (t.symm ⟨i,a⟩) (x (.inr a))
    let B := fun i (x : X i) => F i x • ExteriorAlgebra.ιMulti ℂ (f' i)
      (fun l => (Q i x l, P (Q i x l)))
    let ψ := fun a y => Complex.exp
      (referenceDensityTorusRawFourierPhase L (p a).val (if (α a).2 then y else -y))
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a))
    let τ := referenceUV_coefficientProduct μ
    let A := ∀ i, Fin (f' i) → Option (Fin u.card)
    letI : DecidablePred (fun κ : A => referenceUV_hasUniquePlacementLabels κ) :=
      Classical.decPred _
    let read := (monomialBasis d).coord u
    let D := fun (κ : A) (x : ∀ i, X i) =>
      read (gaussianCovarianceJointCumulant C (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    read (gaussianCovarianceJointCumulant C (fun i => ∑ l,
      (∫ᵛ x, basis.coord l (B i x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis l)) =
    ∑ κ : A, if hκ : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hκ
      if ∀ a, α a = β (e a).1 (e a).2.val then
        ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
          ((τ.withDensity (D κ) (ContinuousLinearMap.mul ℝ ℂ)).map
            (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t))]
      else 0
    else 0 := by
  classical
  intro E P X Q F B ψ g τ A read D
  have (i : Fin b) : IsFiniteMeasure (μ i).variation := hμfin i
  have hF (i : Fin b) : Measurable (F i) :=
    Finset.measurable_prod _ fun a _ => (hφ _).comp (measurable_pi_apply (.inr a : Fin (f' i) ⊕ Fin (q' i)))
  have hbF (i : Fin b) (x : X i) : ‖F i x‖ ≤ 1 := by
    rw [show F i x = ∏ a : Fin (q' i), φ (t.symm ⟨i,a⟩) (x (.inr a)) from rfl, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => bφ _ _
  have hB (i : Fin b) (l : J) : (μ i).Integrable (fun x => basis.coord l (B i x)) := by
    simpa only [B, map_smul] using
      uvSubstitutedWord_integrable_of_cell L hL M (μ i) (hμcell i) (β i) P
        basis (F i) (hF i) (hbF i) l
  have hψ (a) : Measurable (ψ a) := by
    have hc : Continuous (referenceDensityTorusRawFourierPhase L (p a).val) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    by_cases ha : (α a).2
    · simpa only [ψ, ite_eq_left ha, Function.comp_def] using
        (Complex.continuous_exp.comp hc).measurable
    · simpa only [ψ, ite_eq_right ha, Function.comp_def] using (Complex.continuous_exp.comp
        (hc.comp (continuous_neg : Continuous (fun y : ℝ × ℝ => -y)))).measurable
  have hbψ (a y) : ‖ψ a y‖ ≤ 1 := by
    simp [ψ, Complex.norm_exp, referenceDensityTorusRawFourierPhase, Complex.mul_re]
  let V (i : Fin b) (x : X i) (l : Fin (f' i)) (a : Fin u.card) : ℂ :=
    if α a = β i l then ψ a (x (.inl l)) else 0
  have hP (i : Fin b) (x : X i) (l : Fin (f' i)) : P (Q i x l) = ∑ a, V i x l a • E a := by
    rw [show P (Q i x l) = referenceUV_fourierTestMap L hL M α p E
        (referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x (.inl l))) from rfl,
      referenceUV_fourierTestMap_positionFieldVector]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : α a = β i l
    · simp only [V, ψ, ← ha, ite_true]
    · simp only [V, ite_eq_right ha, Prod.mk.eta]
  let wt (κ : A) (i : Fin b) (x : X i) := F i x * ∏ l, (κ i l).elim 1 (V i x l)
  have hwt (κ : A) (i : Fin b) : Measurable (wt κ i) := by
    apply (hF i).mul
    apply Finset.measurable_prod
    intro l _
    cases hk : κ i l with
    | none => simpa only [hk, Option.elim_none] using measurable_const
    | some a =>
      by_cases ha : α a = β i l
      · simpa only [V, hk, Option.elim_some, ite_eq_left ha, Function.comp_def] using
          (hψ a).comp (measurable_pi_apply (.inl l : Fin (f' i) ⊕ Fin (q' i)))
      · simpa only [V, hk, Option.elim_some, ite_eq_right ha] using measurable_const
  have hbwt (κ : A) (i : Fin b) (x : X i) : ‖wt κ i x‖ ≤ 1 := by
    simp only [wt, norm_mul, norm_prod]
    apply mul_le_one₀ (hbF i x) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro l _
    cases hk : κ i l with
    | none => simp [hk]
    | some a =>
      by_cases ha : α a = β i l <;> simp [V, hk, ha, hbψ]
  have hI (κ : A) := uvShellPlacement_integrable_of_cell L hL M q' f' C μ hμfin hμcell β κ E basis read (wt κ) (hwt κ) (hbwt κ)
  have hB' (i : Fin b) (l : J) :
      (μ i).Integrable (fun x => basis.coord l (F i x • ExteriorAlgebra.ιMulti ℂ (f' i)
        (fun a => (Q i x a, ∑ l, V i x a l • E l)))) := by
    simp_rw [← hP]
    exact hB i l
  have H := referenceUV_shellCumulant_of_blockPairings_eq_placementSum μ C read basis
    f' Q E V F hB' (fun κ => (hI κ).1)
  simp_rw [← hP] at H
  refine H.trans ?_
  have huniq := referenceUV_shellPlacementSum_eq_sum_uniqueLabels μ C u basis
    f' Q V F (fun κ => (hI κ).1)
  refine huniq.trans ?_
  refine Eq.trans ?_ (Finset.sum_subset
    (Finset.filter_subset (fun κ : A => referenceUV_hasUniquePlacementLabels κ) Finset.univ) ?_)
  · refine Finset.sum_congr ?_ fun κ hκ => ?_
    · exact @Finset.filter_congr_decidable A Finset.univ
        (fun κ => referenceUV_hasUniquePlacementLabels κ) _ _
    · have hk : referenceUV_hasUniquePlacementLabels κ := (Finset.mem_filter.mp hκ).2
      simp only [dif_pos hk]
      exact referenceUV_shellPlacement_pair_retained_of_integrable μ C u basis Q κ hk t α β
        ψ φ hψ hφ hbψ bφ (hI κ).1 (hI κ).2
  · intro κ hU hNot
    have hk : ¬ referenceUV_hasUniquePlacementLabels κ := fun h =>
      hNot (Finset.mem_filter.mpr ⟨hU, h⟩)
    rw [dif_neg hk]

end TiltedIsing.Impl.Reference
