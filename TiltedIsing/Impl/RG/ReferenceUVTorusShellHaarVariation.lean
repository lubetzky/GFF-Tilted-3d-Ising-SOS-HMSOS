-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # Integrating a placed shell over independent Haar translations -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem measurePi_mono
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove X (0 : Fin (n+1))
    let μ' := fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i)
    let ν' := fun i : Fin n => ν ((0 : Fin (n+1)).succAbove i)
    have hμ := (measurePreserving_piFinSuccAbove μ 0).symm e
    have hν := (measurePreserving_piFinSuccAbove ν 0).symm e
    rw [← hμ.map_eq, ← hν.map_eq]
    apply Measure.map_mono _ e.symm.measurable
    exact Measure.prod_mono (h 0) (ih μ' ν' fun i => h _)

private theorem measurePi_prod_map
    {n : ℕ} {X Y : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p : (∀ i, X i) × (∀ i, Y i) => fun i => (p.1 i,p.2 i)) =
      Measure.pi (fun i => (μ i).prod (ν i)) := by
  have hp : Measurable (fun (p : (∀ i, X i) × (∀ i, Y i)) i => (p.1 i,p.2 i)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  let F := fun (p : (∀ i, X i) × (∀ i, Y i)) i => (p.1 i,p.2 i)
  let G := fun (p : ∀ i, X i × Y i) => ((fun i => (p i).1), (fun i => (p i).2))
  have hG : Measurable G :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hsplit : (Measure.pi (fun i => (μ i).prod (ν i))).map G =
      (Measure.pi μ).prod (Measure.pi ν) := by
    refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
        (FiniteSpanningSetsIn.pi fun i ↦ (ν i).toFiniteSpanningSetsIn))) ?_ |>.symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (FiniteSpanningSetsIn.pi (fun i ↦ (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
      · exact (FiniteSpanningSetsIn.pi (fun i ↦ (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · rintro _ ⟨A, ⟨A, hA, rfl⟩, ⟨_, ⟨C, hC, rfl⟩, rfl⟩⟩
      rw [Measure.map_apply hG ((MeasurableSet.univ_pi fun i => hA i (Set.mem_univ i)).prod (MeasurableSet.univ_pi fun i => hC i (Set.mem_univ i)))]
      rw [show G ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi C) = (Set.univ.pi fun i => A i ×ˢ C i) by
        ext p
        simp [G, Set.mem_pi, forall_and]]
      simp_rw [Measure.pi_pi, Measure.prod_prod, Finset.prod_mul_distrib]
      rw [Measure.pi_pi μ A, Measure.pi_pi ν C]
  change ((Measure.pi μ).prod (Measure.pi ν)).map F = _
  rw [← hsplit, Measure.map_map hp hG]
  have hFG : F ∘ G = id := by funext p i; exact Prod.eta (p i)
  rw [hFG, Measure.map_id]

set_option backward.isDefEq.respectTransparency false in
/-- The variation of an arbitrary product of Haar-restored pinned
measures is dominated by independent Haar translations and the input
variations. This also applies when a pinned measure is a cutoff difference. -/
theorem referenceUV_torusRestoreProduct_variation_le
    {b : ℕ} {f q : Fin b → ℕ} (L : ℝ) [Fact (0 < L)]
    (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (W i).variation] :
    let X (i : Fin b) := (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ
    let R (p : (Fin b → ReferenceUVSquareTorus L) × (∀ i, X i)) :=
      fun i => referenceUV_restoreLift L (p.1 i,p.2 i)
    (referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))).variation ≤
      ((Measure.pi (fun _ : Fin b => (volume : Measure (ReferenceUVSquareTorus L)))).prod
        (Measure.pi fun i => (W i).variation)).map R := by
  classical
  intro X R
  let G := ReferenceUVSquareTorus L
  let μ (i : Fin b) := referenceUV_restoreCoefficient L (W i)
  let ξ (i : Fin b) := ((volume : Measure G).prod (W i).variation).map (referenceUV_restoreLift L)
  haveI (i : Fin b) : IsFiniteMeasure (ξ i) := by unfold ξ; infer_instance
  haveI (i : Fin b) : IsFiniteMeasure (μ i).variation :=
    isFiniteMeasure_of_le (ξ i) (referenceUV_restoreCoefficient_variation_le L (W i))
  have hξ (i : Fin b) : (μ i).variation ≤ ξ i := referenceUV_restoreCoefficient_variation_le L (W i)
  have hm : Measure.pi ξ = ((Measure.pi (fun _ : Fin b => (volume : Measure G))).prod
      (Measure.pi fun i => (W i).variation)).map R := by
    let join := fun (p : (Fin b → G) × (∀ i, X i)) => fun i => (p.1 i,p.2 i)
    let restore := fun (p : ∀ i, G × X i) => fun i => referenceUV_restoreLift L (p i)
    have hj : Measurable join := Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hr : Measurable restore := Measurable.of_eval fun i =>
      (referenceUV_restoreLift_measurable L).comp (measurable_pi_apply i)
    change Measure.pi ξ = ((Measure.pi (fun _ : Fin b => (volume : Measure G))).prod
      (Measure.pi fun i => (W i).variation)).map (restore ∘ join)
    rw [← Measure.map_map hr hj, measurePi_prod_map]
    exact (Measure.pi_map_pi fun i => (referenceUV_restoreLift_measurable L).aemeasurable).symm
  exact (referenceUV_coefficientProduct_variation_le μ).trans ((measurePi_mono _ _ hξ).trans_eq hm)

/-- Every continuous position density is integrable against the
product of restored finite coefficients. Their restored positions
lie in the compact central cell, including on collision diagonals. -/
theorem referenceUV_torusRestoreProduct_integrable
    {b : ℕ} {f q : Fin b → ℕ} (L : ℝ) [Fact (0 < L)]
    (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (W i).variation]
    (D : (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → ℂ) (hD : Continuous D) :
    (referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))).Integrable D := by
  let X (i : Fin b) := (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ
  let G := ReferenceUVSquareTorus L
  let P := (Measure.pi (fun _ : Fin b => (volume : Measure G))).prod
    (Measure.pi fun i => (W i).variation)
  let R (p : (Fin b → G) × (∀ i, X i)) := fun i => referenceUV_restoreLift L (p.1 i,p.2 i)
  let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))
  have hV : τ.variation ≤ P.map R := referenceUV_torusRestoreProduct_variation_le L W
  haveI : IsFiniteMeasure τ.variation := isFiniteMeasure_of_le (P.map R) hV
  have hR : Measurable R := Measurable.of_eval fun i =>
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  let C : Set (∀ i, X i) := Set.pi Set.univ fun i => Set.pi Set.univ fun _ => Metric.closedBall 0 (L/2)
  have hC : IsCompact C := isCompact_univ_pi fun i => isCompact_univ_pi
    fun j : Fin (f i) ⊕ Fin (q i) => isCompact_closedBall _ _
  have hRmem (p : (Fin b → G) × (∀ i, X i)) : R p ∈ C :=
    fun i _ j _ => referenceUV_squareCellLift_mem_closedBall L _
  have hAE : ∀ᵐ x ∂P.map R, x ∈ C :=
    (ae_map_iff hR.aemeasurable hC.isClosed.measurableSet).2 (Filter.Eventually.of_forall hRmem)
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn hD.continuousOn
  apply Integrable.of_bound hD.measurable.aestronglyMeasurable M
  filter_upwards [ae_mono hV hAE] with x hx using hM x hx

/-- The variation of a weighted retained-slot pushforward for arbitrary
pinned input measures, measured after their independent Haar restorations. -/
theorem referenceUV_torusRestoreProduct_weightedVariation_le
    {b f q : ℕ} {f' q' : Fin b → ℕ} (L : ℝ) [Fact (0 < L)]
    (W : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (W i).variation]
    (D : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → ℂ) (hD : Continuous D)
    (keep : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → (Fin f ⊕ Fin q) → ℝ × ℝ)
    (hk : Measurable keep)
    (a : Fin f ⊕ Fin q) (w : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞) (hw : Measurable w) :
    let X (i : Fin b) := (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))
    let ν := (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    let R (p : (Fin b → ReferenceUVSquareTorus L) × (∀ i, X i)) :=
      fun i => referenceUV_restoreLift L (p.1 i,p.2 i)
    (∫⁻ y, w y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∫⁻ p, ‖D (R p)‖ₑ * w (referenceUV_wrapReanchor L a (keep (R p))) ∂
        (Measure.pi (fun _ : Fin b => (volume : Measure (ReferenceUVSquareTorus L)))).prod
          (Measure.pi (fun i => (W i).variation)) := by
  intro X τ ν R
  let G := ReferenceUVSquareTorus L
  let P := (Measure.pi (fun _ : Fin b => (volume : Measure G))).prod
    (Measure.pi fun i => (W i).variation)
  let r := referenceUV_wrapReanchor L a
  have hr : Measurable r := referenceUV_wrapReanchor_measurable L a
  have hR : Measurable R := Measurable.of_eval fun i =>
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hτ : τ.Integrable D := referenceUV_torusRestoreProduct_integrable L W D hD
  have htest : Measurable (fun x => ‖D x‖ₑ * w (r (keep x))) :=
    hD.measurable.enorm.mul (hw.comp (hr.comp hk))
  calc
    _ ≤ ∫⁻ y, w y ∂ν.variation.map r :=
      lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L a ν) le_rfl
    _ = ∫⁻ y, w (r y) ∂ν.variation := lintegral_map hw hr
    _ ≤ ∫⁻ x, ‖D x‖ₑ * w (r (keep x)) ∂τ.variation :=
      referenceUV_weightedVariation_map τ D hτ keep hk (w ∘ r) (hw.comp hr)
    _ ≤ ∫⁻ x, ‖D x‖ₑ * w (r (keep x)) ∂P.map R :=
      lintegral_mono' (referenceUV_torusRestoreProduct_variation_le L W) le_rfl
    _ = _ := lintegral_map htest hR

set_option backward.isDefEq.respectTransparency false in
/-- The finite placed shell cumulant depends continuously on all
incoming positions, for any choice of retained words and readout. -/
theorem referenceUV_torusPlacedCumulant_continuous
    {b d f : ℕ} {f' q' : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h k : ℤ)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (E : Fin f → GeneratorSpace d) (read : Algebra d →ₗ[ℂ] ℂ) :
    let X (i : Fin b) := (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let D (x : ∀ i, X i) := read (gaussianCovarianceJointCumulant
      (-referenceUV_bandCovariance L hL h k M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    Continuous D := by
  classical
  intro X D
  have hr : Continuous read := read.continuous_of_finiteDimensional
  apply hr.comp
  apply referenceUV_gaussianCumulant_continuous_of_words
  intro i
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let z := fun (l : Fin (f' i)) (x : ∀ i, X i) =>
    (κ i l).elim (referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x i (.inl l)), 0)
      (fun a => (0, E a))
  have hz (l : Fin (f' i)) : Continuous (z l) := by
    cases hl : κ i l with
    | none =>
      have hpos : Continuous (fun (x : ∀ i, X i) => x i (.inl l)) :=
        (continuous_apply (.inl l : Fin (f' i) ⊕ Fin (q' i))).comp (continuous_apply i)
      have ha := (referenceUV_positionFieldVector_continuous L hL M (β i l).1 (β i l).2).comp hpos
      simpa only [z, hl, Option.elim_none, Function.comp_apply] using ha.prodMk
        (continuous_const (y := (0 : GeneratorSpace d)))
    | some g =>
      simpa only [z, hl, Option.elim_some] using
        (continuous_const (y := ((0 : GeneratorSpace m), E g)))
  let B := (Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*d)))
  let Q := (ExteriorAlgebra.ιMulti ℂ (f' i) (M := GeneratorSpace m × GeneratorSpace d)).toMultilinearMap
  have he (x : ∀ i, X i) : Q (fun l => z l x) =
      ∑ f : Fin (f' i) → (Fin (2*m) ⊕ Fin (2*d)),
        (∏ l, B.coord (f l) (z l x)) • Q (fun l => B (f l)) := by
    conv_lhs => rw [← funext (fun l : Fin (f' i) => B.sum_repr (z l x))]
    simp only [Q.map_sum, Q.map_smul_univ, Module.Basis.coord_apply]
  change Continuous (fun x => Q (fun l => z l x))
  simp_rw [he]
  exact continuous_finsetSum _ fun f _ =>
    (continuous_finsetProd _ fun l _ => (B.coord (f l)).continuous_of_finiteDimensional.comp
      (hz l)).smul continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- A placed contraction can be estimated on independent copies of
Haar translation times the actual absolute pinned kernels. All its
pointwise cumulants and output tests use the restored positions. -/
theorem referenceUV_torusShellPlacement_HaarVariation_le
    {b d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h k : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (r' q' f' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (read : Algebra d →ₗ[ℂ] ℂ)
    (a : Fin f ⊕ Fin q) (w : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞) (hw : Measurable w) :
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (β i) M k n (j i)
    let W := fun i => referenceUV_torusCoefficient (r := r' i) L hL v (χ i) (β i) M k n (j i)
    let D := fun (x : ∀ i, X i) =>
      read (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    let R := fun (p : (Fin b → ReferenceUVSquareTorus L) × (∀ i, X i)) =>
      fun i => referenceUV_restoreLift L (p.1 i,p.2 i)
    (∫⁻ y, w y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∫⁻ p, ‖D (R p)‖ₑ * w (referenceUV_wrapReanchor L a (keep (R p))) ∂
        (Measure.pi (fun _ : Fin b => (volume : Measure (ReferenceUVSquareTorus L)))).prod
          (Measure.pi (fun i => (W i).variation)) := by
  classical
  intro X μ W D keep ν R
  haveI (i : Fin b) : IsFiniteMeasure (W i).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v (χ i) (β i) M k n (j i)
  have hμ : μ = fun i => referenceUV_restoreCoefficient L (W i) := by
    funext i
    exact referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv (χ i) (β i) M k n (j i)
  have hD : Continuous D :=
    referenceUV_torusPlacedCumulant_continuous L hL M h k β κ E read
  unfold ν
  rw [hμ]
  exact referenceUV_torusRestoreProduct_weightedVariation_le L W D hD keep
    (referenceUV_torusRetainedSlots_measurable _ e t) a w hw

end TiltedIsing.Impl.RG
