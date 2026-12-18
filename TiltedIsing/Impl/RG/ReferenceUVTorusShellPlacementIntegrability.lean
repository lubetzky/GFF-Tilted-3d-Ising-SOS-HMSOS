-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementTransfer
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionSupport
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementAmbient
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
import Mathlib.Tactic

/-! # Integrability of finite shell placements on the cell -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The chosen square-cell representative belongs to the closed
centered fundamental square. -/
theorem referenceUV_squareCellLift_mem_closedBall (L : ℝ) [Fact (0 < L)]
    (x : ReferenceUVSquareTorus L) :
    referenceUV_squareCellLift L x ∈ Metric.closedBall 0 (L/2) := by
  have hc (z : AddCircle L) : referenceUV_circleCellLift L z ∈ Metric.closedBall 0 (L/2) := by
    have hz := (AddCircle.measurableEquivIoc L (-L/2) z).property
    rw [Real.closedBall_eq_Icc]
    change -L/2 < referenceUV_circleCellLift L z ∧
      referenceUV_circleCellLift L z ≤ -L/2+L at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [← closedBall_prod_same]
  exact ⟨hc x.1, hc x.2⟩

private theorem integrable_of_ae_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (K : Set X) (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ.variation, x ∈ K)
    (F B : X → ℂ) (hF : Measurable F) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hB : Continuous B) :
    μ.Integrable (fun x => F x • B x) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
  apply Integrable.of_bound (hF.smul hB.measurable).aestronglyMeasurable C
  filter_upwards [hμ] with x hx
  change ‖F x • B x‖ ≤ C
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb x)).trans (hC x hx)

private theorem wedgeCoord_continuous {X : Type*} [TopologicalSpace X]
    {n d f : ℕ} (read : GaussianExternalAlgebra n d →ₗ[ℂ] ℂ)
    (V : Fin f → X → GeneratorSpace n × GeneratorSpace d) (hV : ∀ j, Continuous (V j)) :
    Continuous (fun x => read (ExteriorAlgebra.ιMulti ℂ f (fun j => V j x))) := by
  let b := (Pi.basisFun ℂ (Fin (2*n))).prod (Pi.basisFun ℂ (Fin (2*d)))
  let F := read.compMultilinearMap (ExteriorAlgebra.ιMulti ℂ f).toMultilinearMap
  have h (x : X) : read (ExteriorAlgebra.ιMulti ℂ f (fun j => V j x)) =
      ∑ a : Fin f → (Fin (2*n) ⊕ Fin (2*d)),
        (∏ i, b.coord (a i) (V i x)) * F (fun i => b (a i)) := by
    change F (fun j => V j x) = _
    conv_lhs => rw [← funext (fun i : Fin f => b.sum_repr (V i x))]
    simp only [F.map_sum, F.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  simp_rw [h]
  exact continuous_finsetSum _ fun a _ => (continuous_finsetProd _ fun i _ =>
    (b.coord (a i)).continuous_of_finiteDimensional.comp (hV i)).mul continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- Each coordinate of a placed incoming word is integrable against its
restored coefficient, with any measurable test bounded in norm by one.
The same holds for the connected density on the product of the blocks. -/
theorem referenceUV_torusShellPlacement_integrable
    {b d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (r q f : Fin b → ℕ) [∀ i, Nonempty (Fin (r i+q i))]
    (χ : ∀ i, Fin (q i) → Bool) (β : ∀ i, Fin (f i) → Bool × Bool)
    (j : ∀ i, Fin (f i) ⊕ Fin (q i))
    {t : ℕ} (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d))
    (read : Algebra d →ₗ[ℂ] ℂ)
    (F : ∀ i, ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → ℂ)
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r i)
      L hL v (χ i) (β i) M k n (j i)
    let W := fun i (x : (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) =>
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => (κ i l).elim
        (referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x (.inl l)), 0)
        (fun a => (0, e a)))
    let D := fun (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant
      (-referenceUV_bandCovariance L hL h k M) (fun i => W i (x i)))
    (∀ i l, (μ i).Integrable (fun x => F i x • basis.coord l (W i x))) ∧
      (referenceUV_coefficientProduct μ).Integrable D := by
  classical
  intro μ W D
  have (i : Fin b) : IsFiniteMeasure (μ i).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv (χ i) (β i) M k n (j i)
  let K (i : Fin b) : Set ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) :=
    Set.pi Set.univ fun _ => Metric.closedBall 0 (L/2)
  have hK (i : Fin b) : IsCompact (K i) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hμ (i : Fin b) : ∀ᵐ x ∂(μ i).variation, x ∈ K i := by
    filter_upwards [referenceUV_torusRestoredCoefficient_ae_central L hL v (χ i) (β i) M k n (j i)]
      with x hx l _
    rw [← hx l]
    exact referenceUV_squareCellLift_mem_closedBall L _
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
    (externalCovarianceFunctional (d := d) (-referenceUV_bandCovariance L hL h k M)) (V := Fin b))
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
theorem referenceUV_torusSubstitutedWord_integrable
    {r q f d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d))
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    let μ := referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M k n j
    let Q := fun l x => referenceUV_positionFieldVector L hL M (β l).1 (β l).2 x
    let W := fun (x : (Fin f ⊕ Fin q) → ℝ × ℝ) =>
      ExteriorAlgebra.ιMulti ℂ f (fun l => (Q l (x (.inl l)), P (Q l (x (.inl l)))))
    ∀ l, μ.Integrable (fun x => F x • basis.coord l (W x)) := by
  intro μ Q W l
  have : IsFiniteMeasure μ.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ β M k n j
  let K : Set ((Fin f ⊕ Fin q) → ℝ × ℝ) := Set.pi Set.univ fun _ => Metric.closedBall 0 (L/2)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hμ : ∀ᵐ x ∂μ.variation, x ∈ K := by
    filter_upwards [referenceUV_torusRestoredCoefficient_ae_central L hL v χ β M k n j]
      with x hx a _
    rw [← hx a]
    exact referenceUV_squareCellLift_mem_closedBall L _
  apply integrable_of_ae_compact μ K hK hμ F _ hF hb
  apply wedgeCoord_continuous
  intro a
  have hQ : Continuous (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => Q a (x (.inl a))) :=
    (referenceUV_positionFieldVector_continuous L hL M (β a).1 (β a).2).comp (continuous_apply _)
  exact hQ.prodMk (P.continuous_of_finiteDimensional.comp hQ)

set_option backward.isDefEq.respectTransparency false in
/-- Fourier pairing of the finite spatial contraction sum equals the
connected cumulant sum of the separately tested incoming words. -/
theorem referenceUV_torusShellPlacements_pair_fourier
    {A : Type*} {r q d : ℕ} (s : Finset A) (b : A → ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode L hL M)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ l, Measurable (φ l))
    (hb : ∀ l x, ‖φ l x‖ ≤ 1)
    (r' q' f' : ∀ a, Fin (b a) → ℕ) [∀ a i, Nonempty (Fin (r' a i+q' a i))]
    (χ' : ∀ a i, Fin (q' a i) → Bool) (β : ∀ a i, Fin (f' a i) → Bool × Bool)
    (j : ∀ a i, Fin (f' a i) ⊕ Fin (q' a i))
    (κ : ∀ a i, Fin (f' a i) → Option (Fin u.card))
    (e : ∀ a, Fin u.card ≃ Σ i, ↥(referenceUV_placedSlots (κ a) i))
    (t : ∀ a, Fin q ≃ Σ i, Fin (q' a i))
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let μ := fun a i => referenceUV_torusRestoredCoefficient (r := r' a i)
      L hL v (χ' a i) (β a i) M k n (j a i)
    let read := (monomialBasis d).coord u
    let C := -referenceUV_bandCovariance L hL h k M
    let E := fun l => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl l)
    let ψ := fun l x => Complex.exp
      (referenceDensityTorusRawFourierPhase L (p l).val (if (α l).2 then x else -x))
    let W := fun a i (x : (Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) =>
      ExteriorAlgebra.ιMulti ℂ (f' a i) (fun l => (κ a i l).elim
        (referenceUV_positionFieldVector L hL M (β a i l).1 (β a i l).2 (x (.inl l)), 0)
        (fun a => (0, E a)))
    let w := fun a => (∏ i, ((r' a i).factorial : ℝ) * ((q' a i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    let keep := fun a => referenceUV_torusRetainedSlots (referenceUV_placedSlots (κ a)) (e a) (t a)
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ l, ψ l (y (.inl l))) * ∏ l, φ l (y (.inr l))
    let F := fun a i (x : (Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) =>
      (∏ l : ↥(referenceUV_placedSlots (κ a) i), ψ ((e a).symm ⟨i,l⟩) (x (.inl l.val))) *
        ∏ l : Fin (q' a i), φ ((t a).symm ⟨i,l⟩) (x (.inr l))
    let τ := fun a => referenceUV_coefficientProduct (μ a)
    let D := fun a (x : ∀ i, (Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant C (fun i => W a i (x i)))
    (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ a ∈ s, w a •
      ((τ a).withDensity (D a) (ContinuousLinearMap.mul ℝ ℂ)).map (keep a)]) =
      ∑ a ∈ s, (w a : ℂ) * read (gaussianCovarianceJointCumulant C (fun i =>
        ∑ l, (∫ᵛ x, F a i x • basis.coord l (W a i x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ a i]) • basis l)) := by
  classical
  intro μ read C E ψ W w keep g F τ D
  have hψ (l) : Measurable (ψ l) := by
    have hc : Continuous (fun x => referenceDensityTorusRawFourierPhase L (p l).val x) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    have h : Continuous (fun x : ℝ × ℝ => if (α l).2 then x else -x) := by
      split_ifs
      · exact continuous_id
      · exact continuous_neg
    exact (Complex.continuous_exp.comp (hc.comp h)).measurable
  have hbψ (l x) : ‖ψ l x‖ ≤ 1 := by
    simp [ψ, Complex.norm_exp, referenceDensityTorusRawFourierPhase, Complex.mul_re]
  have hF (a i) : Measurable (F a i) :=
    (Finset.measurable_prod _ fun l _ => (hψ _).comp
      (measurable_pi_apply (Sum.inl l.val : Fin (f' a i) ⊕ Fin (q' a i)))).mul
      (Finset.measurable_prod _ fun l _ => (hφ _).comp
        (measurable_pi_apply (Sum.inr l : Fin (f' a i) ⊕ Fin (q' a i))))
  have hbF (a i x) : ‖F a i x‖ ≤ 1 := by
    simp only [F, norm_mul, norm_prod]
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => hbψ _ _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => hb _ _)
  have hi (a : A) := referenceUV_torusShellPlacement_integrable L hL M h k n v hv
    (r' a) (q' a) (f' a) (χ' a) (β a) (j a) (κ a) E basis read (F a) (hF a) (hbF a)
  exact referenceUV_torusShellPlacements_pair_fourier_of_integrable s b L hL M h k n v hv
    u α p φ hφ hb r' q' f' χ' β j κ e t basis
    (fun a _ => (hi a).1) (fun a _ => (hi a).2)

/-- The retained contraction sum has finite variation and is supported on
the cell. Both properties hold for the signed measures themselves,
with no restriction excluding collision diagonals. -/
theorem referenceUV_torusPlacedContractions_finite_central
    {A : Type*} {d f q : ℕ} (S : Finset A) (w : A → ℝ) (b : A → ℕ)
    (r' q' f' : ∀ a, Fin (b a) → ℕ) [∀ a i, Nonempty (Fin (r' a i+q' a i))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ∀ a i, Fin (q' a i) → Bool) (β : ∀ a i, Fin (f' a i) → Bool × Bool)
    (j : ∀ a i, Fin (f' a i) ⊕ Fin (q' a i))
    (κ : ∀ a i, Fin (f' a i) → Option (Fin f))
    (e : ∀ a, Fin f ≃ Σ i, ↥(referenceUV_placedSlots (κ a) i))
    (t : ∀ a, Fin q ≃ Σ i, Fin (q' a i))
    (E : Fin f → GeneratorSpace d) (read : Algebra d →ₗ[ℂ] ℂ)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let τ := fun a => referenceUV_coefficientProduct (fun i =>
      referenceUV_torusRestoredCoefficient (r := r' a i) L hL v (χ a i) (β a i) M k n (j a i))
    let D := fun a (x : ∀ i, (Fin (f' a i) ⊕ Fin (q' a i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
        (fun i => referenceUV_torusPlacedWord L hL M (β a) (κ a) E i (x i)))
    let ν := fun a => ((τ a).withDensity (D a) (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_torusRetainedSlots (referenceUV_placedSlots (κ a)) (e a) (t a))
    let W := ∑ a ∈ S, w a • ν a
    IsFiniteMeasure W.variation ∧
      ∀ᵐ x ∂W.variation, ∀ l, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x l)) = x l := by
  intro τ D ν W
  have hD (a : A) : (τ a).Integrable (D a) :=
    (referenceUV_torusShellPlacement_integrable L hL M h k n v hv (r' a) (q' a) (f' a)
      (χ a) (β a) (j a) (κ a) E basis read (fun _ _ => 1)
      (fun _ => measurable_const) (fun _ _ => by simp)).2
  have hfinite (a : A) : IsFiniteMeasure (ν a).variation := by
    letI := referenceUV_withComplexDensity_finiteVariation (τ a) (D a) (hD a)
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_map_le (μ :=
      (τ a).withDensity (D a) (ContinuousLinearMap.mul ℝ ℂ)))
  have hweighted (a : A) : IsFiniteMeasure (w a • ν a).variation := by
    letI := hfinite a
    rw [VectorMeasure.variation_smul]
    infer_instance
  have : IsFiniteMeasure (∑ a ∈ S, (w a • ν a).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun a _ => (hweighted a).measure_univ_lt_top
  refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le S _),
    referenceUV_finsetSum_ae_central L S w ν (fun a _ => ?_)⟩
  exact referenceUV_torusRetainedContraction_ae_central_of_integrable (r' a) (q' a) (f' a)
    L hL v hv (χ a) (β a) M k n (j a) (referenceUV_placedSlots (κ a)) (e a) (t a) (D a) (hD a)

end TiltedIsing.Impl.RG
