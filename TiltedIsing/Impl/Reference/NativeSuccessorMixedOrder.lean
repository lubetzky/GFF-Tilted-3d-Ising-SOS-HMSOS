-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMixedPair
public import TiltedIsing.Impl.Reference.NativeSuccessorRooted
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # From a marked native order to its relative coefficient tests -/

public section

open MeasureTheory PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The independent restored coefficients can be paired before or
after taking their ordered shell cumulant. This is valid for the
centered pencil, with either the vacuum or the outgoing pair readout. -/
theorem nativeMixedPairedJetWords_cumulant_eq_integral
    {b : ℕ} {f src : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let X (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        nativeOrdinaryOccurrenceJet c L T a (β i l) ((dirs i l).map ![(1,0),(0,1)]) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute (nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)))))) =
      ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro X μ
  let m := irDim c L
  let v (i : Fin b) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => nativeOrdinaryOccurrenceJet c L T a (β i l) ((dirs i l).map ![(1,0),(0,1)]) (y (.inl l)))
  let ν (i : Fin b) := referenceUV_restoreCoefficient T (U i)
  haveI allFinite (i : Fin b) : IsFiniteMeasure (ν i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let F : MultilinearMap ℂ (fun _ : Fin b => Alg m) ℂ := centeredCumulantTest C read
  have hI (i : Fin b) (u : Finset (Fin (4*m))) :
      (ν i).Integrable (fun y => (basis m).coord u (v i y)) :=
    by
      obtain ⟨hm, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
        ((basis m).coord u) (β i) (fun l => (dirs i l).map ![(1,0),(0,1)])
      exact Integrable.of_bound (hm.comp
        (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin (f i) ⊕ Fin (src i)))).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun y => hB (y ∘ Sum.inl))
  have h := referenceUV_coefficientProduct_pair_multilinear ν (basis m) F v hI
  change (∫ᵛ y, F (X y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
    F (fun i => nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)) at h
  simpa only [F, centeredCumulantTest_apply] using h.symm

/-- A field division acts on the signed measure of each degree-labelled row. -/
theorem nativeSuccessorPairedJetWord_rescaleEven
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a ζ : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    rescaleEven ζ (nativeSuccessorPairedJetWord c L T a β dirs U) =
      nativeSuccessorPairedJetWord c L T a β dirs (ζ^(f/2) • U) := by
  classical
  let Y (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    ExteriorAlgebra.ιMulti ℂ f (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
      ((dirs l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l)))
  unfold nativeSuccessorPairedJetWord
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hDegree : rescaleEven ζ (basis _ u : Alg (irDim c L)) = ζ^(u.card/2) • basis _ u := by
    simp [rescaleEven, Module.Basis.constr_basis]
  rw [map_smul, hDegree, smul_smul]
  unfold nativeSuccessorPairedJetCoord
  rw [referenceUV_restoreCoefficient_smul]
  have : IsFiniteMeasure (referenceUV_restoreCoefficient T U).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
  obtain ⟨hF, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β (fun i => (dirs i).map ![(1,0),(0,1)])
  let F (y : (Fin f ⊕ Fin m) → ℝ × ℝ) := (basis _).coord u (Y y)
  have hMeas : Measurable F := hF.comp
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin m))
  change ((∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) *
     ζ^(u.card/2)) • basis _ u =
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
      ζ^(f/2) • referenceUV_restoreCoefficient T U]) • basis _ u
  rw [coefficientPair_complex_smul _ _ F hMeas B (fun y => hB (y ∘ Sum.inl))]
  by_cases hu : u.card = f
  · have hpow := congrArg (fun n : ℕ => ζ^(n/2)) hu
    rw [hpow]
    let μ := referenceUV_restoreCoefficient T U
    let m := μ.variation
    let k := ComplexMeasure.rnDeriv μ m
    have hk : Integrable k m := ComplexMeasure.integrable_rnDeriv μ m
    have hμ : m.withDensityᵥ k = μ := complex_withDensity_rnDeriv_variation μ
    have hPull :
        (∫ᵛ y, ζ^(f/2) * F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
          ζ^(f/2) * (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
      rw [← hμ, referenceUV_pair_withDensityᵥ _ _ hk F hMeas B (fun y => hB (y ∘ Sum.inl)),
        referenceUV_pair_withDensityᵥ _ _ hk _ (hMeas.const_mul _) (‖ζ^(f/2)‖*B)
          (fun y => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB (y ∘ Sum.inl)) (norm_nonneg _))),
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rw [show (∫ᵛ y, ζ^(f/2) * F y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T U]) = _ from hPull]
    exact congrArg (fun b : ℂ => b • basis _ u) (mul_comm _ _)
  · have hZero (y : (Fin f ⊕ Fin m) → ℝ × ℝ) : F y = 0 :=
      coord_wedge_eq_zero_of_card_ne _ u (2*irDim c L) (by omega) hu
    simp only [hZero, VectorMeasure.integral_zero, zero_mul, mul_zero]

/-- At zero source momentum, the relative mixed subset tests, summed
over one source label and the ordinary tuple, reconstruct the exact
marked order. The source occurrence remains part of each signed measure
throughout the reconstruction. -/
theorem nativeMarkedOrder_torusSubsetSum_of_coordinateRows
    {I H : Type}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j n : ℕ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (f : I → ℕ) (k : H → ℕ) (hf : ∀ i, Even (f i)) (hk : ∀ x, Even (k x))
    (β : ∀ i, Fin (f i) → Bool × Bool) (γ : ∀ x, Fin (k x) → Bool × Bool)
    (d : ∀ i, Fin (f i) → List (Fin 2)) (e : ∀ x, Fin (k x) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (W : ∀ x, VectorMeasure ((Fin (k x) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ x, IsFiniteMeasure (W x).variation] :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c / 2 * L
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L
    let ζ := (nativeDivisor D g j)⁻¹
    let C := nativeReceivingCovariance D g L j
    let b := basis (irDim c L)
    let Y i := nativeSuccessorPairedJetWord c L T a (β i) (d i) (U i)
    let Z x := nativeSuccessorPairedJetWord c L T a (γ x) (e x) (W x)
    (∀ u, Summable (fun i => ‖b.coord u (Y i)‖)) →
    (∀ u, HasSum (fun i => b.coord u (Y i)) (b.coord u A)) →
    (∀ u, Summable (fun i => ‖b.coord u (Z i)‖)) →
    (∀ u, HasSum (fun i => b.coord u (Z i)) (b.coord u S)) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, read 1 = 0 →
      let test (q : ℕ) (δ : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2)) :=
        nativeOrdinaryLabelledRetainedRead c L T a read δ (fun l => (ds l).map ![(1,0),(0,1)])
      (∀ q δ ds (y : Fin q → ℝ × ℝ) v, test q δ ds (fun l => y l + v) = test q δ ds y) →
      let deg (p : H × (Fin n → I)) := Fin.cons (k p.1) (f ∘ p.2)
      let src : Fin (n+1) → ℕ := Fin.cons 1 (fun _ => 0)
      let kept (l : Fin 1) : Σ i : Fin (n+1), Fin (src i) := ⟨0, l⟩
      let color (p : H × (Fin n → I)) : ∀ i, Fin (deg p i) → Bool × Bool :=
        Fin.cases (γ p.1) (fun i => β (p.2 i))
      let dirs (p : H × (Fin n → I)) : ∀ i, Fin (deg p i) → List (Fin 2) :=
        Fin.cases (e p.1) (fun i => d (p.2 i))
      let M (p : H × (Fin n → I)) : ∀ i, VectorMeasure ((Fin (deg p i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ :=
        Fin.cases (ζ^(k p.1/2) • W p.1) (fun i => U (p.2 i))
      letI finite (p : H × (Fin n → I)) (i : Fin (n+1)) : IsFiniteMeasure (M p i).variation :=
        Fin.cases (motive := fun i => IsFiniteMeasure (M p i).variation)
          (by change IsFiniteMeasure ((ζ^(k p.1/2)) • W p.1).variation
              rw [VectorMeasure.variation_smul]
              infer_instance)
          (fun i => by change IsFiniteMeasure (U (p.2 i)).variation; infer_instance) i
      HasSum (fun p : H × (Fin n → I) => (n.factorial : ℂ)⁻¹ * (T : ℂ)^2 *
        ∑ K, nativeMixedLabelledTorusSubsetPair D g j L 0 (color p) (dirs p) kept (M p) K
          (fun q δ ds y => test q δ ds (y ∘ Sum.inl)))
        (read (coeff n (markedStepLogSeries (partialWick C) (substitute A) (substitute (rescaleEven ζ S))))) := by
  classical
  intro c P T a V A S ζ C b Y Z hYs hY hZs hZ read hr test hTest deg src kept color dirs M
  letI (p : H × (Fin n → I)) (i : Fin (n+1)) : IsFiniteMeasure (M p i).variation :=
    Fin.cases (motive := fun i => IsFiniteMeasure (M p i).variation)
      (by change IsFiniteMeasure ((ζ^(k p.1/2)) • W p.1).variation
          rw [VectorMeasure.variation_smul]
          infer_instance)
      (fun i => by change IsFiniteMeasure (U (p.2 i)).variation; infer_instance) i
  have h := nativeMarkedOrder_hasSum_of_coordinateRows D g w L j n Y Z hYs hY hZs hZ read
  refine h.congr_fun fun p => ?_
  have hEven (i : Fin (n+1)) : Even (deg p i) :=
    Fin.cases (motive := fun i => Even (deg p i)) (hk p.1) (fun i => hf (p.2 i)) i
  let X₀ : Alg (irDim c L) := rescaleEven ζ (Z p.1)
  let X₁ : Fin n → Alg (irDim c L) := Y ∘ p.2
  let Q (i : Fin (n+1)) := nativeSuccessorPairedJetWord c L T a (color p i) (dirs p i) (M p i)
  let X : Fin (n+1) → Alg (irDim c L) := Fin.cons X₀ X₁
  have hQ₀ : Q 0 = X 0 :=
    (nativeSuccessorPairedJetWord_rescaleEven c L T a ζ (γ p.1) (e p.1) (W p.1)).symm
  have hQ₁ (i : Fin n) : Q i.succ = X i.succ := rfl
  have hQ : Q = X := funext (Fin.cases hQ₀ hQ₁)
  have hInt := nativeMixedPairedJetWords_cumulant_eq_integral c L T a (color p) (dirs p) (M p)
    (Matrix.diagonal C) read
  have hPair := nativeMixedLabelledRestoredCumulant_pair_eq_torusSubsetSum_of_translate
    D g j hL hEven 0 (color p) (dirs p) kept (M p) read hr hTest
  change read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => splitAlg (substitute (Q i))))) = _ at hInt
  rw [hQ] at hInt
  change _ = (n.factorial : ℂ)⁻¹ *
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i)))))
  rw [hInt, hPair, mul_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
