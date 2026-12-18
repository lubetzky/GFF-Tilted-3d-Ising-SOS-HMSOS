-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairExpansion
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # The restored pair integrated in its signed placement order -/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredPlacedTest_continuous
    {b d t : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ) (read : Algebra d →ₗ[ℂ] ℂ) :
    Continuous (fun y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ =>
      read (gaussianCovarianceJointCumulant C (fun i =>
        nativeCenteredPlacedWord c L T a β k e i (y i)))) := by
  letI externalAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra (irDim c L) d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI externalSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra (irDim c L) d) :=
    algebraContinuousSMul _
  apply read.continuous_of_finiteDimensional.comp
  apply referenceUV_gaussianCumulant_continuous_of_words
  intro i
  let Y := ∀ k, (Fin (f k) ⊕ Fin 0) → ℝ × ℝ
  let m := irDim c L
  let z (l : Fin (f i)) (y : Y) := (k i l).elim
    ((nativeCenteredFastProbe c L T a (β i l) (y i (.inl l)), 0) :
      GeneratorSpace m × GeneratorSpace d)
    (fun q => (0, e q))
  have hz (l : Fin (f i)) : Continuous (z l) := by
    cases hk : k i l with
    | some q => simpa only [z, hk, Option.elim_some] using
        (continuous_const (y := ((0 : GeneratorSpace m), e q)))
    | none =>
      simp only [z, hk, Option.elim_none]
      refine Continuous.prodMk ?_ continuous_const
      unfold nativeCenteredFastProbe
      have hpos : Continuous (fun y : Y => y i (.inl l)) :=
        (continuous_apply (Sum.inl l : Fin (f i) ⊕ Fin 0)).comp (continuous_apply i)
      have hV : Continuous (fun y : Y =>
          packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))) :=
        (retainedPositionProbe_continuous c L T a (β i l)).comp hpos
      split_ifs
      · exact continuous_finsetSum _ fun p _ =>
          ((continuous_apply (phiIdx p false)).comp hV).smul continuous_const
      · exact continuous_finsetSum _ fun p _ =>
          ((continuous_apply (phiIdx p true)).comp hV).smul continuous_const
  let B := (Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*d)))
  let Q := (ExteriorAlgebra.ιMulti ℂ (f i) (M := GeneratorSpace m × GeneratorSpace d)).toMultilinearMap
  have he (y : Y) : Q (fun l => z l y) =
      ∑ w : Fin (f i) → (Fin (2*m) ⊕ Fin (2*d)),
        (∏ l, B.coord (w l) (z l y)) • Q (fun l => B (w l)) := by
    conv_lhs => rw [← funext (fun l : Fin (f i) => B.sum_repr (z l y))]
    simp only [Q.map_sum, Q.map_smul_univ, Module.Basis.coord_apply]
  change Continuous (fun y : Y => Q (fun l => z l y))
  simp_rw [he]
  exact continuous_finsetSum _ fun w _ =>
    (continuous_finsetProd _ fun l _ => (B.coord (w l)).continuous_of_finiteDimensional.comp
      (hz l)).smul continuous_const

/-- The finite exterior pair readout integrated against a tuple of
restored ordinary coefficients equals the sum of its signed placement
integrals. The label weights stay inside the same complex pairing as
their connected cumulant. -/
theorem nativeCenteredPair_wordIntegral_eq_uniquePlacementIntegrals
    {b : ℕ} {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius D
    let m := irDim c L
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let z : Fin m := irEquiv c L (⟨(0,0), hn⟩, w)
    let u : Finset (Fin (2*m)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
    let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let V (y : Y) (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
    let read := nativeOutgoingProbe D g w L (j+1)
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
        ∫ᵛ y, (∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V y i l) (ι q))) *
          read (phiEmbed (gaussianCovarianceJointCumulant C
            (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro c m s T a z u ι e Y V X C read μ
  let K := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let W (k : K) (y : Y) := ∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V y i l) (ι q))
  let F (k : K) (y : Y) := read (phiEmbed (gaussianCovarianceJointCumulant C
    (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i))))
  have hV (i : Fin b) (l : Fin (f i)) : Continuous (fun y : Y => V y i l) :=
    (retainedPositionProbe_continuous c L T a _).comp
      ((continuous_apply _).comp (continuous_apply _))
  have hW (k : K) : Continuous (W k) := by
    refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun l _ => ?_
    cases hk : k.val i l with
    | none => exact continuous_const
    | some q =>
      exact (continuous_apply (ι q)).comp (phiGen.continuous_of_finiteDimensional.comp (hV i l))
  let R : Algebra m →ₗ[ℂ] ℂ := read.comp (phiEmbed (m := m)).toLinearMap
  have hF (k : K) : Continuous (F k) :=
    centeredPlacedTest_continuous c L T a β k.val e C R
  have hI (k : K) : μ.Integrable (fun y => W k y * F k y) :=
    referenceUV_torusRestoreProduct_integrable T U _ ((hW k).mul (hF k))
  have hpoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (X y i))))) = ∑ k : K, W k y * F k y :=
    nativeCenteredPair_cumulant_eq_uniquePlacements D g w L j x τ hn β y
  simp_rw [hpoint]
  exact VectorMeasure.integral_finsetSum _ (fun k _ => hI k)

/-- In the joint Haar integral the restoring image signs cancel
against the ordered incoming probes before the cumulant is read.
This applies to the entire centered pencil and to either scalar
readout on its original exterior carrier. -/
theorem nativeCenteredCumulant_restoreSign
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (p : Fin b → ReferenceUVSquareTorus T)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let X (v : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        packet7C3RetainedPositionProbe c L T a (β i l) (v i (.inl l)))
    let F (v : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
      read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (X v i)))))
    (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (p i,y i))) *
        F (fun i => referenceUV_restoreLift T (p i,y i)) =
      F (fun i l => y i l + referenceUV_squareCellLift T (p i)) := by
  intro X F
  let v (i : Fin b) := referenceUV_restoreLift T (p i,y i)
  let u (i : Fin b) (l : Fin (f i) ⊕ Fin 0) := y i l + referenceUV_squareCellLift T (p i)
  let σ (i : Fin b) := referenceUV_liftSign (referenceUV_restoreLiftImages T (p i,y i))
  let W (i : Fin b) := splitAlg (substitute (X v i))
  have h (i : Fin b) : splitAlg (substitute (X u i)) = σ i • W i := by
    have hX : σ i • X v i = X u i :=
      nativeCenteredRetainedWord_restore_sign c L T Fact.out a (β i) (p i,y i)
    rw [← hX, map_smul, map_smul]
  let G := firstSourceCumulantMultilinear
    (externalCovarianceFunctional (d := irDim c L) C) (V := Fin b)
  have H : gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X u i))) =
      (∏ i, σ i) • gaussianCovarianceJointCumulant C W := by
    rw [show (fun i => splitAlg (substitute (X u i))) = fun i => σ i • W i from funext h]
    simp only [← firstSourceCumulantMultilinear_gaussian]
    exact G.map_smul_univ σ W
  change (∏ i, σ i) * F v = F u
  unfold F
  rw [H, map_smul, map_smul, smul_eq_mul]

end TiltedIsing.Impl.Reference.Packet7R1
