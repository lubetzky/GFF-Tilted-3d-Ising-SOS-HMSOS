-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarWickDensity
public import TiltedIsing.Impl.RG.SelectedFiniteWindowProfileCumulant
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledCoordinates
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge

/-! # Scalar Wick readout of source-tested finite-window words -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem scalarCumulant_eq_fastWedge {k : ℕ} {f : Fin k → ℕ}
    (c L T : ℝ) (a : ℂ) (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (y : ∀ i, Fin (f i) → ℝ × ℝ) :
    let W i := ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i l))
    let F i := ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i l),
        (0 : GeneratorSpace (irDim c L))))
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (W i))))) =
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant C F)) := by
  intro W F
  let Z : GeneratorSpace (irDim c L) →ₗ[ℂ] GeneratorSpace (irDim c L) := 0
  let B := (LinearMap.id : GeneratorSpace (irDim c L) →ₗ[ℂ] _).prodMap Z
  have hword (i : Fin k) : ExteriorAlgebra.map B (splitAlg (substitute (W i))) = F i := by
    simp only [W, F, substitute, splitAlg, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext l
    change B ((LinearMap.prod xiGen phiGen) (shiftGen
      (nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i l)))) = _
    rw [nativeOrdinary_split_shift_occurrenceJet]
    rfl
  rw [← funext hword, show B = LinearMap.id.prodMap Z from rfl,
    gaussianCovarianceJointCumulant_map_external]
  simp only [scalarPart_phiEmbed, SiteCluster.algebraMapInv_map]

/-- A balanced tuple of source-tested restored words has the signed
scalar Wick density at the actual finite-window ratio. The source tests
stay inside the joint integral, including when both belong to one vertex. -/
theorem packet8_finiteWindow_profileScalarCumulant_eq_wickIntegral
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r : ℕ} {f m : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (G : ∀ i, ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) → ℂ)
    (hG : ∀ i, Measurable (G i)) (B : Fin (r+1) → ℝ) (hB : ∀ i y, ‖G i y‖ ≤ B i) :
    let k (i : Fin (r+1)) (_ : Fin (f i)) : Option (Fin 0) := none
    let R := referenceUV_torusPlacedRole β k
    ∀ (hb : firstTreeRoleCount R .fastWhite = firstTreeRoleCount R .fastBlack),
    let q := firstTreeRoleCount R .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let pos (y : ∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) (z : JetKernelOneStepInputSlots f) :=
      y z.1 (.inl z.2)
    let black (l : Fin q) := pick (.inl l)
    let white (l : Fin q) := pick (.inr (.inl l))
    let M y := (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance
      (fun l => (β (black l).1 (black l).2).1) (fun l => (β (white l).1 (white l).2).1)
      (pos y ∘ black) (pos y ∘ white)
      (fun l => dirs (black l).1 (black l).2) (fun l => dirs (white l).1 (white l).2)
    let μ i := referenceUV_restoreCoefficient T (U i)
    let W i (y : (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ (f i)
        (fun l => nativeOrdinaryOccurrenceJet c w.L T a (β i l) ((dirs i l).map E) (y (.inl l)))
    let V i := ∑ u : Finset (Fin (4 * irDim c w.L)),
      (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis _ u
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (V i))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ y, (∏ i, G i (y i)) * nativePositionHistoryDensity A (M y) H.1.val H.2.val
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] := by
  classical
  intro k R hb q A pick c T a C E pos black white M μ W V
  have h := packet8_finiteWindow_profileCumulant_eq_integral w g j β
    (fun i l => (dirs i l).map E) U G hG B hB scalarPart
  refine h.trans ?_
  let Y := ∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ
  let ν := referenceUV_coefficientProduct μ
  let : ∀ i, IsFiniteMeasure (μ i).variation := fun i =>
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite μ
  let x (y : Y) := (pos y ∘ black, pos y ∘ white)
  have hX : Measurable x :=
    (Measurable.of_eval fun l => (measurable_pi_apply
      (Sum.inl (black l).2 : Fin (f (black l).1) ⊕ Fin (m (black l).1))).comp
      (measurable_pi_apply (black l).1)).prodMk
      (Measurable.of_eval fun l => (measurable_pi_apply
        (Sum.inl (white l).2 : Fin (f (white l).1) ⊕ Fin (m (white l).1))).comp
        (measurable_pi_apply (white l).1))
  let D := w.D
  let z := zAt w g j
  let χ (l : Fin q) := (β (black l).1 (black l).2).1
  let ψ (l : Fin q) := (β (white l).1 (white l).2).1
  let d (l : Fin q) := dirs (black l).1 (black l).2
  let e (l : Fin q) := dirs (white l).1 (white l).2
  let cov (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    (selectedTorusGeometryAtRatio D z j w.L).covariance χ ψ p.1 p.2 d e
  have hCovData : Continuous cov ∧ ∃ K, IsCompact K ∧ ∀ p, cov p ∈ K :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded D w.L z j χ ψ d e
  obtain ⟨hCov, K, hK, hIn⟩ := hCovData
  have hm : Measurable (cov ∘ x) := hCov.measurable.comp hX
  have hGprod : Measurable (fun y : Y => ∏ i, G i (y i)) :=
    Finset.measurable_prod _ fun i _ => (hG i).comp (measurable_pi_apply i)
  have hBprod (y : Y) : ‖∏ i, G i (y i)‖ ≤ ∏ i, max 0 (B i) := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
      (hB i (y i)).trans (le_max_right _ _)
  have hInt (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      ν.Integrable (fun y => (∏ i, G i (y i)) * nativePositionHistoryDensity A (M y) H.1.val H.2.val) := by
    have hd := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
    have hi := finiteWindowHistoryDensity_integrable ν.variation (cov ∘ x) hm _ hd K hK
      (fun y => hIn (x y))
    change Integrable (fun y => (∏ i, G i (y i)) *
      nativePositionHistoryDensity A (cov (x y)) H.1.val H.2.val) ν.variation
    exact hi.bdd_mul hGprod.aestronglyMeasurable (Filter.Eventually.of_forall hBprod)
  rw [← VectorMeasure.integral_finsetSum Finset.univ (fun H _ => hInt H)]
  apply VectorMeasure.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [← Finset.mul_sum]
  apply congrArg ((∏ i, G i (y i)) * ·)
  have hFast := scalarCumulant_eq_fastWedge c w.L T a (Matrix.diagonal C) β
    (fun i l => (dirs i l).map E) (fun i l => y i (.inl l))
  dsimp only at hFast
  refine hFast.trans ?_
  let yField (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin 0) :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0 l
  have hWick := packet8_finiteWindowScalarTuple_eq_wickDensities w g j hf β dirs yField hb
  dsimp only at hWick
  exact hWick

/-- A source-tested tuple with unequal numbers of black and white fast
fields has zero scalar cumulant at the actual finite-window ratio. -/
theorem packet8_finiteWindow_profileScalarCumulant_eq_zero_of_unbalanced
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r : ℕ} {f m : Fin (r+1) → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (G : ∀ i, ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) → ℂ)
    (hG : ∀ i, Measurable (G i)) (B : Fin (r+1) → ℝ) (hB : ∀ i y, ‖G i y‖ ≤ B i) :
    let k (i : Fin (r+1)) (_ : Fin (f i)) : Option (Fin 0) := none
    let R := referenceUV_torusPlacedRole β k
    firstTreeRoleCount R .fastWhite ≠ firstTreeRoleCount R .fastBlack →
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let μ i := referenceUV_restoreCoefficient T (U i)
    let W i (y : (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ (f i)
        (fun l => nativeOrdinaryOccurrenceJet c w.L T a (β i l) ((dirs i l).map E) (y (.inl l)))
    let V i := ∑ u : Finset (Fin (4 * irDim c w.L)),
      (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis _ u
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (V i))))) = 0 := by
  intro k R hn c T a C E μ W V
  have h := packet8_finiteWindow_profileCumulant_eq_integral w g j β
    (fun i l => (dirs i l).map E) U G hG B hB scalarPart
  refine h.trans ?_
  rw [← VectorMeasure.integral_zero (μ := referenceUV_coefficientProduct μ)
    (B := ContinuousLinearMap.mul ℝ ℂ)]
  apply VectorMeasure.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  let yField (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin 0) :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0 l
  have hFast := scalarCumulant_eq_fastWedge c w.L T a (Matrix.diagonal C) β
    (fun i l => (dirs i l).map E) (fun i l => y i (.inl l))
  have hZero := nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c w.L T a
    (Matrix.diagonal C) β k (fun i l => (dirs i l).map E)
    (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c w.L)) yField hn
  dsimp only at hFast
  change (∏ i, G i (y i)) *
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (W i (y i)))))) = 0
  rw [hFast]
  change (∏ i, G i (y i)) *
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => nativeOrdinaryPlacedJetWord c w.L T a β
        (fun i l => (dirs i l).map E) k Fin.elim0 i (yField i)))) = 0
  simp only [hZero, map_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
