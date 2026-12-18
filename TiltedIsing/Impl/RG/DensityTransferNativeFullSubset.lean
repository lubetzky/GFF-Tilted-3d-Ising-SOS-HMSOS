-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeSubset
public import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries

/-! # The full unary subset at a moving source transfer -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- With no contractions, the fully retained unary coefficient reads
as the incoming moving word itself. This identifies the carry term to
remove from the full unary cumulant before counting proper Wick rows. -/
theorem selectedNativeTransferFullSubset_coord_eq_input
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (hDirs : ∀ l, (dirs l).length ≤ 2)
    (K : NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β)) (hK : K.pairs = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let window : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let ν := K.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
      (fun l : Fin 1 => (⟨0,l⟩ : Σ _ : Fin 1, Fin 1)) (fun _ => U) (fun _ => 1) 1
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    read (finiteWindowTransferWord window K.colors (K.directions (fun _ => dirs)) (fun _ => n) ν) =
      read (finiteWindowTransferWord window β dirs (fun _ => n) U) := by
  classical
  intro D c T window read ν hConserve
  let keep : Fin 1 ≃ Σ _ : Fin 1, Fin 1 :=
    ⟨fun l => ⟨0,l⟩, fun p => p.2, fun _ => rfl, by
      rintro ⟨k,l⟩
      rw [Fin.eq_zero k]⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  let X := (Fin f ⊕ Fin 1) → ℝ × ℝ
  let v (y : X) (l : Fin f) := nativeOrdinaryOccurrenceJet c L T a (β l)
    ((dirs l).map ![(1,0),(0,1)]) (y (.inl l))
  let μ := referenceUV_restoreCoefficient T U
  let F (y : X) := nativeOrdinaryLabelledRetainedRead c L T a read β
    (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) *
    ∏ l : Fin 1, (finiteWindowTransferCharacter T (y (.inr l)) n)⁻¹
  have hRead := selectedNativeTransferSubset_coord_eq_integral P i g j hz hL
    (fun _ => hf) K (fun _ => dirs) (fun _ l => hDirs l) keep (fun _ => n)
    (fun _ => U) u hConserve
  dsimp only at hRead
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at hRead
  have hFull := K.slots_eq_univ_of_pairs_eq_zero hK
  have hPoint (y : Fin 1 → X) : phiEmbed (gaussianCovarianceJointCumulant C
      (fun k : Fin 1 => ExteriorAlgebra.ιMulti ℂ f (fun l => if l ∈ K.slots k then
        (0, phiGen (v (y k) l)) else
        (nativeOrdinaryFastJet c L T a (β l) ((dirs l).map ![(1,0),(0,1)]) (y k (.inl l)), 0)))) =
      ExteriorAlgebra.ιMulti ℂ f (v (y 0)) := by
    have hSlow : (fun k : Fin 1 => ExteriorAlgebra.ιMulti ℂ f (fun l => if l ∈ K.slots k then
        (0, phiGen (v (y k) l)) else
        (nativeOrdinaryFastJet c L T a (β l) ((dirs l).map ![(1,0),(0,1)]) (y k (.inl l)), 0))) =
        fun _ => ExteriorAlgebra.ιMulti ℂ f (fun l => (0, phiGen (v (y 0) l))) := by
      funext k
      rw [Fin.eq_zero k]
      simp only [hFull 0, Finset.mem_univ, ite_true]
    rw [hSlow, gaussianCovarianceJointCumulant_slowWord]
    simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext l
    exact labelled_phiEmbedGen_occurrenceJet c L T a (β l) ((dirs l).map ![(1,0),(0,1)]) _
  have hTest (y : Fin 1 → X) :
      (∏ l : Fin 1, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) n)⁻¹) *
        read (ExteriorAlgebra.ιMulti ℂ f (v (y 0))) = F (y 0) := by
    change _ = read (ExteriorAlgebra.ιMulti ℂ f (v (y 0))) *
      ∏ l : Fin 1, (finiteWindowTransferCharacter T (y 0 (.inr l)) n)⁻¹
    exact mul_comm _ _
  obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c L T a u β
    (fun l => (dirs l).map ![(1,0),(0,1)]) (fun _ : Fin 1 => n)
  let : IsFiniteMeasure μ.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
  have hPair := referenceUV_coefficientProduct_pair (fun _ : Fin 1 => μ) (fun _ => F)
    (fun _ => Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB))
  simp only [Fin.prod_univ_one] at hPair
  change read (finiteWindowTransferWord window K.colors (K.directions (fun _ => dirs)) (fun _ => n) ν) =
      _ at hRead
  have hIncoming : read (finiteWindowTransferWord window β dirs (fun _ => n) U) =
      ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
    finiteWindowTransferWord_coord window β dirs (fun _ => n) U u
  refine hRead.trans ((Eq.trans ?_ hPair).trans hIncoming.symm)
  congr 1
  funext y
  change (∏ l : Fin 1, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) n)⁻¹) * read (phiEmbed
          (gaussianCovarianceJointCumulant C _)) = F (y 0)
  rw [hPoint]
  exact hTest y

/-- The uncontracted subset of the actual unary root tuple reproduces
its incoming moving word before the field divisor is applied. -/
theorem selectedNativeTransferFullRootSubset_coord_eq_input
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (p : NativePositionShellTuple I 1 0) [∀ k, IsFiniteMeasure (U _ (p k)).variation]
    (hDirs : ∀ k l, (labels.directions _ (p k) l).length ≤ 2)
    (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) (hK : K.pairs = 0)
    (n : ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let window : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let dirs k := labels.directions _ (p k)
    let β k := labels.colors _ (p k)
    let Z k := U _ (p k)
    let ν := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
      Z (fun _ => 1) 1
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    read (finiteWindowTransferWord window K.colors (K.directions dirs) (fun _ => n) ν) =
      read (finiteWindowTransferWord window (β 0) (dirs 0) (fun _ => n) (Z 0)) := by
  classical
  intro D c T window read dirs β Z ν hConserve
  let keep : Fin 1 ≃ Σ k : Fin 1, Fin (nativePositionTupleSector 1 k).val :=
    Equiv.ofBijective _ (nativePositionTupleSource_bijective 1 0)
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  let f k := labels.degree _ (p k)
  let X (k : Fin 1) := (Fin (f k) ⊕ Fin (nativePositionTupleSector 1 k).val) → ℝ × ℝ
  let v (k : Fin 1) (y : X k) (l : Fin (f k)) := nativeOrdinaryOccurrenceJet c L T a (β k l)
    ((dirs k l).map ![(1,0),(0,1)]) (y (.inl l))
  let μ (k : Fin 1) := referenceUV_restoreCoefficient T (Z k)
  let F (k : Fin 1) (y : X k) := nativeOrdinaryLabelledRetainedRead c L T a read (β k)
    (fun l => ((dirs k) l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) *
    ∏ l : Fin (nativePositionTupleSector 1 k).val, (finiteWindowTransferCharacter T (y (.inr l)) n)⁻¹
  have hRead := selectedNativeTransferSubset_coord_eq_integral P i g j hz hL
    (fun k => labels.even _ (p k)) K dirs hDirs keep (fun _ => n) Z u hConserve
  dsimp only at hRead
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at hRead
  have hFull := K.slots_eq_univ_of_pairs_eq_zero hK
  have hPoint (y : ∀ k, X k) : phiEmbed (gaussianCovarianceJointCumulant C
      (fun k : Fin 1 => ExteriorAlgebra.ιMulti ℂ (f k) (fun l => if l ∈ K.slots k then
        (0, phiGen (v k (y k) l)) else
        (nativeOrdinaryFastJet c L T a (β k l) ((dirs k l).map ![(1,0),(0,1)]) (y k (.inl l)), 0)))) =
      ExteriorAlgebra.ιMulti ℂ (f 0) (v 0 (y 0)) := by
    have hSlow : (fun k : Fin 1 => ExteriorAlgebra.ιMulti ℂ (f k) (fun l => if l ∈ K.slots k then
        (0, phiGen (v k (y k) l)) else
        (nativeOrdinaryFastJet c L T a (β k l) ((dirs k l).map ![(1,0),(0,1)]) (y k (.inl l)), 0))) =
        fun _ => ExteriorAlgebra.ιMulti ℂ (f 0) (fun l => (0, phiGen (v 0 (y 0) l))) := by
      funext k
      rw [Fin.eq_zero k]
      simp only [hFull 0, Finset.mem_univ, ite_true]
    rw [hSlow, gaussianCovarianceJointCumulant_slowWord]
    simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext l
    exact labelled_phiEmbedGen_occurrenceJet c L T a (β 0 l) ((dirs 0 l).map ![(1,0),(0,1)]) _
  have hTest (y : ∀ k, X k) :
      (∏ l : Fin 1, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) n)⁻¹) *
        read (ExteriorAlgebra.ιMulti ℂ (f 0) (v 0 (y 0))) = F 0 (y 0) := by
    change _ = read (ExteriorAlgebra.ιMulti ℂ (f 0) (v 0 (y 0))) *
      ∏ l : Fin 1, (finiteWindowTransferCharacter T (y 0 (.inr l)) n)⁻¹
    exact mul_comm _ _
  have hIntegrable (k : Fin 1) : Integrable (F k) (μ k).variation := by
    rw [Fin.eq_zero k]
    obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c L T a u (β 0)
      (fun l => ((dirs 0) l).map ![(1,0),(0,1)]) (fun _ : Fin 1 => n)
    let : IsFiniteMeasure (μ 0).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (Z 0))
    exact Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)
  let finiteMu (k : Fin 1) : IsFiniteMeasure (μ k).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (Z k))
  have hPair := referenceUV_coefficientProduct_pair μ F hIntegrable
  simp only [Fin.prod_univ_one] at hPair
  change read (finiteWindowTransferWord window K.colors (K.directions dirs) (fun _ => n) ν) =
      _ at hRead
  have hIncoming : read (finiteWindowTransferWord window (β 0) (dirs 0) (fun _ => n) (Z 0)) =
      ∫ᵛ y, F 0 y ∂[ContinuousLinearMap.mul ℝ ℂ; μ 0] :=
    finiteWindowTransferWord_coord window (β 0) (dirs 0) (fun _ => n) (Z 0) u
  refine hRead.trans ((Eq.trans ?_ hPair).trans hIncoming.symm)
  congr 1
  funext y
  rw [hPoint, Fin.prod_univ_one]
  simpa only [Fin.prod_univ_one] using hTest y

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
