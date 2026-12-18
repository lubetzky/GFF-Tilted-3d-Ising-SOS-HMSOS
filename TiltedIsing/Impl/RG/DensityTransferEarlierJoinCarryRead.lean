-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinStepRead
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
public import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries

/-! # The native carry and proper unary branches of a two-source transfer -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private def unaryTwoSourceSlots : Fin 2 ≃ Σ _ : Fin 1, Fin 2 :=
  ⟨fun l => ⟨0,l⟩, Sigma.snd, fun _ => rfl, by
    rintro ⟨k,l⟩
    rw [Fin.eq_zero k]⟩

/-- With no contractions, the fully retained unary coefficient reads
as the incoming moving word itself. This identifies the carry term to
remove from the full unary cumulant before counting proper Wick rows. -/
private theorem twoSourceTransferFullSubset_coord_eq_input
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
    (U : VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (q : Fin 2 → ℤ × ℤ) (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let window : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let ν := K.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
      (fun l => (⟨0,l⟩ : Σ _ : Fin 1, Fin 2)) (fun _ => U) (fun _ => 1) 1
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    read (finiteWindowTransferWord window K.colors (K.directions (fun _ => dirs)) q ν) =
      read (finiteWindowTransferWord window β dirs q U) := by
  classical
  intro D c T window read ν hConserve
  let keep := unaryTwoSourceSlots
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  let X := (Fin f ⊕ Fin 2) → ℝ × ℝ
  let v (y : X) (l : Fin f) := nativeOrdinaryOccurrenceJet c L T a (β l)
    ((dirs l).map ![(1,0),(0,1)]) (y (.inl l))
  let μ := referenceUV_restoreCoefficient T U
  let F (y : X) := nativeOrdinaryLabelledRetainedRead c L T a read β
    (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) *
    ∏ l : Fin 2, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
  have hRead := selectedNativeTransferSubset_coord_eq_integral P i g j hz hL
    (fun _ => hf) K (fun _ => dirs) (fun _ l => hDirs l) keep q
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
      (∏ l : Fin 2, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) (q l))⁻¹) *
        read (ExteriorAlgebra.ιMulti ℂ f (v (y 0))) = F (y 0) := by
    change _ = read (ExteriorAlgebra.ιMulti ℂ f (v (y 0))) *
      ∏ l : Fin 2, (finiteWindowTransferCharacter T (y 0 (.inr l)) (q l))⁻¹
    exact mul_comm _ _
  obtain ⟨hF, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c L T a u β
    (fun l => (dirs l).map ![(1,0),(0,1)]) q
  let : IsFiniteMeasure μ.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
  have hPair := referenceUV_coefficientProduct_pair (fun _ : Fin 1 => μ) (fun _ => F)
    (fun _ => Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB))
  simp only [Fin.prod_univ_one] at hPair
  change read (finiteWindowTransferWord window K.colors (K.directions (fun _ => dirs)) q ν) =
      _ at hRead
  have hIncoming : read (finiteWindowTransferWord window β dirs q U) =
      ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
    finiteWindowTransferWord_coord window β dirs q U u
  refine hRead.trans ((Eq.trans ?_ hPair).trans hIncoming.symm)
  congr 1
  funext y
  change (∏ l : Fin 2, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) (q l))⁻¹) * read (phiEmbed
          (gaussianCovarianceJointCumulant C _)) = F (y 0)
  rw [hPoint]
  exact hTest y

/-- At order zero, the signed read is the actual field-divided carry
plus the proper unary subset reads in the next-scale mass estimate. -/
theorem selectedNativeTwoSourceUnaryTransfer_coord_eq_carry_add_proper
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {f : ℕ} (hf : Even f) (hPos : 0 < f) (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (Fin 2)) (hDirs : ∀ l, (dirs l).length ≤ 2)
    (U : VM f 2) [IsFiniteMeasure U.variation] (q : Fin 2 → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (hu : u.Nonempty) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let w : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let d := (nativeDivisor D g j)⁻¹
    let V := d^(f/2) • U
    let R (K : NativePositionProperUnarySubset β) :=
      finiteWindowTransferWord w K.val.colors (K.val.directions (fun _ => dirs)) q
        (K.val.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
          (fun l => (⟨0,l⟩ : Σ _ : Fin 1, Fin 2)) (fun _ => V) (fun _ => 1) 1)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun _ : Fin 1 => splitAlg (substitute (rescaleEven d (finiteWindowTransferWord w β dirs q U)))))) =
      read (finiteWindowTransferWord w β dirs q V) + ∑ K, read (R K) := by
  classical
  intro D c T w read d V R hCharge
  let A := NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β)
  let W (K : A) := read (finiteWindowTransferWord w K.colors (K.directions (fun _ => dirs)) q
    (K.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
      (fun l => (⟨0,l⟩ : Σ _ : Fin 1, Fin 2)) (fun _ => V) (fun _ => 1) 1))
  have hTuple := selectedNativeTwoSourceTransferTuple_coord_eq_cumulant P i g j hz hL
    (fun _ : Fin 1 => hf) (fun _ => β) (fun _ => dirs) (fun _ l => hDirs l)
    unaryTwoSourceSlots q (fun _ => U) u hu hCharge
  have hAll : (∑ K : A, W K) =
      read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun _ : Fin 1 => splitAlg (substitute (rescaleEven d (finiteWindowTransferWord w β dirs q U)))))) := by
    have hd : (fun k : Fin 1 => if k = 0 then (nativeDivisor D g j)⁻¹ else 1) =
        fun _ => d := by
      funext k
      simp only [Fin.eq_zero k, ite_true, d]
    have hq : (fun k : Fin 1 => fun l => q (unaryTwoSourceSlots.symm ⟨k,l⟩)) = fun _ => q := by
      funext k
      rw [Fin.eq_zero k]
      rfl
    dsimp only at hTuple
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at hTuple
    have hCarryInput (k : Fin 1) : (fun l => q (unaryTwoSourceSlots.symm ⟨k,l⟩)) = q :=
      congrFun hq k
    have hDiv (k : Fin 1) :
        (if k = 0 then (nativeDivisor (packet7C3SelectedChart P i) g j)⁻¹ else 1) = d :=
      congrFun hd k
    simp only [hCarryInput, hDiv] at hTuple
    exact hTuple
  let K₀ : {K : A // ¬ 0 < K.pairs} :=
    ⟨nativePositionFullRetainedSubset (fun _ => hf) (fun _ => hPos) (fun _ => β),
      by rw [nativePositionFullRetainedSubset_pairs]; exact lt_irrefl 0⟩
  have hCarry : (∑ K : {K : A // ¬ 0 < K.pairs}, W K.val) =
      read (finiteWindowTransferWord w β dirs q V) := by
    rw [Fintype.sum_eq_single K₀]
    · exact twoSourceTransferFullSubset_coord_eq_input P i g j hz hL hf β dirs hDirs K₀.val
        (Nat.eq_zero_of_not_pos K₀.property) V q u hCharge
    · intro K hK
      refine absurd (Subtype.ext (NativePositionRetainedSubset.eq_of_slots_eq (funext fun k => ?_))) hK
      exact K.val.slots_eq_univ_of_pairs_eq_zero (Nat.eq_zero_of_not_pos K.property) k
  rw [← hAll, ← Fintype.sum_subtype_add_sum_subtype (fun K : A => 0 < K.pairs) W, hCarry]
  exact add_comm _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
