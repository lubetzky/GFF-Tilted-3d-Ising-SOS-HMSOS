-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeCumulant
public import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import Mathlib.Tactic

/-! # Conserving retained subsets at the native receiving covariance -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem nativeTransferSubset_pointwise
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2*L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k))
    {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (keep : Fin m ≃ Σ k, Fin (src k))
    (q : Fin m → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L)))
    (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let phase (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :=
      ∏ l, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2)) (q l))⁻¹
    let V (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) (k : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f k) (fun l => if l ∈ K.slots k then
        (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β k l)
          ((dirs k l).map ![(1,0),(0,1)]) (y k (.inl l))))
        else (nativeOrdinaryFastJet c L T a (β k l) ((dirs k l).map ![(1,0),(0,1)])
          (y k (.inl l)), 0))
    let A := K.occurrences
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
    let v := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
    let F (x : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a read K.colors
        (fun l => ((K.directions dirs) l).map ![(1,0),(0,1)]) (x ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (q l))⁻¹
    let Hs := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let Hword (H : Hs) := nativeMixedLabelledRestoredWordTest D g j L A e v H.1.val H.2.val
      K.pick χ ψ dirs keep anchor F
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    phase y * read (phiEmbed (gaussianCovarianceJointCumulant cov (V y))) =
      ∑ H : Hs, Hword H y := by
  classical
  intro c T a read cov phase V A χ ψ anchor e v F Hs Hword hConserve
  let k := Classical.choice (centeredProjected_placement_exists K.slots)
  let y₀ (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  have hW := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs K.slots
    k.val k.property.1 k.property.2 K.balanced y₀
  dsimp only at hW
  rw [show gaussianCovarianceJointCumulant cov (V y) = _ from hW, map_smul, map_smul,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  let pos (l : Fin K.degree) := K.pick (.inr (.inr l))
  let out : (Fin K.degree ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun l => y (pos l).1 (.inl (pos l).2))
      (fun l => y (keep l).1 (.inr (keep l).2))
  have hWrap := finiteWindowTransferTest_wrapReanchor c L T a u K.colors
    (fun l => ((K.directions dirs) l).map ![(1,0),(0,1)]) q out anchor hConserve
  change referenceUV_liftSign (referenceUV_wrapImages T anchor out) *
    F (referenceUV_wrapReanchor T anchor out) = F out at hWrap
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
  let G (l : Fin K.degree) := nativeOrdinaryOccurrenceJet c L T a (K.colors l)
    (((K.directions dirs) l).map ![(1,0),(0,1)]) (out (.inl l))
  have hG : phiEmbedGen ∘ (fun l => phiGen (G l)) = G :=
    funext fun l => labelled_phiEmbedGen_occurrenceJet c L T a (K.colors l)
      (((K.directions dirs) l).map ![(1,0),(0,1)]) (out (.inl l))
  change phase y * (_ * read (ExteriorAlgebra.ιMulti ℂ K.degree
    (phiEmbedGen ∘ fun l => phiGen (G l)))) = Hword H y
  rw [hG]
  unfold Hword nativeMixedLabelledRestoredWordTest
  change phase y * (_ * read (ExteriorAlgebra.ιMulti ℂ K.degree G)) =
    (referenceUV_liftSign (referenceUV_wrapImages T anchor out) *
      F (referenceUV_wrapReanchor T anchor out)) * _
  rw [hWrap]
  change _ = (read (ExteriorAlgebra.ιMulti ℂ K.degree G) * phase y) * _
  ac_rfl

/-- A balanced native subset has its signed cumulant read at the moving
transfer. The one restored area cancels the relative test's area
normalization at the actual complex covariance. -/
theorem selectedNativeTransferSubset_coord_eq_integral
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k))
    {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hDirs : ∀ k l, (dirs k l).length ≤ 2)
    (keep : Fin m ≃ Σ k, Fin (src k)) (q : Fin m → ℤ × ℤ)
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let window : Window := ⟨D, L, hL, 0⟩
    let read := (basis _).coord u
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let ν := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => 1) 1
    let μ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    let phase (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :=
      ∏ l, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2)) (q l))⁻¹
    let V (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) (k : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f k) (fun l => if l ∈ K.slots k then
        (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β k l)
          ((dirs k l).map ![(1,0),(0,1)]) (y k (.inl l))))
        else (nativeOrdinaryFastJet c L T a (β k l) ((dirs k l).map ![(1,0),(0,1)])
          (y k (.inl l)), 0))
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    read (finiteWindowTransferWord window K.colors (K.directions dirs) q ν) =
      (r.factorial : ℂ)⁻¹ * ∫ᵛ y, phase y * read
        (phiEmbed (gaussianCovarianceJointCumulant cov (V y)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro D c T a window read cov ν μ phase V hConserve
  let A := K.occurrences
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
  let v := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
  let test (n : ℕ) (γ : Fin n → Bool × Bool) (ds : Fin n → List (Fin 2))
      (x : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c L T a read γ
      (fun l => (ds l).map ![(1,0),(0,1)]) (x ∘ Sum.inl) *
      ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (q l))⁻¹
  let F := test K.degree K.colors (K.directions dirs)
  let Hs := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let Hword (H : Hs) := nativeMixedLabelledRestoredWordTest D g j L A e v H.1.val H.2.val
    K.pick χ ψ dirs keep anchor F
  obtain ⟨hF, M, hM⟩ := finiteWindowTransferTest_measurable_bounded c L T a u K.colors
    (fun l => ((K.directions dirs) l).map ![(1,0),(0,1)]) q
  obtain ⟨_, κ₀, _, hκ₀, hMass⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  let : IsFiniteMeasure ν.variation :=
    ((hMass i g j hz hL 0 le_rfl hκ₀.le K 0 dirs hDirs hf keep (fun _ => 1) 1).1 U).1
  have hRead : read (finiteWindowTransferWord window K.colors (K.directions dirs) q ν) =
      (T : ℂ)^2 * ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
    finiteWindowTransferWord_coord_eq_area_mul_pinned window K.colors (K.directions dirs) q ν u hConserve
  have hPair := selectedPositionTorusRetainedSubset_pair_eq_nativeSubsetPair
    P i g j hz hL K 0 dirs hDirs hf (fun l => keep l) (fun _ => 1) 1 U test hF M hM
  have hHistory := nativePositionTorusSubsetPair_eq_historySum D g j L K 0 dirs
    (fun l => keep l) U test
  dsimp only at hPair hHistory
  rw [hHistory] at hPair
  simp only [one_mul, one_pow, Finset.prod_const_one, mul_one] at hPair
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
    (r.factorial : ℂ)⁻¹ * ∑ H : Hs, ((T : ℂ)^2)⁻¹ *
      ∫ᵛ y, Hword H y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] at hPair
  have hTest (y) : phase y * read (phiEmbed (gaussianCovarianceJointCumulant cov (V y))) =
      ∑ H : Hs, Hword H y :=
    nativeTransferSubset_pointwise D g j L hf K dirs keep q u y hConserve
  have hInt (H : Hs) : μ.Integrable (Hword H) := by
    obtain ⟨hm, C, hC⟩ := mixedRestoredWordTest_measurable_bounded D g j L hL A e v
      H.1.val H.1.property H.2.val K.pick χ ψ dirs keep anchor F hF M hM
    have finiteRestored (k : Fin (r+1)) :
        IsFiniteMeasure (referenceUV_restoreCoefficient T (U k)).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U k))
    let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
    exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hT : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (mul_pos (packet7InitialRadius_half_pos D) hL).ne')
  rw [hRead, hPair]
  simp_rw [hTest]
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hInt H), ← Finset.mul_sum]
  rw [← mul_assoc ((T : ℂ)^2), mul_comm ((T : ℂ)^2) ((r.factorial : ℂ)⁻¹),
    mul_assoc ((r.factorial : ℂ)⁻¹), ← mul_assoc ((T : ℂ)^2) (((T : ℂ)^2)⁻¹),
    mul_inv_cancel₀ hT, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
