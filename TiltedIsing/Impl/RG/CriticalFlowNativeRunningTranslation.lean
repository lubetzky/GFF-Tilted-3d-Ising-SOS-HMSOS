-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllocations
public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceTranslation
import all TiltedIsing.Impl.RG.CriticalFlowNativeSourceTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Tactic

/-! # Translation of the fully sourced native shell input -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The native field input has the same Fermi character when both the
sources and the fermion word are translated. The claim is on the full
function of the source vector at every shell (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceInput_translates_of_markedNorm
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {E E' : Finset CoefficientRgEdge} (a : HexCoord)
    (b : E ≃ E') (hB : ∀ i : E, (b i).val = movingSourceEdgeShift a i.val)
    (A : CoefficientRgFiniteSource E) (j : ℕ) :
    let t := selectedPatchFourierCoord a
    let A' : CoefficientRgFiniteSource E' := fun i => A (b.symm i)
    SourceRGRawTranslates T.native.shell.p t (T.runningSourceInput j E' A')
      (T.runningSourceInput j E A) := by
  classical
  intro t A'
  let f := movingSourceEdgeShift a
  have ht : selectedPatchFourierCoord t = a := by ext <;> simp [t, selectedPatchFourierCoord]
  have hf : (f : CoefficientRgEdge → CoefficientRgEdge) = fun e => (e.1 + a, e.2) :=
    funext (movingSourceEdgeShift_apply a)
  letI fieldOrder : LinearOrder FieldOccurrence := physicalT2FieldOrder
  have hInit : SourceRGRawTranslates T.native.shell.p t (T.sourceField A') (T.sourceField A) := by
    intro n α z
    let c := renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p α) t
    change (∑' m, coefficientRgSourceTaylorSum (m + 1)
      (fun e => T.correctedSource (List.ofFn (Subtype.val ∘ e)) n α (fun i => z i + t)) A') =
      (∑' m, coefficientRgSourceTaylorSum (m + 1)
        (fun e => T.correctedSource (List.ofFn (Subtype.val ∘ e)) n α z) A) * c
    rw [← tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [← show coefficientRgSourceTaylorSum (m + 1)
      (fun e => T.correctedSource (List.ofFn (Subtype.val ∘ e)) n α z * c) A =
      coefficientRgSourceTaylorSum (m + 1)
        (fun e => T.correctedSource (List.ofFn (Subtype.val ∘ e)) n α z) A * c by
      unfold coefficientRgSourceTaylorSum
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    refine coefficientRgSourceTaylorSum_shift b f hB (m + 1)
      (fun e => T.correctedSource (List.ofFn e) n α (fun i => z i + t))
      (fun e => T.correctedSource (List.ofFn e) n α z * c) (fun e => ?_) A
    rw [show List.ofFn (f ∘ e) = (List.ofFn e).map f by rw [List.map_ofFn]]
    rw [hf]
    have h := physicalNativeUVBulkSource_translate_of_markedNorm T.split (T.packetOne.K T.weight)
      T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter T.outer
      T.outerInput T.spatialWeight T.fieldWeight σ hσ hMarked (List.ofFn e) t
    have h' : SourceRGRawTranslates T.native.shell.p t
        (T.correctedSource ((List.ofFn e).map fun f => (f.1 + selectedPatchFourierCoord t, f.2)))
        (T.correctedSource (List.ofFn e)) := h
    rw [ht] at h'
    exact h' n α z
  have hRun := sourceRGSourceFieldDifference_translate T.native T.shells
    T.prescription T.compensated T.sourceField T.sourceField t A A' hInit j
  intro n α z
  let O := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
  unfold runningSourceInput sourceRGRawAdd
  rw [O.translate n α z t, hRun n α z, add_mul]

/-- The norm of a native child coefficient is preserved by a
common translation of its fermion word and source tuple. This is the
covariance used to pin each allocated child in the two-source merger. -/
theorem runningSourceTuple_norm_translate_of_markedNorm
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (j : ℕ) {n m : ℕ} (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (e : Fin m → CoefficientRgEdge) (a : HexCoord)
    (hA : ∀ E, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) :
    ‖coefficientRgSourceTupleReadout (fun E A =>
      T.runningSourceInput j E A n α (fun i => z i + selectedPatchFourierCoord a))
        (movingSourceEdgeShift a ∘ e)‖ =
      ‖coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A n α z) e‖ := by
  classical
  let E := coefficientRgSourceTupleSupport e
  let e' := movingSourceEdgeShift a ∘ e
  let E' := coefficientRgSourceTupleSupport e'
  have hE : E' = E.map (movingSourceEdgeShift a).toEmbedding := by
    dsimp only [E, E', e', coefficientRgSourceTupleSupport]
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  let b := initialSourceShift a hE
  let L : CoefficientRgFiniteSource E ≃L[ℂ] CoefficientRgFiniteSource E' :=
    { (initialSourceShiftField b).toLinearMap with
      invFun := initialSourceShiftField b.symm
      left_inv := fun A => funext fun i => congrArg A (b.symm_apply_apply i)
      right_inv := fun A => funext fun i => congrArg A (b.apply_symm_apply i)
      continuous_toFun := (initialSourceShiftField b).continuous
      continuous_invFun := (initialSourceShiftField b.symm).continuous }
  let u (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩
  let G (A : CoefficientRgFiniteSource E) := T.runningSourceInput j E A n α z
  let G' (A : CoefficientRgFiniteSource E') :=
    T.runningSourceInput j E' A n α (fun i => z i + selectedPatchFourierCoord a)
  let c := renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p α) (selectedPatchFourierCoord a)
  have hG : G' ∘ L = fun A => c • G A := by
    funext A
    exact (T.runningSourceInput_translates_of_markedNorm σ hσ hMarked a b (fun _ => rfl) A j n α z).trans
      (mul_comm _ _)
  have hu (i : Fin m) : L (Pi.single (u i) 1) = Pi.single (b (u i)) 1 := by
    funext l
    change (Pi.single (u i) 1 : CoefficientRgFiniteSource E) (b.symm l) = _
    by_cases hl : l = b (u i)
    · subst l
      simp
    · have hn : b.symm l ≠ u i := fun h => hl (b.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne, hn, hl]
  have hD := L.iteratedFDerivWithin_comp_right G' (s := Set.univ)
    uniqueDiffOn_univ (x := 0) (Set.mem_univ _) m
  have hAG : AnalyticAt ℂ G 0 := hA E
  rw [hG, Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero,
    iteratedFDeriv_const_smul_apply' hAG.contDiffAt] at hD
  change ‖(m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m G' 0 (fun i => Pi.single (b (u i)) 1)‖ =
    ‖(m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m G 0 (fun i => Pi.single (u i) 1)‖
  have he := congrArg
    (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin m => CoefficientRgFiniteSource E) ℂ =>
      M (fun i => Pi.single (u i) 1)) hD
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, hu, smul_apply, smul_eq_mul] at he
  rw [← he]
  simp only [norm_mul, c, renormalizedLatticeCharacter_norm, one_mul]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
