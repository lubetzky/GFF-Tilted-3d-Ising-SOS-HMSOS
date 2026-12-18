-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import Mathlib.Tactic

/-! # Translation covariance at the compensated native source endpoint -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51 Filter Topology
open scoped ENNReal NNReal

private theorem connectedScalar_translate_of_children
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (t : Pt) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hU : ∀ e, SourceRGRawTranslates p t (U (e.map f)) (U e))
    (e : SourceWord) (he : e ≠ []) :
    connectedScalar g U (e.map f) = connectedScalar g U e := by
  classical
  have he' : e.map f ≠ [] := by cases e <;> simp_all
  unfold connectedScalar
  simp only [he, he', false_and, ite_false, allocate_map]
  refine tsum_congr fun k => tsum_congr fun datum =>
    congrArg (fun z : ℂ => ((k + 1).factorial : ℂ)⁻¹ * z) ?_
  unfold allocate
  refine congrArg (fun z : ℂ => (e.length.factorial : ℂ)⁻¹ * z)
    (Finset.sum_congr rfl fun owner _ => ?_)
  exact congrArg (fun z : ℂ => (∏ i, ((subword e owner i).length.factorial : ℂ)) * z)
    (sourceRGVacuumContraction_translate g t datum (fun i => hU (subword e owner i)))

private theorem coefficientRgSourceTaylorSum_shift
    {E E' : Finset CoefficientRgEdge} (b : E ≃ E') (f : CoefficientRgEdge → CoefficientRgEdge)
    (hb : ∀ i : E, (b i).val = f i.val) (m : ℕ)
    (K L : (Fin m → CoefficientRgEdge) → ℂ) (h : ∀ u, K (f ∘ u) = L u)
    (A : CoefficientRgFiniteSource E) :
    coefficientRgSourceTaylorSum m (fun u => K (Subtype.val ∘ u)) (initialSourceShiftField b A) =
      coefficientRgSourceTaylorSum m (fun u => L (Subtype.val ∘ u)) A := by
  classical
  let B : (Fin m → E) ≃ (Fin m → E') := Equiv.arrowCongr (Equiv.refl _) b
  unfold coefficientRgSourceTaylorSum
  rw [← B.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : Subtype.val ∘ B u = f ∘ (Subtype.val ∘ u) := funext fun i => hb (u i)
  dsimp only
  rw [he, h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change A (b.symm (b (u i))) = A (u i)
  rw [Equiv.symm_apply_apply]

namespace Packet8NativeTrajectoryAt

local instance packetFiveSourceTranslationOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The ordinary and marked children of the compensated UV correction
obey the same Fermi-character translation on every ordered source word. -/
theorem outerSource_translates_of_markedNorm (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (t : Pt) :
    let U : SourceWord → Raw := fun
      | [] => T.outerInput.value
      | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
    let f (e : CoefficientRgEdge) := (e.1 + selectedPatchFourierCoord t, e.2)
    ∀ l, SourceRGRawTranslates T.outer.shell.p t (U (l.map f)) (U l) := by
  intro U f l
  cases l with
  | nil => intro n α z; exact T.outerInput.translate n α z t
  | cons e es =>
    intro n α z
    let l := e :: es
    let G (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :=
      coefficientRgFirstStepSourceField T.bulk T.outer.shell.p A n α (fun j => z j + t)
    have he : (l.map f).get = (f ∘ l.get) ∘ Fin.cast (List.length_map (as := l) f) := by
      funext j
      simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_map]
      rfl
    change coefficientRgSourceTupleReadout G (l.map f).get =
      coefficientRgSourceTupleReadout
        (fun E A => coefficientRgFirstStepSourceField T.bulk T.outer.shell.p (F := E) A n α z)
        l.get * _
    rw [he, sourceTupleReadout_cast G (List.length_map (as := l) f).symm]
    have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
      ext <;> simp [selectedPatchFourierCoord]
    rw [show f ∘ l.get = (fun j => ((l.get j).1 + selectedPatchFourierCoord t, (l.get j).2)) from rfl]
    have h := sourceTupleReadout_translate_signed T.split (T.packetOne.K T.weight)
      T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter
      T.spatialWeight T.fieldWeight σ hσ hMarked T.outer.shell.p n α z l.get
      (selectedPatchFourierCoord t)
    dsimp only at h
    rw [ht] at h
    exact h

/-- The finished UV scalar and every running shell scalar are invariant
under the same permutation of physical source coordinates. -/
private theorem sourceTerms_translate_of_markedNorm (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {E E' : Finset CoefficientRgEdge} (a : HexCoord)
    (hE : E' = E.map (movingSourceEdgeShift a).toEmbedding) (A : CoefficientRgFiniteSource E) :
    let A' := initialSourceShiftField (initialSourceShift a hE) A
    T.uvSource A' = T.uvSource A ∧ ∀ j, T.shellSource j A' = T.shellSource j A := by
  classical
  intro A'
  let t := selectedPatchFourierCoord a
  let f := movingSourceEdgeShift a
  let b := initialSourceShift a hE
  let U : SourceWord → Raw := fun
    | [] => T.outerInput.value
    | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
  have ht : selectedPatchFourierCoord t = a := by ext <;> simp [t, selectedPatchFourierCoord]
  have hU : ∀ e, SourceRGRawTranslates T.outer.shell.p t (U (e.map f)) (U e) := by
    have hf : (f : CoefficientRgEdge → CoefficientRgEdge) =
        (fun e => (e.1 + a, e.2)) := funext (movingSourceEdgeShift_apply a)
    simpa only [ht, hf, U] using T.outerSource_translates_of_markedNorm σ hσ hMarked t
  have hSrc (n : ℕ) (e : Fin n → CoefficientRgEdge) :
      List.ofFn (f ∘ e) = (List.ofFn e).map f := by rw [List.map_ofFn]
  constructor
  · have hUV : coefficientRgFirstStepUltravioletSource T.bulk E' A' =
        coefficientRgFirstStepUltravioletSource T.bulk E A := by
      have h := initialSourceShift_part T.bulk a ∅
        (movingFirstStepBulkKernel_translate T.split (T.packetOne.K T.weight)
          T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter
          a ∅ (by simp [FirstTreePhysicalSupport])) hE A
      have hsign : initialEndpoint_transportSign (firstBulkFieldTranslation a) ∅ = 1 := by
        unfold initialEndpoint_transportSign
        let v : Fin 0 → FieldOccurrence :=
          firstBulkFieldTranslation a ∘ initialEndpoint_supportTuple ∅
        change initialEndpoint_orderingSign v = 1
        obtain ⟨π, hπ⟩ := initialEndpoint_orderingSign_isSign v (fun i => i.elim0)
        rw [hπ, Subsingleton.elim π (1 : Equiv.Perm (Fin 0))]
        simp
      simpa only [coefficientRgFirstStepUltravioletSource, A', Finset.image_empty, hsign, mul_one] using h
    unfold uvSource
    dsimp only
    rw [hUV]
    refine congrArg (_ + ·) (tsum_congr fun m => ?_)
    let K (e : Fin (m + 1) → CoefficientRgEdge) :=
      connectedScalar (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)) U (List.ofFn e)
    change coefficientRgSourceTaylorSum (m + 1) (fun e => K (Subtype.val ∘ e)) A' =
      coefficientRgSourceTaylorSum (m + 1) (fun e => K (Subtype.val ∘ e)) A
    refine coefficientRgSourceTaylorSum_shift b f (fun _ => rfl) (m + 1) K K (fun e => ?_) A
    dsimp only [K]
    rw [hSrc]
    apply connectedScalar_translate_of_children _ U t f hU
    simp
  · have hField : SourceRGRawTranslates T.native.shell.p t (T.sourceField A') (T.sourceField A) := by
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
      refine coefficientRgSourceTaylorSum_shift b f (fun _ => rfl) (m + 1)
        (fun e => T.correctedSource (List.ofFn e) n α (fun i => z i + t))
        (fun e => T.correctedSource (List.ofFn e) n α z * c) (fun e => ?_) A
      rw [hSrc]
      exact physicalNativeUVBulkSource_translate_of_children T.outer U t f hU (List.ofFn e) n α z
    intro j
    exact sourceRGSourceOnlyScaleTerm_translate T.native T.shells T.prescription T.compensated
      T.sourceField T.sourceField t A A' hField j

/-- Each intrinsic Taylor coefficient of the native UV and shell functions
is invariant under a common edge translation. The coordinate permutation
retains repeated occurrences in different derivative slots (Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem sourceTupleReadouts_translate_of_markedNorm (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (m : ℕ) (e : Fin m → CoefficientRgEdge) (a : HexCoord) :
    let e' := fun i => ((e i).1 + a, (e i).2)
    coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e' =
      coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e ∧
    ∀ j, coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e' =
      coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e := by
  classical
  intro e'
  let E := coefficientRgSourceTupleSupport e
  let E' := coefficientRgSourceTupleSupport e'
  have he' : e' = movingSourceEdgeShift a ∘ e := rfl
  have hE : E' = E.map (movingSourceEdgeShift a).toEmbedding := by
    dsimp only [E, E', coefficientRgSourceTupleSupport]
    rw [he', Finset.map_eq_image, Finset.image_image]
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
  have hd (i : Fin m) : L (Pi.single (u i) 1) = Pi.single (b (u i)) 1 := by
    funext j
    change (Pi.single (u i) 1 : CoefficientRgFiniteSource E) (b.symm j) = _
    by_cases hj : j = b (u i)
    · subst j
      simp
    · have hn : b.symm j ≠ u i := fun h => hj (b.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne, hn, hj]
  have hRead (G : (S : Finset CoefficientRgEdge) → CoefficientRgFiniteSource S → ℂ)
      (hG : G E' ∘ L = G E) :
      coefficientRgSourceTupleReadout G e' = coefficientRgSourceTupleReadout G e := by
    have hderiv := L.iteratedFDerivWithin_comp_right (G E') (s := Set.univ)
      uniqueDiffOn_univ (x := 0) (Set.mem_univ _) m
    rw [hG, Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero] at hderiv
    change (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m (G E') 0 (fun i => Pi.single (b (u i)) 1) =
      (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m (G E) 0 (fun i => Pi.single (u i) 1)
    rw [hderiv, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [ContinuousLinearEquiv.coe_coe, hd]
  have h (A : CoefficientRgFiniteSource E) :=
    T.sourceTerms_translate_of_markedNorm σ hσ hMarked a hE A
  exact ⟨hRead (fun E => T.uvSource (E := E)) (funext fun A => (h A).1),
    fun j => hRead (fun E => T.shellSource (E := E) j) (funext fun A => (h A).2 j)⟩

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
