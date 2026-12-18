-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse

/-! # Restriction compatibility of the compensated native response -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3

/-- Extending the source by zero preserves each ordered Taylor sum. Tuples
with an entry outside the smaller support have a zero source factor. -/
theorem coefficientRgSourceTaylorSum_extend
    {E G : Finset CoefficientRgEdge} (hEG : E ⊆ G) (m : ℕ)
    (K : (Fin m → CoefficientRgEdge) → ℂ) (A : CoefficientRgFiniteSource E) :
    coefficientRgSourceTaylorSum m (fun e => K (Subtype.val ∘ e))
        (coefficientRgSourceExtend hEG A) =
      coefficientRgSourceTaylorSum m (fun e => K (Subtype.val ∘ e)) A := by
  classical
  let lift (e : Fin m → E) (i : Fin m) : G := ⟨(e i).val, hEG (e i).property⟩
  have hLift : Function.Injective lift := by
    intro e f h
    funext i
    exact Subtype.ext (congrArg (fun t : Fin m → G => (t i).val) h)
  let term (e : Fin m → G) := K (Subtype.val ∘ e) *
    ∏ i, coefficientRgSourceExtend hEG A (e i)
  have hOutside (e : Fin m → G)
      (he : e ∉ Finset.univ.image lift) : term e = 0 := by
    by_contra h
    have hmem (i : Fin m) : (e i).val ∈ E := by
      by_contra hm
      apply h
      dsimp only [term]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coefficientRgSourceExtend, hm]),
        mul_zero]
    apply he
    exact Finset.mem_image.mpr ⟨fun i => ⟨(e i).val, hmem i⟩, Finset.mem_univ _,
      funext fun i => Subtype.ext rfl⟩
  unfold coefficientRgSourceTaylorSum
  change ∑ e, term e = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))
      (fun e _ he => hOutside e he), Finset.sum_image (fun _ _ _ _ h => hLift h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hval : Subtype.val ∘ lift e = Subtype.val ∘ e := rfl
  simp [term, hval, lift, coefficientRgSourceExtend]

namespace Packet8NativeTrajectoryAt

local instance packetFiveRestrictionFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The native UV scalar, including the covariance correction, is unchanged
by extension of the finite edge support by zero. -/
theorem uvSource_extend (T : Packet8NativeTrajectoryAt hb hx w d)
    {E G : Finset CoefficientRgEdge} (hEG : E ⊆ G) (A : CoefficientRgFiniteSource E) :
    T.uvSource (coefficientRgSourceExtend hEG A) = T.uvSource A := by
  let K (m : ℕ) (e : Fin (m + 1) → CoefficientRgEdge) :=
    connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
      (fun | [] => T.outerInput.value
           | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es))
      (List.ofFn e)
  change coefficientRgFirstStepUltravioletSource T.bulk G (coefficientRgSourceExtend hEG A) +
    (∑' m, coefficientRgSourceTaylorSum (m + 1) (fun e => K m (Subtype.val ∘ e))
      (coefficientRgSourceExtend hEG A)) = coefficientRgFirstStepUltravioletSource T.bulk E A +
    (∑' m, coefficientRgSourceTaylorSum (m + 1) (fun e => K m (Subtype.val ∘ e)) A)
  rw [coefficientRgFirstStepUltravioletSource_extend]
  apply congrArg (_ + ·)
  exact tsum_congr fun m => coefficientRgSourceTaylorSum_extend hEG (m + 1) (K m) A

/-- The positive-source field endpoint is independent of the finite choice
of support for the same extended source field. -/
theorem sourceField_extend (T : Packet8NativeTrajectoryAt hb hx w d)
    {E G : Finset CoefficientRgEdge} (hEG : E ⊆ G) (A : CoefficientRgFiniteSource E) :
    T.sourceField (coefficientRgSourceExtend hEG A) = T.sourceField A := by
  funext n α p
  unfold sourceField
  exact tsum_congr fun m => coefficientRgSourceTaylorSum_extend hEG (m + 1)
    (fun e => T.correctedSource (List.ofFn e) n α p) A

/-- At every depth the native source scalar restricts to the same function
on the smaller edge support. -/
theorem shellSource_extend (T : Packet8NativeTrajectoryAt hb hx w d)
    {E G : Finset CoefficientRgEdge} (hEG : E ⊆ G) (A : CoefficientRgFiniteSource E) (j : ℕ) :
    T.shellSource j (coefficientRgSourceExtend hEG A) = T.shellSource j A := by
  unfold shellSource sourceRGSourceOnlyScaleTerm
  rw [sourceRGSourceFieldDifference_comp T.native T.shells T.prescription T.compensated
    _ _ (coefficientRgSourceExtend hEG) (T.sourceField_extend hEG) j A]

/-- The full compensated source series is restriction compatible. -/
theorem sourceLimit_extend (T : Packet8NativeTrajectoryAt hb hx w d)
    {E G : Finset CoefficientRgEdge} (hEG : E ⊆ G) (A : CoefficientRgFiniteSource E) :
    T.sourceLimit (coefficientRgSourceExtend hEG A) = T.sourceLimit A := by
  unfold sourceLimit coefficientRgSourceSeriesLimit
  rw [T.uvSource_extend hEG A]
  exact congrArg (_ + ·) (tsum_congr fun j => T.shellSource_extend hEG A j)

/-- The corrected UV source scalar is based at zero. -/
theorem uvSource_zero (T : Packet8NativeTrajectoryAt hb hx w d)
    (E : Finset CoefficientRgEdge) : T.uvSource (0 : CoefficientRgFiniteSource E) = 0 := by
  unfold uvSource
  rw [coefficientRgFirstStepUltravioletSource_zero]
  rw [zero_add]
  calc
    _ = ∑' _ : ℕ, (0 : ℂ) := tsum_congr fun m =>
      coefficientRgSourceTaylorSum_zero (m + 1) _ (by omega)
    _ = 0 := tsum_zero

/-- The positive-source field endpoint vanishes at zero. -/
theorem sourceField_zero (T : Packet8NativeTrajectoryAt hb hx w d)
    (E : Finset CoefficientRgEdge) : T.sourceField (0 : CoefficientRgFiniteSource E) =
      fun _ _ _ => 0 := by
  funext n α p
  unfold sourceField
  calc
    _ = ∑' _ : ℕ, (0 : ℂ) := tsum_congr fun m =>
      coefficientRgSourceTaylorSum_zero (m + 1) _ (by omega)
    _ = 0 := tsum_zero

/-- Each native shell's source scalar is based at zero. -/
theorem shellSource_zero (T : Packet8NativeTrajectoryAt hb hx w d)
    (E : Finset CoefficientRgEdge) (j : ℕ) :
    T.shellSource j (0 : CoefficientRgFiniteSource E) = 0 :=
  sourceRGSourceOnlyScaleTerm_zero T.native T.shells T.prescription T.compensated
    _ (T.sourceField_zero E) j

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
