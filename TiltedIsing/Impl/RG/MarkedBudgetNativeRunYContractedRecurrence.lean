-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYNativeOrderedRecurrence
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSuccessor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation

/-! # The native signed field on the ordered receiving recursion -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The fixed-word native Taylor recurrence becomes the same normalized
ordered field as physical Y. The unary term uses its unique allocation,
while branching retains the sibling factorial outside the allocation. -/
theorem p8YNativeSignedReadout_succ_eq_orderedField_of_contractedTaylor (j : ℕ)
    {m n : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let E := coefficientRgSourceTupleSupport e
    let v (t : Fin m) : E := ⟨e t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    let l := List.ofFn e
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n a y => T.signedLatticeReadout j n a y l.get
    let ζ := T.prescription.normalization j
    let δ (k : ℕ) (A : CoefficientRgFiniteSource E) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField k A n α x
    let C {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (A : CoefficientRgFiniteSource E) :=
      sourceRGRawColorContraction g (r+1) c (fun _ => T.runningSourceInput j E A) n α x
    (coefficientRgSourceTaylorReadout (δ (j+1)) v =
      ζ⁻¹ ^ (n / 2) * (coefficientRgSourceTaylorReadout (δ j) v +
        (∑' u : JetKernelOneStepCanonicalSelfIndex, coefficientRgSourceTaylorReadout (C u.datum) v) +
        ∑' r, ∑' c : JetKernelOneStepColorDatum (r+2),
          coefficientRgSourceTaylorReadout (fun A => ((r+2).factorial : ℂ)⁻¹ * C c A) v)) →
    (∀ u : JetKernelOneStepCanonicalSelfIndex,
      coefficientRgSourceTaylorReadout (C u.datum) v =
        allocate l V (fun K => sourceRGRawColorContraction g 1 u.datum K n α x)) →
    (∀ (r : ℕ) (c : JetKernelOneStepColorDatum (r+2)),
      coefficientRgSourceTaylorReadout (fun A => ((r+2).factorial : ℂ)⁻¹ * C c A) v =
        ((r+2).factorial : ℂ)⁻¹ *
          allocate l V (fun K => sourceRGRawColorContraction g (r+2) c K n α x)) →
    T.signedLatticeReadout (j+1) n α x e =
      sourceRGRawNormalize ζ (orderedField g V l) n α x := by
  classical
  intro E v l g V ζ δ C hRec hUnary hBranch
  have hl : l.length = m := List.length_ofFn
  have he : l.get = e ∘ Fin.cast hl := funext (List.get_ofFn e)
  have hCarry : coefficientRgSourceTaylorReadout (δ j) v = V l n α x := by
    unfold V
    rw [he, T.signedLatticeReadout_eq_fieldDifference j n α x (hl.symm ▸ hm),
      sourceTupleReadout_cast _ hl.symm]
    rfl
  have hNext : T.signedLatticeReadout (j+1) n α x e =
      coefficientRgSourceTaylorReadout (δ (j+1)) v := by
    rw [T.signedLatticeReadout_eq_fieldDifference (j+1) n α x hm]
    rfl
  have hSelf (u : JetKernelOneStepCanonicalSelfIndex) :
      coefficientRgSourceTaylorReadout (C u.datum) v =
        sourceRGRawColorContraction g 1 u.datum (fun _ => V l) n α x := by
    rw [hUnary u]
    let o : Fin l.length → Fin 1 := fun _ => 0
    have hw (i : Fin 1) : subword l o i = l := subword_fin_one l o i
    have hUnique : (Finset.univ : Finset (Fin l.length → Fin 1)) = {o} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    simp only [allocate, hUnique, Finset.sum_singleton, hw, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_one]
    have hf : (l.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  rw [hNext, hRec, hCarry]
  simp only [hSelf, hBranch, orderedField, sourceRGRawNormalize]

end TiltedIsing.Impl.RG
