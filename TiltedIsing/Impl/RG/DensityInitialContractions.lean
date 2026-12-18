-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialCorrection
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative

/-! # Marked contractions in the initial density -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped NNReal ENNReal

private theorem allocate_singleton_eq_sum_update
    {k : ℕ} (e : CoefficientRgEdge) (U : SourceWord → Raw) (row : (Fin k → Raw) → ℂ) :
    allocate [e] U row = ∑ i : Fin k, row (Function.update (fun _ => U []) i (U [e])) := by
  have hsub (f : Fin 1 → Fin k) (i : Fin k) :
      subword [e] f i = if f 0 = i then [e] else [] := by
    by_cases hi : f 0 = i <;> simp [subword, List.ofFn_succ, hi]
  calc
    allocate [e] U row = ∑ f : Fin 1 → Fin k,
        row (Function.update (fun _ => U []) (f 0) (U [e])) := by
      simp only [allocate, List.length_cons, List.length_nil, Nat.zero_add, Nat.factorial_one,
        Nat.cast_one, inv_one, one_mul]
      apply Finset.sum_congr rfl
      intro f _
      have hprod : (∏ i : Fin k, (((subword [e] f i).length.factorial : ℕ) : ℂ)) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        by_cases hi : f 0 = i <;> simp [hsub, hi]
      rw [hprod, one_mul]
      congr 1
      funext i
      by_cases hi : f 0 = i
      · subst i
        simp [hsub]
      · simp [hsub, hi, Function.update_of_ne (Ne.symm hi)]
    _ = ∑ i : Fin k, row (Function.update (fun _ => U []) i (U [e])) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin k)) _ _ (by intro f; rfl)

/-- With one source, the ordered field correction is the carry plus the
signed contraction with exactly one marked endpoint. -/
theorem orderedField_singleton_eq_carry_add_marked
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : CoefficientRgEdge) :
    orderedField g U [e] = sourceRGRawAdd (U [e]) (sourceRGRawMarkedContraction g (U []) (U [e])) := by
  funext n α x
  simp only [orderedField, sourceRGRawAdd, sourceRGRawMarkedContraction,
    allocate_singleton_eq_sum_update, add_assoc]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG

open Packet3 Lozenge Weak51
open scoped NNReal ENNReal

local instance packet8DensityInitialContractionsFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The initial density reads the signed outer singleton and its contraction
against the actual compensated outer interaction. -/
theorem Packet8NativeTrajectoryAt.density_zero_eq_outerCarry_add_marked_of_markedNorm
    {F : Weak51.Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    (hσ : 0 < σ) (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (r : Fin 3) (ω : Fin 2) :
    let e : CoefficientRgEdge := (0, r)
    let V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => T.bulk S (Finsupp.single e 1)) T.outer.shell.p)
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    T.density 0 r ω =
      sourceRGRawBilinearReadout (sourceRGRawAdd V (sourceRGRawMarkedContraction g T.outerInput.value V))
        ω ω := by
  intro e V g
  rw [T.density_zero_eq_outerSingletonCorrection_of_markedNorm hR hT hσ hMarked,
    physicalNativeUVBulkSource, orderedField_singleton_eq_carry_add_marked]
  rfl

end TiltedIsing.Impl.RG
