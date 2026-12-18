-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialReadout
public import TiltedIsing.Impl.RG.DensityOuterSingleton

/-! # Singleton input for the shell-zero covariance correction -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance packet8DensityInitialCorrectionFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem orderedField_singleton_congr {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U V : SourceWord → Raw)
    (e : CoefficientRgEdge) (hNil : U [] = V []) (hOne : U [e] = V [e]) :
    orderedField g U [e] = orderedField g V [e] := by
  have hAllocate {k : ℕ} (R : (Fin k → Raw) → ℂ) :
      allocate [e] U R = allocate [e] V R := by
    unfold allocate
    congr 1
    apply Finset.sum_congr rfl
    intro owner _
    have hChildren : (fun i => U (subword [e] owner i)) =
        (fun i => V (subword [e] owner i)) := by
      funext i
      by_cases hi : owner 0 = i
      · simpa [subword, List.ofFn_succ, hi] using hOne
      · simpa [subword, List.ofFn_succ, hi] using hNil
    rw [hChildren]
  funext n α x
  simp only [orderedField, hOne, hAllocate]

/-- The corrected singleton uses the compensated outer interaction and
the signed multiplicity-one outer field in every degree. -/
theorem Packet8NativeTrajectoryAt.correctedSource_singleton_eq_outerCorrection_of_markedNorm
    {F : Weak51.Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (e : CoefficientRgEdge) :
    let V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => T.bulk S (Finsupp.single e 1)) T.outer.shell.p)
    let U : SourceWord → Raw := fun word => if word = [] then T.outerInput.value else V
    T.correctedSource [e] = physicalNativeUVBulkSource T.outer U [e] := by
  intro V U
  let U₀ : SourceWord → Raw := fun
    | [] => T.outerInput.value
    | edge :: rest => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (edge, rest)
  have hNil : U₀ [] = U [] := by simp [U₀, U]
  have hOne : U₀ [e] = U [e] := by
    simpa only [U₀, U, List.cons_ne_nil, ite_false, V] using
      firstStepOrderedSourceEndpoint_singleton_eq_of_markedNorm
        T.bulk T.spatialWeight T.fieldWeight σ hσ hMarked T.outer.shell.p e
  let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
  calc
    _ = orderedField g U₀ [e] := rfl
    _ = _ := orderedField_singleton_congr g U₀ U e hNil hOne

/-- At shell zero the corrected bilinear readout uses just the compensated
outer interaction and the signed multiplicity-one outer coefficient.
The one-source word assigns either the empty word or the singleton to
every child of the covariance correction. -/
theorem Packet8NativeTrajectoryAt.density_zero_eq_outerSingletonCorrection_of_markedNorm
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
    let U : SourceWord → Raw := fun word => if word = [] then T.outerInput.value else V
    T.density 0 r ω = sourceRGRawBilinearReadout (physicalNativeUVBulkSource T.outer U [e]) ω ω := by
  intro e V U
  rw [T.density_zero_eq_correctedSource_of_P188 hR hT r ω]
  exact congrArg (fun K => sourceRGRawBilinearReadout K ω ω)
    (T.correctedSource_singleton_eq_outerCorrection_of_markedNorm hσ hMarked e)

end TiltedIsing.Impl.RG
