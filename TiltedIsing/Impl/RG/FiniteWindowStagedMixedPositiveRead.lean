-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedRetainedRead
public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedSubsetRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferTupleRead

/-! # Positive balanced histories of a mixed cumulant -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem stagedCumulantTest_mixed_cons_eq_validSubsetIntegrals
    (w : Window) (g : ℝ) (j : ℕ) {r : ℕ}
    (t₀ : StagedTerm w) (ts : Fin r → StagedTerm w)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let tt : Fin (r+1) → StagedTerm w := Fin.cons t₀ ts
    let f (i : Fin (r+1)) := (tt i).f
    let β (i : Fin (r+1)) := (tt i).β
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let Valid := {S : ∀ i, Finset (Fin (f i)) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
    let Y := ∀ i, Pos (f i) 0
    let P (S : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        if l ∈ S i then (0, phiGen (stagedJet w (β i l) ((tt i).rdirs l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c w.L T (stagedFieldUnit w) (β i l) ((tt i).rdirs l)
          (y i (.inl l)), 0))
    let read := (((r+1).factorial : ℂ)⁻¹) • (basis _).coord u
    stagedCumulantTest w g j u (r+1) (Fin.cons t₀.value (fun i => (ts i).ordinaryValue)) =
      (∏ i, (tt i).coeff) * ∑ S : Valid, ∫ᵛ y,
        read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedStepCov w g j))
          (P S.val y))) ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ ts)] := by
  classical
  intro tt f β c T Valid Y P read
  let dirs (i : Fin (r+1)) := (tt i).dirs
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let μ := referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ ts)
  let term (S : ∀ i, Finset (Fin (f i))) := ∫ᵛ y,
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedStepCov w g j))
      (P S y))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  let Good (S : ∀ i, Finset (Fin (f i))) :=
    0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S
  have hZero (S : {S // ¬ Good S}) : term S.val = 0 := by
    have h (y : Y) : (basis _).coord u
        (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedStepCov w g j))
          (P S.val y))) = 0 :=
      transferTuple_discardedSubset_coord_zero w g j (fun i => (tt i).even_f) β dirs
        S.val S.property y u hu
    simp only [term, read, LinearMap.smul_apply, h, smul_zero, VectorMeasure.integral_zero]
  have h := stagedCumulantTest_mixed_cons_eq_subsetIntegrals w g j t₀ ts u
  dsimp only at h
  change _ = (∏ i, (tt i).coeff) * ∑ S, term S at h
  rw [h, ← Fintype.sum_subtype_add_sum_subtype Good term,
    Finset.sum_eq_zero (fun S _ => hZero S), add_zero]

/-- The mixed cumulant tested at a nonempty exterior coordinate is the sum
of its positive balanced root-frame histories with the logarithmic factorial. -/
theorem stagedCumulantTest_mixed_cons_eq_positiveHistories
    (w : Window) (g : ℝ) (j : ℕ) {r : ℕ}
    (t₀ : StagedTerm w) (ts : Fin r → StagedTerm w)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let tt : Fin (r+1) → StagedTerm w := Fin.cons t₀ ts
    let f (i : Fin (r+1)) := (tt i).f
    let β (i : Fin (r+1)) := (tt i).β
    let dirs (i : Fin (r+1)) := (tt i).dirs
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := stagedRootFrameGeometry (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L)
    let Valid := {S : ∀ i, Finset (Fin (f i)) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
    let K (S : Valid) := nativePositionRetainedSubsetOfSlots (fun i => (tt i).even_f) β S
    stagedCumulantTest w g j u (r+1) (Fin.cons t₀.value (fun i => (ts i).ordinaryValue)) =
      (∏ i, (tt i).coeff) * ∑ S : Valid, ∑ H : JetKernelOneStepWickHistories (K S).occurrences.blackVertex
          (K S).occurrences.whiteVertex,
          ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c w.L T (stagedFieldUnit w) (((r+1).factorial : ℂ)⁻¹ • (basis _).coord u)
            (K S).colors (fun l => ((K S).directions dirs l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
            ∂[ContinuousLinearMap.mul ℝ ℂ; nativePositionPlacedHistoryRow G (K S).occurrences
              (K S).pick H 0 (fun l => (β ((K S).pick (.inl l)).1 ((K S).pick (.inl l)).2).1)
              (fun l => (β ((K S).pick (.inr (.inl l))).1 ((K S).pick (.inr (.inl l))).2).1)
              dirs Fin.elim0 (.inl ⟨0, (K S).degree_pos⟩) (fun i => (tt i).kernel) 1] := by
  classical
  intro tt f β dirs c T G Valid K
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let Y := ∀ i, Pos (f i) 0
  let μ := referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ ts)
  let P (S : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin (r+1)) :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ S i then (0, phiGen (stagedJet w (β i l) ((tt i).rdirs l) (y i (.inl l))))
      else (nativeOrdinaryFastJet c w.L T (stagedFieldUnit w) (β i l) ((tt i).rdirs l)
        (y i (.inl l)), 0))
  let read := (((r+1).factorial : ℂ)⁻¹) • (basis _).coord u
  let term (S : ∀ i, Finset (Fin (f i))) := ∫ᵛ y,
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedStepCov w g j))
      (P S y))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have h := stagedCumulantTest_mixed_cons_eq_validSubsetIntegrals w g j t₀ ts u hu
  change _ = (∏ i, (tt i).coeff) * ∑ S : Valid, term S.val at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  let p := Classical.choice (centeredProjected_placement_exists S.val)
  have hCut := stagedMixedRetainedSubset_coord_eq_historySum w g j t₀ ts read S.val p.val
    p.property.1 p.property.2 S.property.2 (.inl ⟨0, (K S).degree_pos⟩)
  exact hCut


end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
