-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteSubsetReadout
public import TiltedIsing.Impl.RG.WardPositiveRetainedCumulant
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The positive-degree absolute rows of a connected tuple reconstruct
its signed cumulant on every nonempty outgoing coordinate. The ordinary
children carry Haar measure and the incoming root never acquires a
common translation. -/
theorem wardAbsoluteTuple_coord_eq_cumulant
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (inputScale : Fin (r+1) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u ≠ ∅) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let V l := if l = 0 then U l else referenceUV_restoreCoefficient T (U l)
    let X l := rootedJetWord D L (β l) (dirs l) (V l)
    let row (K : NativePositionRetainedSubset f β) :=
      K.coefficient (wardAbsoluteShellGeometry D g j L) 0 dirs keep U inputScale 1
    (∑ K : NativePositionRetainedSubset f β,
      (basis _).coord u (rootedJetWord D L K.colors (K.directions dirs) (row K))) =
      ((r.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)) *
        (basis _).coord u (phiEmbed
          (gaussianCovarianceJointCumulant C (fun l => splitAlg (substitute (X l))))) := by
  classical
  intro c T C V X row
  let read := (basis _).coord u
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let dir (l : Fin (r+1)) (k : Fin (f l)) := (dirs l k).map E
  let Y := ∀ l, Slots (f l) (src l)
  let J := NativePositionRetainedSubset f β
  let ν := referenceUV_coefficientProduct V
  let V₀ (y : Y) l k := nativeOrdinaryOccurrenceJet c L T a (β l k) (dir l k) (y l (.inl k))
  let P (y : Y) l := ExteriorAlgebra.ιMulti ℂ (f l) (V₀ y l)
  let Z (K : J) (y : Y) l := ExteriorAlgebra.ιMulti ℂ (f l) (fun k =>
    if k ∈ K.slots l then (0, phiGen (V₀ y l k)) else
      (nativeOrdinaryFastJet c L T a (β l k) (dir l k) (y l (.inl k)), 0))
  let F (K : J) (y : Y) := read (phiEmbed (gaussianCovarianceJointCumulant C (Z K y)))
  haveI (l : Fin (r+1)) : IsFiniteMeasure (V l).variation := by
    by_cases hl : l = 0
    · simpa only [V, hl, ite_true] using (inferInstance : IsFiniteMeasure (U l).variation)
    · simpa only [V, hl, ite_false] using
        isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U l))
  haveI : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite V
  have hInt (K : J) : ν.Integrable (F K) := by
    let A := K.occurrences
    let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u₀ := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0,K.degree_pos⟩
    let test (x : Slots K.degree m) := nativeOrdinaryLabelledRetainedRead c L T a read K.colors
      (fun l => ((K.directions dirs) l).map E) (x ∘ Sum.inl)
    let word (H : Hist) := wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick
      χ ψ dirs keep test
    have hPoint (y : Y) : F K y = ∑ H : Hist, word H y :=
      wardAbsoluteSubset_point_cumulant_eq D g j L hf K dirs keep u y
    rw [show F K = fun y => ∑ H : Hist, word H y from funext hPoint]
    refine VectorMeasure.Integrable.fun_finsetSum _ fun H _ => ?_
    obtain ⟨hmeas, B, hb⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read
      K.colors (fun l => ((K.directions dirs) l).map E)
    have hM : Measurable test :=
      hmeas.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin K.degree ⊕ Fin m))
    obtain ⟨hm, K, hK⟩ := wardAbsoluteHistoryWordTest_measurable_bounded D g j L hL A e u₀
      K.pick χ ψ dirs keep anchor H test hM B (fun y => hb (y ∘ Sum.inl))
    exact Integrable.of_bound hm.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  let factor : ℂ := (r.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)
  have hRow (K : J) : read (rootedJetWord D L K.colors (K.directions dirs) (row K)) =
      factor * ∫ᵛ y, F K y ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
    wardAbsoluteSubset_coord_eq_cumulant D g j hL hf K dirs keep U inputScale u
  have hC := rootedJetWord_cumulant_eq_integral D L β dirs V C read
  have hPoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant C (fun l =>
      splitAlg (substitute (P y l))))) = ∑ K : J, F K y := by
    refine (wardPositiveCumulant_eq_sum_retainedSubsets D g j L hf β dirs y u hu).trans ?_
    refine Finset.sum_congr (Finset.ext fun K => ?_) fun K _ => rfl
    simp only [Finset.mem_univ]
  change (∑ K : J, read (rootedJetWord D L K.colors (K.directions dirs) (row K))) =
    factor * read (phiEmbed (gaussianCovarianceJointCumulant C (fun l => splitAlg (substitute (X l)))))
  calc
    _ = factor * ∑ K : J, ∫ᵛ y, F K y ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun K _ => hRow K)
    _ = factor * ∫ᵛ y, (∑ K : J, F K y) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
      congrArg (factor * ·) (VectorMeasure.integral_finsetSum Finset.univ (fun K _ => hInt K)).symm
    _ = _ := by
      refine congrArg (factor * ·) (?_ : _ = _)
      exact (congrArg (fun F : Y → ℂ =>
        ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ν])
        (funext fun y => (hPoint y).symm)).trans hC.symm

end TiltedIsing.Impl.RG.Weak51.WardMerger
