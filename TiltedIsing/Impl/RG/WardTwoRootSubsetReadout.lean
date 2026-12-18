-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootHistoryReadout
public import TiltedIsing.Impl.RG.WardAbsoluteSubsetReadout
import all TiltedIsing.Impl.Reference.PositionSubsetPairing
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

/-- The positive retained subset coefficient of the mixed insertion,
with two fixed roots and the factorial of the ordinary vertices. -/
@[expose] noncomputable def wardTwoRootSubsetCoefficient
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)] {n m : ℕ} {f src : Fin (n+2) → ℕ}
    {β : ∀ l, Fin (f l) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure (Slots (f l) (src l)) ℂ) (inputScale : Fin (n+2) → ℂ) :
    VectorMeasure (Slots K.degree m) ℂ :=
  let A := K.occurrences
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
  let u₀ := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
  let factor : ℂ := (n.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)
  ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
    factor • wardTwoRootAbsoluteHistoryRow D g j L A e u₀ K.pick χ ψ dirs keep H U

private theorem wardTwoRootSubset_pair_eq_ordinaryRestoredSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {n m : ℕ} {f src : Fin (n+2) → ℕ} (hf : ∀ l, Even (f l))
    {β : ∀ l, Fin (f l) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (inputScale : Fin (n+2) → ℂ)
    (F : Slots K.degree m → ℂ) (hFM : Measurable F) (B : ℝ) (hFB : ∀ x, ‖F x‖ ≤ B)
    (hImage : ∀ x (k : (Fin K.degree ⊕ Fin m) → ℤ × ℤ),
      F (fun l => x l + referenceUV_imageDisplacement ((packet7InitialRadius D/2)*L) (k l)) =
        referenceUV_liftSign k * F x) :
    let T := (packet7InitialRadius D/2)*L
    let A := K.occurrences
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u₀ := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
    let V l := if l.val < 2 then U l else referenceUV_restoreCoefficient T (U l)
    let row := wardTwoRootSubsetCoefficient D g j L K dirs keep U inputScale
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
      ((n.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)) *
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ y, wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick
          χ ψ dirs keep F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] := by
  intro T A χ ψ e u₀ V row
  let ν := referenceUV_coefficientProduct V
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0,K.degree_pos⟩
  let HTest (H : Hist) := wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick
    χ ψ dirs keep F
  have hHist (H : Hist) :
      let νH := wardTwoRootAbsoluteHistoryRow D g j L A e u₀ K.pick χ ψ dirs keep H U
      IsFiniteMeasure νH.variation ∧
        (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; νH]) =
          ∫ᵛ y, HTest H y ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
    exact wardTwoRootAbsoluteHistory_pair_eq D g j L hL A e u₀ K.pick
      χ ψ dirs keep anchor H U F hFM B hFB hImage
  let νH (H : Hist) := wardTwoRootAbsoluteHistoryRow D g j L A e u₀ K.pick χ ψ dirs keep H U
  let factor : ℂ := (n.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)
  have hQ := pair_finite_scaled_sum νH (fun H => (hHist H).1) F hFM B hFB factor
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ H, factor • νH H]) = _
  rw [hQ]
  exact congrArg (factor * ·) (Finset.sum_congr rfl fun H _ => (hHist H).2)

/-- Read a positive subset of the native mixed cumulant on any exterior
coordinate. Both incoming insertions keep their fixed translations. -/
theorem wardTwoRootSubset_coord_eq_cumulant
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {n m : ℕ} {f src : Fin (n+2) → ℕ} (hf : ∀ l, Even (f l))
    {β : ∀ l, Fin (f l) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (inputScale : Fin (n+2) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let dir (l : Fin (n+2)) (k : Fin (f l)) := (dirs l k).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let Y := ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ
    let Z (y : Y) l := ExteriorAlgebra.ιMulti ℂ (f l) (fun k =>
      if k ∈ K.slots l then (0, phiGen (nativeOrdinaryOccurrenceJet c L T a
        (β l k) (dir l k) (y l (.inl k))))
      else (nativeOrdinaryFastJet c L T a (β l k) (dir l k) (y l (.inl k)), 0))
    let V l := if l.val < 2 then U l else referenceUV_restoreCoefficient T (U l)
    let row := wardTwoRootSubsetCoefficient D g j L K dirs keep U inputScale
    (basis _).coord u (rootedJetWord D L K.colors (K.directions dirs) row) =
      ((n.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)) *
        ∫ᵛ y, (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant cov (Z y)))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] := by
  classical
  intro c T a cov dir Y Z V row
  let read := (basis _).coord u
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let F (x : Slots K.degree m) := nativeOrdinaryLabelledRetainedRead c L T a read
    K.colors (fun l => ((K.directions dirs) l).map E) (x ∘ Sum.inl)
  let A := K.occurrences
  let ν := referenceUV_coefficientProduct V
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
  let u₀ := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0,K.degree_pos⟩
  let HTest (H : Hist) := wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick
    χ ψ dirs keep F
  obtain ⟨hm, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read
    K.colors (fun l => ((K.directions dirs) l).map E)
  have hFM : Measurable F :=
    hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin K.degree ⊕ Fin m))
  have hFB (x : Slots K.degree m) : ‖F x‖ ≤ B := hB (x ∘ Sum.inl)
  have hT : 0 < T := Fact.out
  have hImage (x : Slots K.degree m) (k : Fin K.degree ⊕ Fin m → ℤ × ℤ) :
      F (fun l => x l + referenceUV_imageDisplacement T (k l)) = referenceUV_liftSign k * F x :=
    wardRetainedRead_add_images c L T hT a read K.colors (fun l => ((K.directions dirs) l).map E) x k
  have hQ := wardTwoRootSubset_pair_eq_ordinaryRestoredSum D g j hL hf K dirs keep U
    inputScale F hFM B hFB hImage
  have hPoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant cov (Z y))) =
      ∑ H : Hist, HTest H y :=
    wardAbsoluteSubset_point_cumulant_eq D g j L hf K dirs keep u y
  haveI (l : Fin (n+2)) : IsFiniteMeasure (V l).variation := by
    by_cases hl : l.val < 2
    · simpa only [V, hl, ite_true] using (inferInstance : IsFiniteMeasure (U l).variation)
    · simpa only [V, hl, ite_false] using
        isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U l))
  haveI : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite V
  have hInt (H : Hist) : ν.Integrable (HTest H) := by
    obtain ⟨hm, K, hK⟩ := wardAbsoluteHistoryWordTest_measurable_bounded
      D g j L hL A e u₀ K.pick χ ψ dirs keep anchor H F hFM B hFB
    exact Integrable.of_bound hm.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  have hA := coord_rootedJetWord D L K.colors (K.directions dirs) row u
  let factor : ℂ := (n.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l / 2)
  refine hA.trans (hQ.trans (congrArg (factor * ·) ?_))
  calc
    _ = ∫ᵛ y, (∑ H : Hist, HTest H y) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
      (VectorMeasure.integral_finsetSum Finset.univ (fun H _ => hInt H)).symm
    _ = _ := congrArg (fun F : Y → ℂ => ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ν])
      (funext fun y => (hPoint y).symm)

end TiltedIsing.Impl.RG.Weak51.WardMerger
