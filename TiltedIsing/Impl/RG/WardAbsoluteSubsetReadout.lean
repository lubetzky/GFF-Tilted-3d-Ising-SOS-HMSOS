-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteHistoryPair
public import TiltedIsing.Impl.RG.WardRootedUnaryReadout
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.PositionSubsetPairing
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.SquareChartUnaryPlacement
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

/-- The point test of a positive retained subset is the signed sum of
its absolute Wick history tests. -/
theorem wardAbsoluteSubset_point_cumulant_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    {β : ∀ l, Fin (f l) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (keep : Fin m → Σ l, Fin (src l))
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L)))
    (y : ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let dir (l : Fin (r+1)) (k : Fin (f l)) := (dirs l k).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let Z l := ExteriorAlgebra.ιMulti ℂ (f l) (fun k =>
      if k ∈ K.slots l then (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β l k) (dir l k) (y l (.inl k))))
      else (nativeOrdinaryFastJet c L T a (β l k) (dir l k) (y l (.inl k)), 0))
    let A := K.occurrences
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let e (l : Fin K.degree) : GeneratorSpace K.degree := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u₀ := Finset.univ.image (@nativeCenteredRetainedGenerator K.degree)
    let read := (basis _).coord u
    let F (x : Slots K.degree m) := nativeOrdinaryLabelledRetainedRead c L T a read
      K.colors (fun l => ((K.directions dirs) l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
    read (phiEmbed (gaussianCovarianceJointCumulant cov Z)) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick χ ψ dirs keep F y := by
  classical
  intro c T a cov dir Z A χ ψ e u₀ read F
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let HTest (H : Hist) := wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick
    χ ψ dirs keep F
  change _ = ∑ H : Hist, HTest H y
  let p := Classical.choice (centeredProjected_placement_exists K.slots)
  let y₀ (l : Fin (r+1)) : (Fin (f l) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun k => y l (.inl k)) Fin.elim0
  let retained (l : Fin K.degree) := K.pick (.inr (.inr l))
  have h := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs K.slots
    p.val p.property.1 p.property.2 K.balanced y₀
  dsimp only [y₀] at h
  simp only [Sum.elim_inl] at h
  rw [show gaussianCovarianceJointCumulant cov Z = _ from h, map_smul, map_smul,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro H _
  let out : Slots K.degree m :=
    Sum.elim (fun k => y (retained k).1 (.inl (retained k).2))
      (fun l => y (keep l).1 (.inr (keep l).2))
  have hF : read (phiEmbed (ExteriorAlgebra.ιMulti ℂ K.degree (fun k =>
      phiGen (nativeOrdinaryOccurrenceJet c L T a (K.colors k)
        (((K.directions dirs) k).map E) (out (.inl k)))))) = F out := by
    unfold F nativeOrdinaryLabelledRetainedRead phiEmbed
    rw [ExteriorAlgebra.map_apply_ιMulti]
    congr 2
    funext l
    exact labelled_phiEmbedGen_occurrenceJet c L T a (K.colors l)
      (((K.directions dirs) l).map E) (out (.inl l))
  change _ * read (phiEmbed (ExteriorAlgebra.ιMulti ℂ K.degree (fun k =>
    phiGen (nativeOrdinaryOccurrenceJet c L T a (K.colors k)
      (((K.directions dirs) k).map E) (out (.inl k)))))) = _
  rw [hF]
  unfold HTest wardAbsoluteHistoryWordTest
  rw [mul_comm]
  rfl

private theorem wardAbsoluteSubset_pair_eq_ordinaryRestoredSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    {β : ∀ l, Fin (f l) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (inputScale : Fin (r+1) → ℂ)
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
    let V l := if l = 0 then U l else referenceUV_restoreCoefficient T (U l)
    let row := K.coefficient (wardAbsoluteShellGeometry D g j L) 0 dirs keep U inputScale 1
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
      ((r.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)) *
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ y, wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick
          χ ψ dirs keep F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] := by
  intro T A χ ψ e u₀ V row
  let ν := referenceUV_coefficientProduct V
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0,K.degree_pos⟩
  let HTest (H : Hist) := wardAbsoluteHistoryWordTest D g j L A e u₀ H.1.val H.2.val K.pick
    χ ψ dirs keep F
  have hUnit : (monomialBasis K.degree).coord u₀ (ExteriorAlgebra.ιMulti ℂ K.degree e) = 1 :=
    nativeCenteredRetainedWord_coord_eq_one K.degree
  have hHist (H : Hist) :
      let νH := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L) A K.pick H 0
        χ ψ dirs keep anchor U 1
      IsFiniteMeasure νH.variation ∧
        (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; νH]) =
          ∫ᵛ y, HTest H y ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
    have h := wardAbsoluteHistory_pair_eq_ordinaryRestored hf D g j L hL A e u₀ K.pick
      χ ψ dirs keep anchor H F hFM B hFB hImage 0 U
    simpa only [hUnit] using h
  have hQ := NativePositionRetainedSubset.coefficient_pair_eq_historySum_of_finiteRows K
    (wardAbsoluteShellGeometry D g j L) 0 dirs keep U inputScale 1 F hFM B hFB (fun H => (hHist H).1)
  have hRead (H : Hist) := (hHist H).2
  dsimp only at hQ
  rw [one_mul] at hQ
  exact hQ.trans (congrArg _ (Finset.sum_congr rfl fun H _ => hRead H))

/-- Read one positive retained subset of a native connected tuple on
any exterior coordinate. The absolute row keeps the marked input fixed
and restores just the ordinary children in the signed cumulant. -/
theorem wardAbsoluteSubset_coord_eq_cumulant
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    {β : ∀ l, Fin (f l) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (inputScale : Fin (r+1) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let dir (l : Fin (r+1)) (k : Fin (f l)) := (dirs l k).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let Y := ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ
    let Z (y : Y) l := ExteriorAlgebra.ιMulti ℂ (f l) (fun k =>
      if k ∈ K.slots l then (0, phiGen (nativeOrdinaryOccurrenceJet c L T a
        (β l k) (dir l k) (y l (.inl k))))
      else (nativeOrdinaryFastJet c L T a (β l k) (dir l k) (y l (.inl k)), 0))
    let V l := if l = 0 then U l else referenceUV_restoreCoefficient T (U l)
    let row := K.coefficient (wardAbsoluteShellGeometry D g j L) 0 dirs keep U inputScale 1
    (basis _).coord u (rootedJetWord D L K.colors (K.directions dirs) row) =
      ((r.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l/2)) *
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
  have hQ := wardAbsoluteSubset_pair_eq_ordinaryRestoredSum D g j hL hf K dirs keep U
    inputScale F hFM B hFB hImage
  have hPoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant cov (Z y))) =
      ∑ H : Hist, HTest H y :=
    wardAbsoluteSubset_point_cumulant_eq D g j L hf K dirs keep u y
  haveI (l : Fin (r+1)) : IsFiniteMeasure (V l).variation := by
    by_cases hl : l = 0
    · simpa only [V, hl, ite_true] using (inferInstance : IsFiniteMeasure (U l).variation)
    · simpa only [V, hl, ite_false] using
        isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U l))
  haveI : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite V
  have hInt (H : Hist) : ν.Integrable (HTest H) := by
    obtain ⟨hm, K, hK⟩ := wardAbsoluteHistoryWordTest_measurable_bounded
      D g j L hL A e u₀ K.pick χ ψ dirs keep anchor H F hFM B hFB
    exact Integrable.of_bound hm.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  have hA := coord_rootedJetWord D L K.colors (K.directions dirs) row u
  let factor : ℂ := (r.factorial : ℂ)⁻¹ * ∏ l, inputScale l ^ (f l / 2)
  refine hA.trans (hQ.trans (congrArg (factor * ·) ?_))
  calc
    _ = ∫ᵛ y, (∑ H : Hist, HTest H y) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
      (VectorMeasure.integral_finsetSum Finset.univ (fun H _ => hInt H)).symm
    _ = _ := congrArg (fun F : Y → ℂ => ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; ν])
      (funext fun y => (hPoint y).symm)

end TiltedIsing.Impl.RG.Weak51.WardMerger
