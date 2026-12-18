-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardScalarHistoryReadout
public import TiltedIsing.Impl.RG.WardScalarEmptyPlacement
public import TiltedIsing.Impl.RG.WardRootedWord
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem scalarTuple_augmentation_eq_one {t m : ℕ} (ht : t = 0)
    (v : Fin t → GeneratorSpace m) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ t v) = 1 := by
  subst t
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]

/-- The scalar of a balanced position tuple, with an absolute root and
ordinary restored children, is the signed sum of its fully contracted
Wick histories. The prescribed root source is carried in the history
chart and does not enter any contraction displacement. -/
theorem wardScalarCumulantTuple_eq_historyIntegrals_of_balanced
    {r : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hf : ∀ i, Even (f i)) (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hRoot : 0 < src 0) (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D/2*L
    let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
    let role := referenceUV_torusPlacedRole β k
    ∀ hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
      let q := firstTreeRoleCount role .fastBlack
      let t := firstTreeRoleCount role .external
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k hb
      let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
      let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
      let e (l : Fin t) : GeneratorSpace t := Pi.single (nativeCenteredRetainedGenerator l) 1
      let u := Finset.univ.image (@nativeCenteredRetainedGenerator t)
      let keep := fun _ : Fin 1 => (⟨0,⟨0,hRoot⟩⟩ : Σ i, Fin (src i))
      let V i := if i = 0 then U i else referenceUV_restoreCoefficient T (U i)
      let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
      let X i := rootedJetWord D L (β i) (dirs i) (V i)
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i))))) =
        ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
          ∫ᵛ y, nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val
            pick χ ψ dirs keep (.inr 0) (fun _ => 1) y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] := by
  classical
  intro T k role hb q t A pick χ ψ e u keep V C X
  have hk : referenceUV_hasUniquePlacementLabels k := fun l => l.elim0
  have hEmpty : referenceUV_placedSlots k = (fun _ => ∅) := by
    funext i
    simp [referenceUV_placedSlots, k]
  have ht : t = 0 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr (nativeCenteredExternalLabels β k hk)
  haveI : IsEmpty (Fin t) := Fin.isEmpty_iff.mpr ht
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let c := packet7InitialRadius D
  let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let Q (y : Y) i := ExteriorAlgebra.ιMulti ℂ (f i)
    (fun l => nativeOrdinaryOccurrenceJet c L T amp (β i l) ((dirs i l).map E) (y i (.inl l)))
  let μ := referenceUV_coefficientProduct V
  let word (H : Hist) := nativeMixedLabelledRestoredWordTest D g j L A e u
    H.1.val H.2.val pick χ ψ dirs keep (.inr 0) (fun _ => 1)
  haveI (i : Fin (r+1)) : IsFiniteMeasure (V i).variation := by
    by_cases hi : i = 0
    · simpa only [V, hi, ite_true] using (inferInstance : IsFiniteMeasure (U i).variation)
    · simpa only [V, hi, ite_false] using
        isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  haveI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite V
  have hI (H : Hist) : μ.Integrable (word H) := by
    obtain ⟨hm, B, hB⟩ := mixedRestoredWordTest_measurable_bounded D g j L hL A e u
      H.1.val H.1.property H.2.val pick χ ψ dirs keep (.inr 0) (fun _ => 1) measurable_const 1
      (fun _ => norm_one.le)
    exact Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hPair := rootedJetWord_cumulant_eq_integral D L β dirs V C scalarPart
  change _ = ∑ H : Hist, ∫ᵛ y, word H y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  rw [show scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
    splitAlg (substitute (X i))))) =
    ∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute (Q y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] from hPair,
    ← VectorMeasure.integral_finsetSum Finset.univ (fun H _ => hI H)]
  congr 1
  funext y
  rw [wardScalarCumulant_eq_emptyPlacement D g j L hf β dirs y]
  let xy (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  have hC := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L
    hf β dirs (fun _ => ∅) k hk hEmpty hb xy
  dsimp only [xy] at hC
  simp only [Finset.notMem_empty, ite_false, Sum.elim_inl] at hC
  rw [hC, scalarPart_phiEmbed, map_smul, scalarTuple_augmentation_eq_one ht, smul_eq_mul, mul_one]
  apply Finset.sum_congr rfl
  intro H _
  unfold word nativeMixedLabelledRestoredWordTest
  simp only [referenceUV_liftSign, Finset.prod_of_isEmpty, one_mul]
  rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
