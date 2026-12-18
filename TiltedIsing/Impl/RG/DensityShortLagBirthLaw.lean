-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagTranslatedUnit
public import TiltedIsing.Impl.RG.RouteBReferencePreparedSingletonLaw
import all TiltedIsing.Impl.RG.RouteBReferencePreparedSingletonLaw
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitSourceLaw
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksCovarianceDatumReassembly
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Exterior and field-degree support of the translated singleton -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The singleton of a translated positive birth has the exterior and
balanced-degree laws used to construct the two receiving marginals. -/
theorem shortLag_translatedBirth_singleton_law
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (k : ℕ) (r : Fin 3) (i : Fin 2) (j : ℕ) :
    SourceLaw (fun e => (B.withTranslatedDiagonalBirth k r i).sourcePrepared j [e.1]) := by
  let X := B.withTranslatedDiagonalBirth k r i
  change SourceLaw (fun e => X.sourcePrepared j [e.1])
  induction j with
  | zero =>
    intro e n a x
    dsimp only
    simp [sourcePrepared, KernelChart.sourceInput, sourcePrefix, X, withTranslatedDiagonalBirth,
      sourceRGRawAdd, sourceRGRawNormalize]
  | succ j ih =>
    intro e n a x
    dsimp only
    let K := orderedField (X.paired j) (X.sourcePrepared j) [e.1]
    have hCarry (π : Equiv.Perm (Fin n)) :
        K n (a ∘ π) (x ∘ π) = (π.sign : ℂ) * K n a x :=
      correctedOrderedField_comp_of_carry _ _ _ a x π ((ih e n a x).1 π)
    by_cases hn : n = 2
    · subst n
      let D := physicalKernelChart A false
      let C := sourceLocal e.1 (X.source (j+1) e.1)
      let R := fun e' : PosWord =>
        liftBilinear e'.1 (sourceBilinearAlternating (fun a' =>
          @sourceBilinearSpatialRemainder D.sampler D.shell (j+1) (bilinear e'.1 K a')))
      have hR : D.sourceR (j+1) e.1 K 2 = R e 2 := by
        funext a' x'
        simp [R, KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub,
          liftBilinear, sourceRGRawSector, bilinear]
      have hRalt (β : Fin 2 → JetLeg) (y : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) :
          R e 2 (β ∘ π) (y ∘ π) = (π.sign : ℂ) * R e 2 β y := by
        simpa only [R, liftBilinear, sourceRGRawSector, dite_eq_left rfl, dite_true, Function.comp_def]
          using sourceBilinearAlternating_comp
            (fun a' => @sourceBilinearSpatialRemainder D.sampler D.shell (j+1) (bilinear e.1 K a'))
            (fun i => (β i).1) (fun i => (β i).2) (fun i => y i - anchor e.1) π
      have hRzero (h : ¬ (2 ≤ 2 ∧ Even 2 ∧ InfraredBalancedLabels (fun i => (a i).1))) :
          R e 2 a x = 0 := by
        have hbal : ¬ InfraredBalancedLabels (fun i => (a i).1) := fun hb => h ⟨by decide, by decide, hb⟩
        have hZero (π : Equiv.Perm (Fin 2)) :
            bilinear e.1 K ((fun i => (a i).1) ∘ π) = 0 := by
          funext m z
          exact orderedSingleton_support (X.paired j) (X.sourcePrepared j)
            (D.input (X.state j).1 (X.ordinaryPrefix j)) rfl ih e.1 2 _ _
            (fun hs => hbal ((balanced_comp_perm (fun i => (a i).1) π).mp hs.2.2))
        unfold R liftBilinear sourceRGRawSector
        simp only [dite_eq_left rfl, sourceBilinearAlternating, jetKernelOneStepAlternating]
        rw [Finset.sum_eq_zero, mul_zero]
        intro π _
        have hRem (m : Fin 2 → JetMultiIndex) (z : Fin 2 → Pt) :
            @sourceBilinearSpatialRemainder D.sampler D.shell (j+1)
              (0 : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ) m z = 0 := by
          unfold sourceBilinearSpatialRemainder
          refine (tsum_congr fun row => ?_).trans tsum_zero
          rcases row with ⟨row | row, hrow⟩
          · simp [remainderCoefficient, carried]
          · simp [remainderCoefficient, taylorCoefficient]
        change (π.sign : ℂ) * @sourceBilinearSpatialRemainder D.sampler D.shell (j+1)
          (bilinear e.1 K ((fun i => (a i).1) ∘ π)) _ _ = 0
        rw [hZero π, hRem, mul_zero]
      have hLocal := sourceLocal_law (X.source (j+1)) e 2 a x
      have hPrep (l : Fin 2 → JetLeg) (y : Fin 2 → Pt) :
          X.sourcePrepared (j+1) [e.1] 2 l y =
            ((1 + (X.history (j+1)).2)⁻¹) ^ (2/2 : ℕ) * R e 2 l y + C 2 l y := by
        change ((1 + (X.history (j+1)).2)⁻¹) ^ (2/2 : ℕ) * D.sourceR (j+1) e.1 K 2 l y + _ = _
        rw [hR]
        simp [C]
      refine ⟨fun π => ?_, fun h => ?_⟩
      · rw [hPrep, hPrep, hRalt]
        change _ + sourceLocal e.1 (X.source (j+1) e.1) 2 (a ∘ π) (x ∘ π) = _
        have hSign := hLocal.1 π
        dsimp only at hSign
        rw [hSign]
        simp only [C]
        ring
      · rw [hPrep, hRzero h]
        simpa only [mul_zero, zero_add, C] using hLocal.2 h
    · constructor
      · intro π
        rw [X.sourcePrepared_succ_singleton_of_degree_ne_two j e.1 hn,
          X.sourcePrepared_succ_singleton_of_degree_ne_two j e.1 hn]
        change _ * K n (a ∘ π) (x ∘ π) = _ * (_ * K n a x)
        rw [hCarry]
        ring
      · intro h
        rw [X.sourcePrepared_succ_singleton_of_degree_ne_two j e.1 hn]
        have hK := orderedSingleton_support (X.paired j) (X.sourcePrepared j)
          ((physicalKernelChart A false).input (X.state j).1 (X.ordinaryPrefix j)) rfl ih e.1 n a x h
        rw [hK, mul_zero]

/-- Alternation of the actual ordered singleton provides the permutation
law tested by the quadratic remainder. -/
theorem shortLag_translatedBirth_ordered_bilinear_alternating
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (k : ℕ) (r : Fin 3) (i : Fin 2) (j : ℕ) (e : CoefficientRgEdge) :
    let X := B.withTranslatedDiagonalBirth k r i
    let H := bilinear e (orderedField (X.paired j) (X.sourcePrepared j) [e])
    ∀ a m x (π : Equiv.Perm (Fin 2)),
      H (a ∘ π) (m ∘ π) (x ∘ π) = (π.sign : ℂ) * H a m x := by
  intro X H a m x π
  let legs : Fin 2 → JetLeg := fun l => (a l, m l)
  let positions : Fin 2 → Pt := fun l => x l + anchor e
  change orderedField (X.paired j) (X.sourcePrepared j) [e] 2 (legs ∘ π) (positions ∘ π) =
    (π.sign : ℂ) * orderedField (X.paired j) (X.sourcePrepared j) [e] 2 legs positions
  exact correctedOrderedField_comp_of_carry _ _ _ legs positions π
    ((shortLag_translatedBirth_singleton_law A B k r i j (e, []) 2 legs positions).1 π)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
