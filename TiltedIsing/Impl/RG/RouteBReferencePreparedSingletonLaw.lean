-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalMarginal
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartInitialFieldBalance
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitSourceLaw
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import all TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksCovarianceDatumReassembly
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Exterior and support laws for the prepared singleton at every depth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun

private theorem orderedSingleton_support {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (V : JetKernel p) (hV : U [] = V.value)
    (hU : SourceLaw (fun e => U [e.1])) (e : CoefficientRgEdge)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hn : ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1))) :
    orderedField g U [e] n a x = 0 := by
  classical
  have hK (r : ℕ) (d : JetKernelOneStepColorDatum r) (K : Fin r → Raw)
      (h : ∀ i, K i = U [] ∨ K i = U [e]) :
      sourceRGRawColorContraction g r d K n a x = 0 := by
    by_cases hdeg : 2 ≤ n
    · have hbal : ¬ InfraredBalancedLabels (fun i => (a i).1) :=
        fun hb => by
          obtain ⟨m, hm⟩ := infraredBalancedLabels_even _ hb
          exact hn ⟨hdeg, ⟨m, by omega⟩, hb⟩
      apply rawColorContraction_zero_of_unbalanced g d K _ a x hbal
      intro i m b y hb
      rcases h i with h | h
      · rw [h, hV]
        exact V.support _ _ (fun hs => hb hs.2.2) y
      · rw [h]
        exact (hU (e,[]) m b y).2 fun hs => hb hs.2.2
    · exact sourceRGRawColorContraction_eq_zero_of_ne_degree _ d _ _ _
        (fun hd => hdeg (hd.symm ▸ d.nonconstant))
  have hSelf (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction g 1 d.datum (fun _ => U [e]) n a x = 0 :=
    hK 1 d.datum _ (fun _ => Or.inr rfl)
  have hBranch (r : ℕ) (d : JetKernelOneStepColorDatum (r+2)) :
      allocate [e] U (fun K => sourceRGRawColorContraction g (r+2) d K n a x) = 0 := by
    rw [allocate_singleton_eq_sum_update]
    apply Finset.sum_eq_zero
    intro i _
    apply hK
    intro v
    by_cases h : v = i
    · exact Or.inr (by simp [h])
    · exact Or.inl (Function.update_of_ne h _ _)
  simp only [orderedField, (hU (e,[]) n a x).2 hn, hSelf, hBranch, tsum_zero, mul_zero, add_zero]

/-- The restored singleton is alternating and supported on even,
balanced positive field words at each prepared depth. The bilinear
Taylor subtraction and its prescribed contact obey the same law. -/
theorem routeBRestoredInitialOrdinaryQuartic_sourcePrepared_singleton_law
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) :
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    SourceLaw (fun e => X.sourcePrepared j [e.1]) := by
  intro X
  induction j with
  | zero =>
    intro e n a x
    dsimp only
    rw [X.sourcePrepared_zero_eq_endpoint rfl]
    exact (packet8RouteBReferencePhaseZeroTaylorRun_initial_law A b g (-c) V hfin) (e.1,[]) n a x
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

end TiltedIsing.Impl.RG.Packet3
