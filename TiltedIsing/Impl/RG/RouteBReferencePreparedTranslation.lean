-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePreparedNeutralFlavour
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.RouteBReferenceRestoredTranslation
import all TiltedIsing.Impl.RG.RouteBReferencePhaseZeroTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge

/-! # Joint translation of the all-order reference allocation inputs -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem packet9RouteBReferenceAllOrderTaylorRun_initial_shift
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (t : Pt) (e : CoefficientRgEdge) (es : SourceWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let X := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let f := physicalT2ShiftEdge t
    X.initial (f e, es.map f) n a (fun i => x i + t) = X.initial (e, es) n a x := by
  intro X f
  let D := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure D g V f m hf χ α (hfin f m hf χ α)
  let E : Fin (es.length + 1) → CoefficientRgEdge := Fin.cons e es.get
  have hTail : List.ofFn (E ∘ Fin.succ) = es := by simp [E]
  have hShift : List.ofFn ((f ∘ E) ∘ Fin.succ) = es.map f := by
    rw [show ((f ∘ E) ∘ Fin.succ) = f ∘ (E ∘ Fin.succ) from rfl, ← List.map_ofFn, hTail]
  have hSample (π : Equiv.Perm (Fin n)) :=
    phaseZeroOrderedSource_translate D b g c W es.length E (f ∘ E) t
      (fun i => ⟨rfl, physicalT2_anchor_shift t (E i)⟩) n (a ∘ π) (x ∘ π)
  simp only [hShift, hTail, Function.comp_apply, E, Fin.cons_zero] at hSample
  change (((f e :: es.map f).length.factorial : ℂ)⁻¹) *
    ((1 + nativeStepRatio D g 0)⁻¹ ^ (n/2) *
      jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource D b g c W (f e, es.map f))
        n a (fun i => x i + t)) =
    (((e :: es).length.factorial : ℂ)⁻¹) *
    ((1 + nativeStepRatio D g 0)⁻¹ ^ (n/2) *
      jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource D b g c W (e, es)) n a x)
  simp only [Function.comp_def] at hSample
  simp only [List.length_cons, List.length_map, jetAntisymmetrize, Function.comp_def, hSample]

/-- Moving all field sites and source anchors together preserves the ordered
prepared coefficients up to their field character. This keeps the flavour
and localization of every source child in the allocation comparison. -/
theorem packet9RouteBReferenceAllOrderRun_prepared_covariant
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (j : ℕ) :
    PhysicalT2SourceCovariant (physicalKernelChart A false).p
      ((packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive.sourcePrepared j) := by
  let D := physicalKernelChart A false
  let X := (packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive
  change PhysicalT2SourceCovariant D.p (X.sourcePrepared j)
  have hLow (j : ℕ) (t : Pt) (w : SourceWord) (hw : w.length ≤ 2) :
      SourceRGRawTranslates D.p t (X.sourcePrepared j (w.map (physicalT2ShiftEdge t)))
        (X.sourcePrepared j w) := by
    rw [packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two A b g c V hfin j w hw,
      packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two A b g c V hfin j
        (w.map (physicalT2ShiftEdge t)) (by simpa only [List.length_map] using hw)]
    exact routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
      A b g c V hfin hV hRatio j t w
  induction j with
  | zero =>
    intro t w
    cases w with
    | nil => exact hLow 0 t [] (by simp)
    | cons e es =>
      intro n a x
      by_cases ha : (∑ i, referenceFlavorCharge (a i).1) = 0
      · have hChar : renormalizedLatticeCharacter (jetWordMomentum D.p a) t = 1 := by
          rw [jetWordMomentum_eq_zero_of_referenceFlavorNeutral D.p a ha]
          simp [renormalizedLatticeCharacter, sourceMomentumDot]
        rw [hChar, mul_one, X.sourcePrepared_zero_eq_endpoint rfl,
          X.sourcePrepared_zero_eq_endpoint rfl]
        exact packet9RouteBReferenceAllOrderTaylorRun_initial_shift A b g (-c) V hfin t e es n a x
      · rw [packet9RouteBReferenceAllOrderRun_prepared_neutral A b g c V hfin hV hRatio 0 _ n a _ ha,
          packet9RouteBReferenceAllOrderRun_prepared_neutral A b g c V hfin hV hRatio 0 _ n a _ ha,
          zero_mul]
  | succ j ih =>
    intro t w
    let f := physicalT2ShiftEdge t
    let K := orderedField (X.paired j) (X.sourcePrepared j)
    let ζ := 1 + (X.history (j+1)).2
    rcases w with _ | ⟨e, _ | ⟨e', es⟩⟩
    · exact hLow (j+1) t [] (by simp)
    · exact hLow (j+1) t [e] (by simp)
    · intro n a x
      have hRow := ih.orderedField (X.paired j) t (e :: e' :: es) n a x
      change K ((e :: e' :: es).map f) n a (fun i => x i + t) = K (e :: e' :: es) n a x * _ at hRow
      simp only [Item5PrimitivePrefix.sourcePrepared, List.map_cons, KernelChart.sourceInput,
        List.cons_ne_nil, and_false, ite_false, sourceRGRawAdd, add_zero]
      change ζ⁻¹ ^ (n/2) * K ((e :: e' :: es).map f) n a (fun i => x i+t) =
        (ζ⁻¹ ^ (n/2) * K (e :: e' :: es) n a x) * _
      rw [hRow, mul_assoc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
