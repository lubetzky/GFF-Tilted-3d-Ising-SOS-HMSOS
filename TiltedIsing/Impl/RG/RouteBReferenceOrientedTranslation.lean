-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedNeutral
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge

/-! # Common translation of the oriented phase-zero prefix -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem routeB_phaseZeroTaylor_initial_shift
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (t : Pt) (e : CoefficientRgEdge) (es : SourceWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let X := packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin
    let f := physicalT2ShiftEdge t
    X.initial (f e, es.map f) n a (fun i => x i + t) = X.initial (e, es) n a x := by
  intro X f
  let D := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure D g V f m hf χ α (hfin f m hf χ α)
  let E : Fin (es.length+1) → CoefficientRgEdge := Fin.cons e es.get
  have htail : List.ofFn (E ∘ Fin.succ) = es := by simp [E]
  have hshift : List.ofFn ((f ∘ E) ∘ Fin.succ) = es.map f := by
    rw [show ((f ∘ E) ∘ Fin.succ) = f ∘ (E ∘ Fin.succ) from rfl, ← List.map_ofFn, htail]
  have h := routeBReferencePhaseZeroSource_translate D b g c W es.length E (f ∘ E) t
    (fun i => ⟨rfl, physicalT2_anchor_shift t (E i)⟩) n a x
  simp only [hshift, htail, Function.comp_apply, E, Fin.cons_zero] at h
  simp only [X, packet8RouteBReferencePhaseZeroTaylorRun, routeBTaylorSeed,
    packet8RouteBReferencePhaseZeroRun, List.length_cons, List.length_map, sourceRGRawNormalize]
  rw [h]

/-- The oriented inputs at every shell carry the common translation law.
The empty word uses the ordinary translation law, and the sampled
singleton receives a shifted contact with the same edge amplitude. -/
theorem routeBOrientedTaylorRun_prepared_covariant_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0) :
    let D := physicalKernelChart A false
    let X := (routeBOrientedTaylorRun A b g c V hfin).toPrimitive
    ∀ j, PhysicalT2SourceCovariant D.p (X.sourcePrepared j) := by
  intro D X j
  have hNeutral := routeBOrientedTaylorRun_prepared_neutral_of_orderSupport A b g c V hfin hV hRatio
  induction j with
  | zero =>
    intro t w
    cases w with
    | nil =>
      intro n a x
      exact (D.input (X.state 0).1 (X.ordinaryPrefix 0)).translate n a x t
    | cons e es =>
      intro n a x
      by_cases ha : (∑ i, referenceFlavorCharge (a i).1) = 0
      · rw [jetWordMomentum_eq_zero_of_referenceFlavorNeutral D.p a ha]
        have hChar : renormalizedLatticeCharacter 0 t = 1 := by
          simp [renormalizedLatticeCharacter, sourceMomentumDot]
        rw [hChar, mul_one,
          X.sourcePrepared_zero_eq_endpoint rfl ((e :: es).map (physicalT2ShiftEdge t)),
          X.sourcePrepared_zero_eq_endpoint rfl (e :: es)]
        exact routeB_phaseZeroTaylor_initial_shift A b g (-c) V hfin t e es n a x
      · rw [hNeutral 0 _ n a _ ha, hNeutral 0 _ n a _ ha, zero_mul]
  | succ j ih =>
    intro t w
    let f := physicalT2ShiftEdge t
    let K := orderedField (X.paired j) (X.sourcePrepared j)
    let ζ := 1 + (X.history (j+1)).2
    have hK := ih.orderedField (X.paired j) t w
    cases w with
    | nil =>
      intro n a x
      exact (D.input (X.state (j+1)).1 (X.ordinaryPrefix (j+1))).translate n a x t
    | cons e es =>
      cases es with
      | nil =>
        change SourceRGRawTranslates D.p t (K [f e]) (K [e]) at hK
        have hR := physicalT2_sourceR_translate D (j+1) (e := e) hK
        have hLoc : X.source (j+1) (f e) = X.source (j+1) e := rfl
        intro n a x
        by_cases ha : (∑ i, referenceFlavorCharge (a i).1) = 0
        · have hChar : renormalizedLatticeCharacter (jetWordMomentum D.p a) t = 1 := by
            rw [jetWordMomentum_eq_zero_of_referenceFlavorNeutral D.p a ha]
            simp [renormalizedLatticeCharacter, sourceMomentumDot]
          have hRem := hR n a x
          rw [hChar, mul_one] at hRem
          change ζ⁻¹ ^ (n/2) * D.sourceR (j+1) (f e) (K [f e]) n a (fun i => x i+t) +
              sourceLocal (f e) (X.source (j+1) (f e)) n a (fun i => x i+t) = _
          change _ = (ζ⁻¹ ^ (n/2) * D.sourceR (j+1) e (K [e]) n a x +
              sourceLocal e (X.source (j+1) e) n a x) * _
          rw [hChar, mul_one, hRem, hLoc,
            item5_sourceLocal_translate_of_coefficients e (f e) _ t (physicalT2_anchor_shift t e)]
        · rw [hNeutral (j+1) _ n a _ ha, hNeutral (j+1) _ n a _ ha, zero_mul]
      | cons e' es =>
        intro n a x
        have hRow := hK n a x
        change K ((e :: e' :: es).map f) n a (fun i => x i + t) =
          K (e :: e' :: es) n a x * _ at hRow
        simp only [Item5PrimitivePrefix.sourcePrepared, List.map_cons, KernelChart.sourceInput,
          List.cons_ne_nil, and_false, ite_false, sourceRGRawAdd, add_zero]
        change ζ⁻¹ ^ (n/2) * K ((e :: e' :: es).map f) n a (fun i => x i+t) =
          (ζ⁻¹ ^ (n/2) * K (e :: e' :: es) n a x) * _
        rw [hRow, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
