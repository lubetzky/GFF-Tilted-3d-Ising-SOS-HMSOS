-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
import all TiltedIsing.Impl.RG.RouteBSourceScale
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence
import Mathlib.Tactic

/-! # Low source orders of the restored all-order reference run -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5PrimitivePrefix

/-- The unrestricted prepared recursion uses only the ordered subwords of
the requested word. The empty subword uses the ordinary input. -/
theorem Item5PrimitivePrefix.sourcePrepared_eq_on_subwords {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (e : SourceWord)
    (hO : X.ordinary = Y.ordinary)
    (hS : ∀ f : PosWord, (f.1 :: f.2).Sublist e → X.initial f = Y.initial f)
    (hH : ∀ j, X.history j = Y.history j) (hG : ∀ j, X.paired j = Y.paired j)
    (hΓ : ∀ j a, a ∈ e → X.source j a = Y.source j a) (j : ℕ) :
    ∀ w : SourceWord, w.Sublist e → X.sourcePrepared j w = Y.sourcePrepared j w := by
  have hOrd (t : ℕ) : X.ordinaryPrefix t = Y.ordinaryPrefix t := by
    induction t with
    | zero => exact hO
    | succ t ih => simp only [ordinaryPrefix, hH, hG, ih]
  have hState (t : ℕ) : X.state t = Y.state t := Prod.ext (funext fun i => hH i.val) (hOrd t)
  have hPrep (t : ℕ)
      (h : ∀ f : PosWord, (f.1 :: f.2).Sublist e → X.sourcePrefix t f = Y.sourcePrefix t f)
      (w : SourceWord) (hw : w.Sublist e) : X.sourcePrepared t w = Y.sourcePrepared t w := by
    cases w with
    | nil => simp only [sourcePrepared, hState, KernelChart.sourceInput]
    | cons a as =>
      have ha : a ∈ e := hw.subset (by simp)
      simp only [sourcePrepared, hState, KernelChart.sourceInput, h (a, as) hw, hΓ t a ha]
  have hPrefix (t : ℕ) : ∀ f : PosWord, (f.1 :: f.2).Sublist e →
      X.sourcePrefix t f = Y.sourcePrefix t f := by
    induction t with
    | zero => exact hS
    | succ t ih =>
      intro f hf
      have hField := routeB_orderedField_congr (X.paired t) (f.1 :: f.2)
        (fun w hw => hPrep t ih w (hw.trans hf))
      rw [hG] at hField
      change (if f.2 = [] then D.sourceR (t + 1) f.1
          (orderedField (X.paired t) (X.sourcePrepared t) (f.1 :: f.2))
        else orderedField (X.paired t) (X.sourcePrepared t) (f.1 :: f.2)) =
        (if f.2 = [] then D.sourceR (t + 1) f.1
          (orderedField (Y.paired t) (Y.sourcePrepared t) (f.1 :: f.2))
        else orderedField (Y.paired t) (Y.sourcePrepared t) (f.1 :: f.2))
      rw [hG, hField]
  exact hPrep j (hPrefix j)

/-- The same subword law applies to the unrestricted scalar, with the
original allocation of labelled occurrences at its root. -/
theorem Item5PrescribedExpansion.connectedOutput_eq_of_prepared_subwords {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) (e : SourceWord)
    (hG : X.toPrimitive.paired j = Y.toPrimitive.paired j)
    (hU : ∀ w : SourceWord, w.Sublist e →
      X.toPrimitive.sourcePrepared j w = Y.toPrimitive.sourcePrepared j w) :
    X.connectedOutput j e = Y.connectedOutput j e := by
  have hA {r : ℕ} (R : (Fin r → Raw) → ℂ) :
      allocate e (X.toPrimitive.sourcePrepared j) R =
        allocate e (Y.toPrimitive.sourcePrepared j) R := by
    unfold allocate
    congr 1
    apply Finset.sum_congr rfl
    intro owner _
    simp only [hU _ (item5_subword_sublist e owner _)]
  simp only [Item5PrescribedExpansion.connectedOutput, connectedScalar, hG, hA]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference

/-- Completing the reference seed at every order leaves the prepared
inputs for the singleton and pair unchanged at every shell. -/
theorem packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : SourceWord) (he : e.length ≤ 2) :
    (packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive.sourcePrepared j e =
      (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive.sourcePrepared j e := by
  let X := (packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive
  let Y := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
  refine Item5PrimitivePrefix.sourcePrepared_eq_on_subwords X Y e rfl ?_
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) j e (List.Sublist.refl e)
  intro f hf
  have hlen := hf.length_le.trans he
  simp only [List.length_cons] at hlen
  exact packet9RouteBReferenceAllOrderTaylorRun_initial_eq A b g (-c) V hfin f (by omega)

/-- At the pair order the all-order reference run has the same signed
scalar as the restored reference run used by Route B. -/
theorem packet9RouteBReferenceAllOrderRun_pair
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e f : CoefficientRgEdge) :
    (packet9RouteBReferenceAllOrderRun A b g c V hfin).connectedOutput j [e, f] =
      (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A b g c V hfin)).connectedOutput j [e, f] := by
  let X := packet9RouteBReferenceAllOrderRun A b g c V hfin
  let Y := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
  have hPair : X.toPrimitive.paired j = Y.toPrimitive.paired j := rfl
  have hU (w : SourceWord) (hw : w.Sublist [e, f]) :
      X.toPrimitive.sourcePrepared j w = Y.toPrimitive.sourcePrepared j w :=
    packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two A b g c V hfin j w
      (hw.length_le.trans (by simp))
  exact Item5PrescribedExpansion.connectedOutput_eq_of_prepared_subwords X Y j [e, f] hPair hU

/-- Local subtraction uses the original singleton bilinear read at every
step of the all-order reference run. -/
theorem packet9RouteBReferenceAllOrderRun_bilinearRead
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    (packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive.bilinearRead j e v w =
      (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive.bilinearRead j e v w := by
  unfold Item5PrimitivePrefix.bilinearRead
  have hPair : (packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive.paired j =
      (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive.paired j := rfl
  rw [hPair, routeB_orderedField_congr _ [e] (fun f hf =>
    packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two A b g c V hfin j f
      (hf.length_le.trans (by simp)))]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
