-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLowOrderAgreement
public import TiltedIsing.Impl.RG.RouteBReferenceInitialNeutral
import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import all TiltedIsing.Impl.RG.RouteBReferencePrefixNeutral
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # Flavour support of all prepared reference source orders -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Every sourced input of the restored all-order run conserves flavour.
The ordinary and singleton inputs use the restored low-order flow. For
longer words each paired line cancels its two flavour charges. -/
theorem packet9RouteBReferenceAllOrderRun_prepared_neutral
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (j : ℕ) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive.sourcePrepared j e n a x = 0 := by
  let X := (packet9RouteBReferenceAllOrderRun A b g c V hfin).toPrimitive
  have hLow (k : ℕ) (w : SourceWord) (hw : w.length ≤ 2) (f : ℕ)
      (α : Fin f → JetLeg) (z : Fin f → Pt) (hα : (∑ i, referenceFlavorCharge (α i).1) ≠ 0) :
      X.sourcePrepared k w f α z = 0 := by
    rw [packet9RouteBReferenceAllOrderRun_prepared_eq_of_length_le_two A b g c V hfin k w hw]
    exact routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport
      A b g c V hfin hV hRatio k w f α z hα
  have hPair (k : ℕ) (l m) (hm : (X.paired k).value l m ≠ 0) :
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    change ((routeBOrientedTaylorRun A b g c V hfin).toPrimitive.paired k).value l m ≠ 0 at hm
    rw [(routeBOrientedTaylorRun_paired_eq_nativeShell A b g c V hfin k (hRatio k)).1] at hm
    exact sourceRGShellPairing_referenceFlavorCharge (physicalNativeShellChart A) _ _ _ hm
  change X.sourcePrepared j e n a x = 0
  induction j generalizing e n with
  | zero =>
    cases e with
    | nil => exact hLow 0 [] (by simp) n a x ha
    | cons e es =>
      rw [X.sourcePrepared_zero_eq_endpoint rfl]
      exact packet9RouteBReferenceAllOrderTaylorRun_initial_neutral
        A b g (-c) V hfin hV (e, es) n a x ha
  | succ j ih =>
    rcases e with _ | ⟨e, _ | ⟨f, es⟩⟩
    · exact hLow (j+1) [] (by simp) n a x ha
    · exact hLow (j+1) [e] (by simp) n a x ha
    · have hField := orderedField_flavorVanishing _ (hPair j) _
        (fun w n a x h => ih w n a x h) (e :: f :: es) n a x ha
      have hPrefix : X.sourcePrefix (j+1) (e, f :: es) n a x = 0 := by
        simpa only [Item5PrimitivePrefix.sourcePrefix, Item5PrimitivePrefix.sourcePrepared,
          List.cons_ne_nil, ite_false] using hField
      simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
        sourceRGRawAdd, sourceRGRawNormalize, List.cons_ne_nil, and_false, ite_false, hPrefix, mul_zero, add_zero]

/-- Reversing the singleton contacts makes the scalar comparison run
the restored all-order run with reversed external amplitudes. -/
theorem packet9RouteBReferenceAllOrderRun_negatedContacts
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source } =
      packet9RouteBReferenceAllOrderRun A b g (-c) V hfin := by
  intro Z
  let Z' := packet9RouteBReferenceAllOrderTaylorRun A b g (-c) V hfin
  have hSource : Z'.source = -Z.source := by
    funext k e v u
    let D := physicalNativeShellChart A
    let q := packet7C3Density D g k (packet7C3Chirality (referenceLatticeOrientedFlavor D v))
    change (if v = u then (-c e.2 v) * q else 0) =
      -(if v = u then c e.2 v * q else 0)
    split_ifs <;> simp
  apply congrArg (routeBRestoreInitialOrdinaryQuartic A g)
  change { Z with source := -Z.source } =
    { Z' with initial := (packet9RouteBReferenceAllOrderTaylorRun A b g (-(-c)) V hfin).initial }
  calc
    _ = { Z with source := Z'.source } :=
      congrArg (fun l => { Z with source := l }) hSource.symm
    _ = _ := by
      simp only [neg_neg, Z, Z', packet9RouteBReferenceAllOrderTaylorRun, routeBTaylorSeed,
        packet8RouteBReferencePhaseZeroRun, packet8RouteBReferenceRun]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
