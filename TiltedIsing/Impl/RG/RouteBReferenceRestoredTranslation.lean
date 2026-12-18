-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
public import TiltedIsing.Impl.RG.RouteBReferenceOrientedTranslation
public import TiltedIsing.Impl.RG.RouteBReferenceOrientedReceiving
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySectorMass
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Translation of the restored reference input -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The restored ordinary quartic preserves the joint translation law for
the prepared input. In particular, the signed diagonal can be repinned
on the restored run used by the compact reference construction. -/
theorem routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0) :
    let D := physicalKernelChart A false
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    ∀ j, PhysicalT2SourceCovariant D.p (X.sourcePrepared j) := by
  intro D X j
  have hNeutral := routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport
    A b g c V hfin hV hRatio
  induction j with
  | zero =>
    let Y := (routeBOrientedTaylorRun A b g c V hfin).toPrimitive
    have hY := routeBOrientedTaylorRun_prepared_covariant_of_orderSupport A b g c V hfin hV hRatio 0
    have hInit (e : CoefficientRgEdge) (es : SourceWord) :
        X.sourcePrepared 0 (e :: es) = Y.sourcePrepared 0 (e :: es) := by
      rw [X.sourcePrepared_zero_eq_endpoint rfl, Y.sourcePrepared_zero_eq_endpoint rfl]
      rfl
    intro t w
    cases w with
    | nil =>
      intro n a x
      exact (D.input (X.state 0).1 (X.ordinaryPrefix 0)).translate n a x t
    | cons e es =>
      simp only [List.map_cons, hInit]
      exact hY t (e :: es)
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

/-- Negating the phase-zero contacts gives the oriented run with
negated edge amplitudes. Both constructions use the same initial endpoint. -/
theorem routeBPhaseZeroTaylorRun_negatedContacts_eq_oriented_neg
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    routeBPhaseZeroTaylorRun_negatedContacts A b g c V hfin =
      routeBOrientedTaylorRun A b g (-c) V hfin := by
  let Z := packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin
  let Z' := packet8RouteBReferencePhaseZeroTaylorRun A b g (-c) V hfin
  have hSource : Z'.source = -Z.source := by
    funext k e v u
    let G := physicalNativeShellChart A
    let q := packet7C3Density G g k (packet7C3Chirality (referenceLatticeOrientedFlavor G v))
    change (if v = u then (-c e.2 v) * q else 0) =
      -(if v = u then c e.2 v * q else 0)
    split_ifs <;> simp
  change { Z with source := -Z.source } = _
  calc
    _ = { Z with source := Z'.source } :=
      congrArg (fun l => { Z with source := l }) hSource.symm
    _ = routeBOrientedTaylorRun A b g (-c) V hfin := by
      simp only [routeBOrientedTaylorRun, neg_neg, Z, Z', packet8RouteBReferencePhaseZeroTaylorRun,
        routeBTaylorSeed, packet8RouteBReferencePhaseZeroRun, packet8RouteBReferenceRun]

/-- The auxiliary scalar run is the oriented run with the amplitudes
negated. This transports the translation law to both marked sectors. -/
theorem routeBRestoredAuxiliary_prepared_covariant_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (j : ℕ) :
    let D := physicalKernelChart A false
    let Q := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c V hfin)).toPrimitive
    PhysicalT2SourceCovariant D.p (Q.sourcePrepared j) := by
  intro D Q
  change PhysicalT2SourceCovariant D.p ((routeBRestoreInitialOrdinaryQuartic A g
    (routeBPhaseZeroTaylorRun_negatedContacts A b g c V hfin)).toPrimitive.sourcePrepared j)
  rw [routeBPhaseZeroTaylorRun_negatedContacts_eq_oriented_neg]
  exact routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    A b g (-c) V hfin hV hRatio j

/-- In the auxiliary run used by the scalar Fourier comparison, the
empty-source raw sector uses the same restored C.3 bulk as the diagonal. -/
theorem routeBRestoredAuxiliary_ordinarySector_mass_of_bulkFiniteAt
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) {κ ρ : ℝ} (hρ : 0 ≤ ρ) :
    let D := physicalNativeShellChart A
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    let Q := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c V hfin)).toPrimitive
    let K := bulk D (fun _ => ν) g j
    let s := infraredScale D.shell j
    let row := correctionSectorRow (Q.sourcePrepared j) (fun i : Fin 0 => i.elim0) κ ρ s
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) → K.FiniteAt κ ρ s →
    Summable row ∧ (∑' y, row y) = (K.normAt κ ρ s).toReal := by
  intro D ν Q K s row hGuard hFin
  have hOrd : Q.sourcePrepared j [] = K.value := by
    as_aux_lemma =>
      have hQ : Q = (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A b g (-c) V hfin)).toPrimitive :=
        congrArg (fun X => (routeBRestoreInitialOrdinaryQuartic A g X).toPrimitive)
          (routeBPhaseZeroTaylorRun_negatedContacts_eq_oriented_neg A b g c V hfin)
      calc
        Q.sourcePrepared j [] = _ :=
          congrArg (fun (X : Item5PrimitivePrefix (physicalKernelChart A false)) =>
            X.sourcePrepared j []) hQ
        _ = K.value :=
          routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_bulk A b g (-c) V hfin hGuard j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  exact routeB_ordinaryCorrectionSector_mass_of_finiteAt K (Q.sourcePrepared j) hOrd hρ hs hFin

end TiltedIsing.Impl.RG.Packet3
