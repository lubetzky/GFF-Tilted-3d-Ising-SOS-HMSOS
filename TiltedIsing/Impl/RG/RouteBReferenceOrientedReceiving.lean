-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedRun
public import TiltedIsing.Impl.RG.RouteBReferenceGroupedScalarFourier
public import TiltedIsing.Impl.RG.RouteBReferenceReceiverScalar
import TiltedIsing.Impl.RG.RouteBReferenceTaylorConsumers

/-! # Sign transport in the Route B pair comparison -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The auxiliary receiving run uses the phase-zero UV coefficients
and reverses each prescribed singleton contact. -/
@[expose] noncomputable def routeBPhaseZeroTaylorRun_negatedContacts
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      W f m hf χ α r).variation univ) ≠ ⊤) :
    Item5PrescribedExpansion (physicalKernelChart A false) :=
  let Z := packet8RouteBReferencePhaseZeroTaylorRun A b g c W hfin
  { Z with source := -Z.source }

/-- The pinned pair kernels agree at every displacement and receiving
depth, with the same normalization of the two labelled sources. -/
theorem routeBOrientedTaylorRun_item5Kernel_eq_negatedContacts
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (j : ℕ) (i t : Fin 3) :
    p180Item5Kernel v (routeBOrientedTaylorRun A b g c W hfin) j i t =
      p180Item5Kernel v (routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin) j i t := by
  funext z
  let Q := routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin
  have h : (routeBOrientedTaylorRun A b g c W hfin).connectedOutput j [(0, i), (-z, t)] =
      Q.connectedOutput j [(0, i), (-z, t)] :=
    routeBOrientedTaylorRun_pair A b g c W hfin j (0, i) (-z, t)
  let col : Fin 2 → Fin 3 := ![i, t]
  have hWord : List.ofFn (![(0, col 0), (-z, col 1)] : Fin 2 → CoefficientRgEdge) =
      [(0, i), (-z, t)] := by
    simp [List.ofFn_succ, col]
  unfold p180Item5Kernel p180Item5Pair
  rw [hWord, h]

/-- The comparison can use the polarized contractions of the auxiliary
run at every depth, including both split and double allocations. -/
theorem routeBOrientedTaylorRun_item5Kernel_eq_polarized_contractions
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (j : ℕ) (i t : Fin 3) (z : ℤ × ℤ) :
    let Q := routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin
    let e := List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge)
    let B (w : SourceWord) : Raw :=
      fun n a x => (w.length.factorial : ℂ) * Q.toPrimitive.sourcePrepared j w n a x
    p180Item5Kernel v (routeBOrientedTaylorRun A b g c W hfin) j i t z = v *
      (∑' k : ℕ, ∑' d : SourceRGVacuumColorDatum (k+1), ((k+1).factorial : ℂ)⁻¹ *
        ∑ owner : Fin e.length → Fin (k+1),
          sourceRGVacuumContraction (Q.toPrimitive.paired j) (k+1) d
            (fun l => B (subword e owner l))) := by
  intro Q e B
  rw [routeBOrientedTaylorRun_item5Kernel_eq_negatedContacts]
  exact p180Item5Kernel_eq_polarized_contractions v Q j i t z

/-- The signed transport commutes with the lattice Fourier multiplier
at each native momentum. -/
theorem routeBOrientedTaylorRun_item5Plane_eq_negatedContacts
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) :
    p180Item5Plane v (routeBOrientedTaylorRun A b g c W hfin) =
      p180Item5Plane v (routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin) := by
  funext j i t k
  unfold p180Item5Plane
  rw [routeBOrientedTaylorRun_item5Kernel_eq_negatedContacts]

/-- The localized scalar comparison can identify the signed occurrence
sum against the auxiliary polarized contractions. The resulting
band readout is on the same receiver and the oriented Item 5 run. -/
theorem routeBOrientedTaylorRun_fullReadout_of_localizedReceiver_and_shapeFourier
    (A : AdaptedInfraredCutoffData) (b g κ r : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (V : State)
    (hκ : 0 ≤ κ) (hFinite : ∀ j col, IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation) :
    let D := physicalNativeShellChart A
    let cPlane (i : Fin 3) (χ : Bool) :=
      c i (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let R j := receiverWords D g cPlane j (V j)
    let Q := routeBPhaseZeroTaylorRun_negatedContacts A b g c W hfin
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory =>
        selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
        (V j 0 2 Fin.elim0 col E)) →
    (∀ j i t (p : Pl), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      HasSum (fun d : SelectedP180ScalarShape => ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, packet8ForwardPhase q (displacement D x)
          ∂[Bmul; selectedPlaneOccurrenceRow d D g j (R j) ![i,t] (.inr 1)])
        (p180Item5Plane v Q j i t k)) →
    P180FullReadout D V r (p180Item5Plane v (routeBOrientedTaylorRun A b g c W hfin)) := by
  intro D cPlane R Q hRows hStep hFourier
  rw [routeBOrientedTaylorRun_item5Plane_eq_negatedContacts]
  exact routeBFullReadout_of_localizedReceiver_and_shapeFourier D g κ r cPlane V
    v Q hκ hFinite hRows hStep hFourier

/-- The UV-first scalar exit on the same state gives the oriented
plane test once its band readout has been identified using the
auxiliary contractions. -/
theorem routeBOrientedTaylorRun_planeIdentity_of_receiverScalarExit_and_auxiliaryReadout
    (A : AdaptedInfraredCutoffData) (b g ρ r : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (V : State) (hrρ : r ≤ ρ) :
    let D := physicalNativeShellChart A
    let c (i : Fin 3) (χ : Bool) :=
      cL i (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let Q := routeBPhaseZeroTaylorRun_negatedContacts A b g cL W hfin
    (∀ a : PlaneContract.Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := PlaneContract.coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := V j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∑ col : PlaneContract.Colour, ∫ᵛ x,
            (∫ z : Pl, a 0 (col 0) (z + PlaneContract.displacement D x) * a 1 (col 1) z)
            ∂[Bmul; μ col]) →
    P180FullReadout D V r (p180Item5Plane v Q) →
    Packet8F54PlaneIdentity D g r c v (routeBOrientedTaylorRun A b g cL W hfin) := by
  intro D c Q hExit hRead
  refine packet8F54PlaneIdentity_of_receiverScalarExit_and_fullReadout hrρ v _ hExit ?_
  rw [routeBOrientedTaylorRun_item5Plane_eq_negatedContacts]
  exact hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
