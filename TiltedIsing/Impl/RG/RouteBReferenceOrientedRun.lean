-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroRun
public import TiltedIsing.Impl.RG.RouteBSourceScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Route B source orientation in the phase-zero gauge -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The reference run applies the reversal of source field order at each
marked UV occurrence. The prescribed contacts use the native amplitude. -/
@[expose] noncomputable def routeBOrientedTaylorRun
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation univ) ≠ ⊤) :
    Item5PrescribedExpansion (physicalKernelChart A false) :=
  { packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin with
    initial := (packet8RouteBReferencePhaseZeroTaylorRun A b g (-c) V hfin).initial }

/-- At shell zero the marked preparation uses the oriented endpoint. The
initial prescribed contact has no effect at this shell. -/
theorem routeBOrientedTaylorRun_prepared_zero
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0 =
    (packet8RouteBReferencePhaseZeroTaylorRun A b g (-c) V hfin).toPrimitive.sourcePrepared 0 := by
  funext u
  rw [Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint _ rfl,
    Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint _ rfl]
  cases u <;> rfl

/-- The endpoint orientation acts by the number of marked occurrences. -/
theorem routeBOrientedTaylorRun_initial
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    (routeBOrientedTaylorRun A b g c V hfin).initial =
      routeBSourceEndpoint (-1)
        (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).initial := by
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  funext e n a x
  let d := (-1 : ℂ) ^ (e.2.length + 1)
  have ho (l : Fin n → JetLeg) (y : Fin n → Pt) :
      routeBReferencePhaseZeroOrderedSource G b g (-c) W e n l y =
        d * routeBReferencePhaseZeroOrderedSource G b g c W e n l y := by
    unfold routeBReferencePhaseZeroOrderedSource
    split_ifs <;> try exact (mul_zero _).symm
    simp only [Pi.neg_apply, neg_div, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
      List.length_cons, mul_assoc, ← Finset.mul_sum, d]
    ring
  have hs : routeBReferencePhaseZeroSource G b g (-c) W e n a x =
      d * routeBReferencePhaseZeroSource G b g c W e n a x := by
    simp only [routeBReferencePhaseZeroSource, routeBSourceEndpoint, one_pow, one_mul]
    split
    · simp only [jetAntisymmetrize, ho, mul_left_comm _ d, ← Finset.mul_sum]
    · exact (mul_zero _).symm
  change _ * (_ * routeBReferencePhaseZeroSource G b g (-c) W e n a x) =
    if e.2.length ≤ 1 then d * (_ * (_ * routeBReferencePhaseZeroSource G b g c W e n a x)) else 0
  rw [hs]
  split
  · ring
  · rename_i h
    simp [routeBReferencePhaseZeroSource, routeBSourceEndpoint, h]

/-- Two marked occurrences cancel the overall sign under simultaneous
reversal of the endpoint and the prescribed contacts. -/
theorem routeBOrientedTaylorRun_pair
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e f : CoefficientRgEdge) :
    let Z := packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin
    let Q := { Z with source := -Z.source }
    (routeBOrientedTaylorRun A b g c V hfin).connectedOutput j [e, f] =
      Q.connectedOutput j [e, f] := by
  intro Z Q
  have hs : Z.source = (Q.routeBScale (-1)).source := by
    funext t a u v
    change Z.source t a u v = (-1 : ℂ) * (-Z.source t a u v)
    ring
  have he : routeBOrientedTaylorRun A b g c V hfin = Q.routeBScale (-1) := by
    let update (I : PosWord → Raw) (S : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :=
      { Z with initial := I, source := S }
    exact congrArg₂ update (routeBOrientedTaylorRun_initial A b g c V hfin) hs
  rw [he, Q.routeBScale_connectedOutput (-1) j [e, f] (by simp) (by simp)]
  funext n a x
  norm_num

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
