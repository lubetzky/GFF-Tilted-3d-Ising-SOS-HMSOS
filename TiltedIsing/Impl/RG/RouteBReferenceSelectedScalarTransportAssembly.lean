-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarOrderTransport

/-! # The selected scalar receiver from transported connected orders -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The prepared allocation comparison supplies the lattice value.
The plane transport compares signed sums at each connected order,
allowing field permutations to change the colour datum within that order. -/
theorem routeB_selectedScalarOccurrenceFourier_of_preparedAllocations_and_orderTransport
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (c : Fin 3 → Bool → ℂ) (U : State)
    {K : KernelChart} (Q : Item5PrescribedExpansion K) (hκ : 0 ≤ κ)
    (B : ℕ → SelectedPlaneWords) :
    let R j := receiverWords D g c j (U j)
    let row j col o := selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
    let key (o : SelectedP180ShapeHistory) :
        Σ n : ℕ, SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) :=
      ⟨o.1.r, packet9RouteBVacuumDatum o.1, fun l => (o.1.sourceSlots l).1⟩
    let test (q : ReferenceSamplingPlane) (j : ℕ) (col : Colour)
        (W : SelectedPlaneWords) (o : SelectedP180ShapeHistory) :=
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o]
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j col E, MeasurableSet E → HasSum (fun o => row j col o E) (U j 0 2 Fin.elim0 col E)) →
    (∀ j (i t : Fin 3), Summable (fun y : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
        [(0,i),(-y.1,t)] y.2‖)) →
    (∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      let e (z : Pt) : SourceWord := [(0,i),(-z,t)]
      ∀ n (d : SourceRGVacuumColorDatum (n+1)) (owner : Fin 2 → Fin (n+1)),
        (∑' o : {o // key o = ⟨n,d,owner⟩}, test q j ![i,t] (B j) o.val) =
          ∑' z, heightTestPhase (packet8ReflInv k) (-z) * 2 *
            ((((n+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
              ∏ l, (((subword (e z) owner l).length.factorial : ℕ) : ℂ)) *
              sourceRGVacuumContraction (Q.toPrimitive.paired j) (n+1) d
                (fun l => Q.toPrimitive.sourcePrepared j (subword (e z) owner l)))) →
    (hTransport : ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      ∀ n : ℕ,
        (∑' o : {o : SelectedP180ShapeHistory // o.1.r = n}, test q j ![i,t] (R j) o.val) =
          ∑' a : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)),
            ∑' o : {o // key o = ⟨n,a.1,a.2⟩}, test q j ![i,t] (B j) o.val) →
    RouteBSelectedScalarOccurrenceFourier D g r c U Q := by
  intro R row key test hRows hScalar hMass hPrepared hTransport
  refine routeB_selectedScalarOccurrenceFourier_of_orderSums D g κ r c U Q hκ hRows hScalar hMass ?_
  intro j i t p hp k q n
  rw [routeB_item5OrderFourier_eq_allocations_of_summable Q j i t k n (hMass j i t)]
  exact (hTransport j i t p hp n).trans
    (tsum_congr fun a => hPrepared j i t p hp n a.1 a.2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
