-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderBBF
public import TiltedIsing.Impl.RG.SampledSourceMass
import TiltedIsing.Impl.Reference.LabelTupleInterchange
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Joint absolute summability of tested reference BBF rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped BigOperators

/-- A uniform bound on the absolute BBF mass of each ordered source word
gives joint summability against the actual lattice samples. The
factorial and the orientation sign are attached to the whole word.
This supplies the tested summability input for the allocation comparison. -/
theorem packet9RouteBReference_testedRows_summable_of_uniformBBFMass
    (D : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j m : ℕ) (v : ℂ)
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+) (C : ℝ) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D g { Z with source := -Z.source }).toPrimitive
    let row (e : Fin (m + 1) → CoefficientRgEdge) :=
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e)
    (∀ e, Summable (fun u => ‖row e u‖) ∧ (∑' u, ‖row e u‖) ≤ C) →
    Summable (fun p : Σ e : Fin (m + 1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length =>
      ‖(((m + 1).factorial : ℂ) * v * (-1 : ℂ) ^ (m + 1) *
        ∏ i, packet9LatticeProfiles a k i (p.1 i)) * row p.1 p.2‖) := by
  intro Z Q row hRow
  let B : ℂ := ((m + 1).factorial : ℂ) * v * (-1 : ℂ) ^ (m + 1)
  let A i e := packet9LatticeProfiles a k i e
  let price (e : Fin (m + 1) → CoefficientRgEdge) := ‖B‖ * ∏ i, ‖A i (e i)‖
  have hA (i : Fin (m + 1)) : Summable (fun e => ‖A i e‖) :=
    packet9_latticeProfile_summable (a i) k
  have hp : Summable price :=
    (Packet7R1.summable_prod_pi_of_summable (fun i e => ‖A i e‖) hA).mul_left ‖B‖
  have hPrice (e : Fin (m + 1) → CoefficientRgEdge) :
      ‖B * ∏ i, A i (e i)‖ = price e := by simp only [price, norm_mul, norm_prod]
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
  constructor
  · intro e
    simpa only [B, A, norm_mul] using (hRow e).1.mul_left ‖B * ∏ i, A i (e i)‖
  · apply (hp.mul_right C).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
    intro e
    change (∑' u, ‖(B * ∏ i, A i (e i)) * row e u‖) ≤ price e * C
    simp only [norm_mul (B * ∏ i, A i (e i)), hPrice, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hRow e).2 (by positivity)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
