-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows

/-! # Signed ordered scalar exit of the sampled reference run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

/-- The signed terms of the reference scalar exit can be summed first
within each ordered tuple of edges. This keeps the original arity,
colour, allocation, position and residual cofactor up to the outer sum.
The sign and source factorial are paid once on the complete word. -/
theorem packet9RouteBReferenceAllOrderBBF_hasSum
    (D : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j m : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (v : ℂ) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D g { Z with source := -Z.source }).toPrimitive
    let P := packet9RouteBReferenceAllOrderRun D b g c V hfin
    let I := Σ e : Fin (m + 1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let tested (p : I) :=
      (((m + 1).factorial : ℂ) * v * (-1 : ℂ) ^ (m + 1) * ∏ i, A i (p.1 i)) *
        bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn p.1) p.2
    let ordered (e : Fin (m + 1) → CoefficientRgEdge) :=
      ((m + 1).factorial : ℂ) * v *
        P.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)
    (∀ e : Fin (m + 1) → CoefficientRgEdge,
      Summable (fun u => ‖bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e) u‖)) →
    Summable (fun p : I => ‖tested p‖) →
    HasSum tested (∑' e, ordered e) ∧ HasSum ordered (∑' p, tested p) := by
  intro Z Q P I tested ordered hword htotal
  have hFiber (e : Fin (m + 1) → CoefficientRgEdge) :
      HasSum (fun u => tested ⟨e, u⟩) (ordered e) := by
    have he : List.ofFn e ≠ [] := by simp [List.ofFn_succ]
    have hs := (bulkVacuumBBFRows_hasSum_of_summable (Q.paired j) (Q.sourcePrepared j)
      he (hword e)).mul_left
        (((m + 1).factorial : ℂ) * v * (-1 : ℂ) ^ (m + 1) * ∏ i, A i (e i))
    have hP := congrFun (congrFun (congrFun
      (packet9RouteBReferenceAllOrderRun_connectedOutput D b g c V hfin j (List.ofFn e) he)
        0) Fin.elim0) Fin.elim0
    change P.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 = _ at hP
    change HasSum _ (((m + 1).factorial : ℂ) * v *
      P.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i))
    rw [List.length_ofFn] at hP
    rw [hP]
    convert hs using 1
    change _ * ((-1 : ℂ) ^ (m + 1) * connectedScalar (Q.paired j) (Q.sourcePrepared j)
      (List.ofFn e)) * _ = _ * connectedScalar (Q.paired j) (Q.sourcePrepared j) (List.ofFn e)
    ring
  have hOrdered := htotal.of_norm.hasSum.sigma hFiber
  refine ⟨?_, hOrdered⟩
  rw [hOrdered.tsum_eq]
  exact htotal.of_norm.hasSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
