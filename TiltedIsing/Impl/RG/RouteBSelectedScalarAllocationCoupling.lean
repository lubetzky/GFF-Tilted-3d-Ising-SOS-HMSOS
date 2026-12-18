-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate

/-! # Exterior averaging commutes with coupling the ordered source colours -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The field permutation maps affect only the field coordinates, so the
coupling coefficients can be summed before or after exterior averaging. -/
theorem routeB_receiverAlternated_coupledWords
    (Y : SelectedPlaneWords) (c : Fin 3 → Bool → ℂ) :
    routeBReceiverAlternated (routeBScalarCoupledWords Y c) =
      routeBScalarCoupledWords (routeBReceiverAlternated Y) c := by
  classical
  funext f n β col
  ext E hE : 1
  have hMeas (π : Equiv.Perm (Fin f)) :
      Measurable (fun x : Pos f n => x ∘ Sum.map π.symm id) :=
    measurable_pi_iff.mpr fun l => measurable_pi_apply (Sum.map π.symm id l)
  simp only [routeBReceiverAlternated, routeBScalarCoupledWords, FunLike.coe_sum,
    Finset.sum_apply, VectorMeasure.smul_apply, VectorMeasure.map_apply _ (hMeas _) hE,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro π _
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
