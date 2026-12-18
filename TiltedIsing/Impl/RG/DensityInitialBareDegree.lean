-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareDegree
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie

/-! # Quadratic support of the bare initial density source -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The actual signed bare singleton remains quadratic after the ordered
Fermi lift and zero-jet embedding. This is the support condition for the
vanishing unary correction at positive external degree. -/
theorem movingFirstStepBareSingleEdge_zeroJetRaw_eq_zero_of_degree
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ)
    {n : ℕ} (hn : n ≠ 2) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    coefficientRgZeroJetRaw
      (coefficientRgTorusFirstStepOrderedBulkKernel (movingFirstStepBareSingleEdge D β ξ K q L M sites E) p)
      n α x = 0 := by
  classical
  letI : DecidableEq FieldOccurrence := (inferInstance : LinearOrder FieldOccurrence).toDecidableEq
  unfold coefficientRgZeroJetRaw
  split_ifs with h
  case neg => rfl
  unfold coefficientRgTorusFirstStepOrderedBulkKernel
  let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
  let V := movingFirstStepBareSingleEdge D β ξ K q L M sites E
  have hz : initialEndpoint_orderedSupport V v = 0 := by
    by_cases hv : Function.Injective v
    · unfold initialEndpoint_orderedSupport
      apply mul_eq_zero_of_right
      refine movingFirstStepBareSingleEdge_eq_zero_of_card D β ξ K q L M sites E _ ?_ ?_
      · apply Finset.card_pos.mp
        rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
        exact lt_of_lt_of_le (by decide) h.1
      · rwa [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    · exact initialEndpoint_orderedSupport_repeated V v hv
  change initialEndpoint_orderedSupport V v * infraredFermiPhase p (fun i => (α i).1) x = 0
  rw [hz, zero_mul]

end TiltedIsing.Impl.RG
