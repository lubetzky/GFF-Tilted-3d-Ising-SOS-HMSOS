-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetVertexWindow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding

/-! # The fixed native forest comparison at derivative-labelled receivers -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical

/-- In the original endpoint and receiving-slot order, append the ordered
receiving factors to the BBF endpoint product. The forest and its grouped
residual determinant are kept on the original occurrences. -/
theorem uvFieldOuterBBFProduct_mul_receivers
    {V : Type*} [Fintype V] [LinearOrder V] {q ne d : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint : Fin ne → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) (receive : Fin d → ℂ) :
    outerBBFProduct S b w h sign endpoint C * (∏ j, receive j) =
      outerBBFProduct S b w h sign (Fin.append endpoint receive) C := by
  simp only [outerBBFProduct, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-- At a matched native history, subtract the principal row with the
same forest and the same ordered derivative slots. The first changes
include the receiving factors, selected lines and grouped residual columns.
This identity is prior to any absolute value, projection, or length cut. -/
theorem uvFieldOuterBBFProduct_sub_eq_sameTree_firstChanges
    {V : Type*} [Fintype V] [LinearOrder V] {q ne d : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint principalEndpoint : Fin ne → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ)
    (receive receive₀ : Fin d → ℂ) :
    outerBBFProduct S b w h sign endpoint C * (∏ j, receive j) -
        outerBBFProduct S b w h sign principalEndpoint C₀ * (∏ j, receive₀ j) =
      ∑ j, outerBBFFirstChange S b w h sign
        (Fin.append endpoint receive) (Fin.append principalEndpoint receive₀) C C₀ j := by
  rw [uvFieldOuterBBFProduct_mul_receivers, uvFieldOuterBBFProduct_mul_receivers]
  exact outerBBFProduct_sub_eq_sum_firstChanges S hS b w h sign
    (Fin.append endpoint receive) (Fin.append principalEndpoint receive₀) C C₀

/-- Read back the native signed BBF factor with the derivative receivers
attached to that history. The principal covariance can then be supplied
on occurrences of this same history, allowing distinct lifts for two
occurrences at one quotient site. -/
theorem uvFieldNativeAllocatedRow_eq_sameTreeProduct
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {k n : ℕ} (h : PhysicalTorusOuterHistory
      ((∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (receive : Fin (physicalT3OuterEmittedDegree h) → ℂ) :
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let endpoint (i : Fin k) :=
      physicalTorusOuterAmplitude F β ξ hT cut y
        (torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0) (h.1 i)
    let hist := h.2.2.2.1.val
    let sign := (k.factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h Fin.elim0 *
        (∏ j, receive j) =
      outerBBFProduct h.2.2.1.val f.blackVertex f.whiteVertex hist sign
        (Fin.append endpoint receive) (C.submatrix b w) := by
  intro word label role f b w endpoint hist sign
  have hFactor :
      physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h Fin.elim0 =
        outerBBFProduct h.2.2.1.val f.blackVertex f.whiteVertex hist sign endpoint
          (C.submatrix b w) := by
    simp only [physicalT3OuterAllocatedBBFFactor, sourceAllocatedDirections, List.ofFn_zero,
      List.filterMap_nil, sourceDirectionalDerivative,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, f, b, w, sign, endpoint, hist, word, label, role]
  rw [hFactor]
  exact uvFieldOuterBBFProduct_mul_receivers _ _ _ _ _ _ _ receive

end TiltedIsing.Impl.RG.Packet3
