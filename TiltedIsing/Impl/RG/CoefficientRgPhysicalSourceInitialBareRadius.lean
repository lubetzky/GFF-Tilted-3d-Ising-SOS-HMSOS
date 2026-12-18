-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareGlobal
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareDegree
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDerivative
import Mathlib.Tactic

/-! # Rescale the bare source to the running degree weight -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The bare first-step coefficient is quadratic, so increasing the running
degree radius changes its initial norm by at most the quadratic factor.
This preserves the centered coordinates of the same physical edge
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem movingFirstStepBareSingleEdge_memLp_of_radius
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ)
    {κ ρ s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ)
    (hκs : κ * Real.sqrt s ≤ C.externalExponent / 4) :
    ∃ free : SourceRGRawSourceSpace,
      (∀ i, free i = torusFirstTrees_sourceRootedRawCoordinate E
        (movingFirstStepBareSingleEdge A β ξ K q L M sites E) p κ ρ s i) ∧
      ‖free‖ ≤ (2 * ρ) ^ 2 * ((1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
        (Real.exp (2 * C.externalExponent) * (2 * Real.exp C.externalExponent * C.externalMass) ^ 2)) := by
  classical
  obtain ⟨base, hbase, hnorm⟩ := movingFirstStepBareSingleEdge_memLp A β ξ K q L M sites E p
    hs hs₁ hκ (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hκs
  refine ⟨(((2 * ρ) ^ 2 : ℝ) : ℂ) • base, ?_, ?_⟩
  · intro i
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hbase]
    dsimp only [torusFirstTrees_sourceRootedRawCoordinate]
    let n := 2 * i.1 + 2
    let α := i.2.1
    let x := fun j => i.2.2 j + (-(firstTreePlanarOccurrence E.val.1).2)
    let bare := movingFirstStepBareSingleEdge A β ξ K q L M sites E
    by_cases hn : n = 2
    · have hscale : (2 * ρ) ^ 2 * sourceRGRawAnchoredRemainderWeight 0 κ (1 / 2) s i =
          sourceRGRawAnchoredRemainderWeight 0 κ ρ s i := by
        unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight sourceRGRawSourceWeight
        simp only [← show n = 2 * i.1 + 2 from rfl, hn]
        split <;> ring
      rw [← mul_assoc, ← Complex.ofReal_mul, hscale]
    · suffices hz : coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare p) n α x = 0 by
        change _ * (_ * coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare p) n α x) =
          _ * coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare p) n α x
        simp [hz]
      unfold coefficientRgZeroJetRaw
      split_ifs
      · apply norm_eq_zero.mp
        rw [coefficientRgTorusFirstStepOrderedBulkKernel_eq_reflected, initialEndpoint_fermiKernel_norm]
        let v := initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -x j)
        change (if Function.Injective v then ‖bare (Finset.univ.image v)‖ else 0) = 0
        split_ifs with hv
        · have hS : (Finset.univ.image v).Nonempty :=
            ⟨v ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          have hcard : (Finset.univ.image v).card ≠ 2 := by
            simpa only [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin] using hn
          rw [show bare (Finset.univ.image v) = 0 from
            movingFirstStepBareSingleEdge_eq_zero_of_card A β ξ K q L M sites E _ hS hcard,
            norm_zero]
        · rfl
      · rfl
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)

end TiltedIsing.Impl.RG
