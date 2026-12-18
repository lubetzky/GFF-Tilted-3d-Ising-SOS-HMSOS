-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareRootedWindow
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRawChart
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarExtend
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointMoments
import TiltedIsing.Impl.RG.FirstTreesPlanarTraversal
import Mathlib.Tactic

/-! # The actual bare one-edge state in the weighted running norm -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The original bare source has finite global spatial mass, with both
edge incidences kept in the tree length. A common finite window for each
finite set of output supports preserves the exterior-order signs
(the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem movingFirstStepBareSingleEdge_rootedMass_le
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (a : ℝ) (ha : 0 ≤ a) (haC : 2 * a ≤ C.externalExponent) :
    let b := torusFirstTreesBulkOccurrence E.val.1
    let w := torusFirstTreesBulkOccurrence E.val.2
    let I := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty}
    (∑' S : I, ENNReal.ofReal (‖movingFirstStepBareSingleEdge A β ξ K q L M sites E S.val‖ *
      Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
      ENNReal.ofReal (‖rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val‖ *
        (Real.exp (2 * a * occurrenceEdgeCost b w) * ((2 * Real.exp (2 * a) * C.externalMass)) ^ 2)) := by
  intro b w I
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro V
  obtain ⟨d, hd⟩ := torusFirstTrees_bulkFiniteOutputs_inWindow sites (V.image Subtype.val) (by
    intro S hS
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hS
    exact U.property.1)
  let mark (S : I) := firstTreeWindowLabels sites d S.val
  let P := firstTreeWindowOutput sites d
  have hin (S : I) (hS : S ∈ V) : S.val ⊆ firstTreeWindowSupport sites d :=
    hd S.val (Finset.mem_image_of_mem Subtype.val hS)
  have himage (S : I) (hS : S ∈ V) : (mark S).image P = S.val :=
    firstTreeWindowLabels_image sites d S.val (hin S hS)
  have hinj (S : I) (hS : S ∈ V) (U : I) (hU : U ∈ V) (he : mark S = mark U) : S = U := by
    apply Subtype.ext
    rw [← himage S hS, ← himage U hU, he]
  have hb := torusFirstTrees_movingMarkedPlanarTerm_singleton_rootedWindow_le
    A β ξ K q L M 1 zero_le_one E sites d (V.image mark) (by
      intro U hU
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
      exact Finset.Nonempty.of_image ((himage S hS).symm ▸ S.property.2)) a ha haC
  dsimp only at hb
  simp only [one_mul] at hb
  have hb' := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
    Finset.sum_image hinj] at hb'
  refine le_of_eq_of_le (Finset.sum_congr rfl fun S hS => ?_) hb'
  let k := firstTreeSupportWindowSize sites S.val
  let planar (n : ℕ) := torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E
    (firstTreeWindowSite sites n) (firstTreeWindowLabels sites n S.val)
    ⟨0, fun _ => .inr E⟩
  have he : planar k = planar d :=
    torusFirstTrees_movingMarkedPlanarTerm_extend A β ξ K q L M 1 E sites
      (firstTreeSupportWindowSize_le sites d S.val (hin S hS)) S.val
      (firstTreePhysicalSupport_subset_window sites S.val S.property.1) _
  have hsign : ‖initialEndpoint_supportSign sites S.val‖ = 1 := by
    have hi : Function.Injective (initialEndpoint_windowTuple sites k (firstTreeWindowLabels sites k S.val)) :=
      (firstTreeWindowOutput_injective sites k).comp (Finset.orderEmbOfFin _ rfl).injective
    obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ hi
    unfold initialEndpoint_supportSign
    change ‖initialEndpoint_orderingSign (initialEndpoint_windowTuple sites k
      (firstTreeWindowLabels sites k S.val))‖ = 1
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hbare : movingFirstStepBareSingleEdge A β ξ K q L M sites E S.val =
      initialEndpoint_supportSign sites S.val * planar k := by
    simp only [movingFirstStepBareSingleEdge, ite_eq_left S.property.1]
    rfl
  rw [hbare, norm_mul, hsign, one_mul, he]
  change ENNReal.ofReal (‖planar d‖ * Real.exp (a * anchoredTreeLength
    (torusFirstTreesSourceOccurrenceSupport E ∪ S.val))) =
    ENNReal.ofReal (‖planar d‖ * Real.exp (a * anchoredTreeLength
    (torusFirstTreesSourceOccurrenceSupport E ∪ (mark S).image P)))
  rw [himage S hS]

/-- The bare state itself lies in the running weighted remainder space.
Half the spatial exponent pays the first localization moment
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem movingFirstStepBareSingleEdge_memLp
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ)
    {κ ρ s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1/2)
    (hκs : κ * Real.sqrt s ≤ C.externalExponent / 4) :
    ∃ free : SourceRGRawSourceSpace,
      (∀ i, free i = torusFirstTrees_sourceRootedRawCoordinate E
        (movingFirstStepBareSingleEdge A β ξ K q L M sites E) p κ ρ s i) ∧
      ‖free‖ ≤ (1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
        (Real.exp (2 * C.externalExponent) * (2 * Real.exp C.externalExponent * C.externalMass) ^ 2) := by
  let a := C.externalExponent / 2
  let b := C.externalExponent / 4
  let bare := movingFirstStepBareSingleEdge A β ξ K q L M sites E
  let I := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty}
  let length (S : I) := anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)
  let budget := 1 + 2 * (2 / b ^ 2)
  have ha : 0 ≤ a := div_nonneg C.externalExponent_pos.le (by norm_num)
  have hb : 0 < b := div_pos C.externalExponent_pos (by norm_num)
  have hba : b + b = a := by dsimp [a, b]; ring
  have hbudget : 0 ≤ budget := by dsimp [budget]; positivity
  let cap := Real.exp (2 * C.externalExponent) * (2 * Real.exp C.externalExponent * C.externalMass) ^ 2
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have haC : 2 * a = C.externalExponent := by dsimp [a]; ring
  have hglobal := movingFirstStepBareSingleEdge_rootedMass_le A β ξ K q L M sites E a ha haC.le
  dsimp only at hglobal
  rw [haC] at hglobal
  have hweight : ‖rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val‖ ≤ 1 :=
    rgPlanarBerezinEdgeCoefficient_norm_le_one K.weights (fun _ => 1) (by simp) E.val
  have hcost : occurrenceEdgeCost (torusFirstTreesBulkOccurrence E.val.1)
      (torusFirstTreesBulkOccurrence E.val.2) ≤ 2 := by
    simpa only [firstTreeOccurrenceEdgeCost_eq, firstTreeOccurrencePosition, torusFirstTrees_bulkOccurrence_coordinate_eq_planar] using
      firstTreePlanarOccurrence_edge_bound E.property.1
  have hmass : (∑' S : I, ENNReal.ofReal (‖bare S.val‖ * Real.exp (a * length S))) ≤
      ENNReal.ofReal cap := by
    apply hglobal.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 1 * (Real.exp (C.externalExponent * occurrenceEdgeCost
          (torusFirstTreesBulkOccurrence E.val.1) (torusFirstTreesBulkOccurrence E.val.2)) *
            (2 * Real.exp C.externalExponent * C.externalMass) ^ 2) :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
      _ ≤ cap := by
        rw [one_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply Real.exp_le_exp.mpr
        simpa only [mul_comm 2 C.externalExponent] using
          mul_le_mul_of_nonneg_left hcost C.externalExponent_pos.le
  have hweighted :
      (∑' S : I, ENNReal.ofReal (‖bare S.val‖ * ((1 + 2 * length S ^ 2) *
        Real.exp (b * length S)))) ≤ ENNReal.ofReal budget *
          ∑' S : I, ENNReal.ofReal (‖bare S.val‖ * Real.exp (a * length S)) := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro S
    have hS : (torusFirstTreesSourceOccurrenceSupport E ∪ S.val).Nonempty :=
      ⟨torusFirstTreesBulkOccurrence E.val.1, Finset.mem_union_left _
        (by simp [torusFirstTreesSourceOccurrenceSupport])⟩
    obtain ⟨G, _, hG, _⟩ := anchoredTreeLength_attains_minimum _ hS
    have hn : 0 ≤ length S := by
      change 0 ≤ anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)
      rw [hG]
      apply Finset.sum_nonneg
      intro edge _
      induction edge using Sym2.inductionOn
      exact Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_mul hbudget]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm budget]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hpow := initialEndpoint_weightedMoment 2 b b (length S) hb hn
    rw [hba] at hpow
    have he : Real.exp (b * length S) ≤ Real.exp (a * length S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hn)
    calc
      _ = Real.exp (b * length S) + 2 * (length S ^ 2 * Real.exp (b * length S)) := by ring
      _ ≤ Real.exp (a * length S) + 2 * ((2 / b ^ 2) * Real.exp (a * length S)) :=
        add_le_add he (mul_le_mul_of_nonneg_left (by simpa using hpow) (by norm_num))
      _ = _ := by dsimp [budget]; ring
  have hraw : torusFirstTrees_sourceRootedRawMass E bare p κ ρ s ≤ ENNReal.ofReal (budget * cap) := by
    rw [ENNReal.ofReal_mul hbudget]
    exact ((torusFirstTrees_sourceRootedRawMass_le_of_supportMass E bare p hs hs₁
      hκ hρ hρ₁ hκs).trans hweighted).trans (mul_le_mul_of_nonneg_left hmass bot_le)
  obtain ⟨free, hfree, hnorm⟩ :=
    torusFirstTrees_sourceRootedRawCoordinate_memLp_of_mass E bare p hρ hs.le
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw)
  refine ⟨free, hfree, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hbudget hcap)).mp (hnorm.le.trans hraw)

end TiltedIsing.Impl.RG
