-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingGlobalDefect
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputBall
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarExtend
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarScale

/-! # Source-rooted mass on the bulk physical support carrier -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- The two marked-edge incidences as physical exterior coordinates. -/
@[expose] noncomputable def torusFirstTreesSourceOccurrenceSupport
    (E : TorusFirstTreesPlanarSourceEdge) : Finset FieldOccurrence :=
  {torusFirstTreesBulkOccurrence E.val.1, torusFirstTreesBulkOccurrence E.val.2}

/-- A bound in every finite exterior window gives the global source-rooted
weighted estimate for the actual signed edge-source kernel minus its
bare term. Both coefficients are transported through the same physical
support sign (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem movingFirstStepBulkKernel_singleEdge_sourceRootedDefectMass_le_of_window
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (R : ℝ) (hR : 0 < R)
    (hsum : MovingFirstStepSourceDoubleSummable Q K L M sites q R {E.toFirstSourceEdge})
    (a c : ℝ) (hc : 0 ≤ c) (B : ℝ≥0∞) :
    (∀ d (H : Finset (Fin (2*d))) (V : Finset (Finset (Fin (2*d)))),
      let site := firstTreeWindowSite sites d
      let planar U := torusFirstTreesMovingMarkedPlanarTerm D β ξ K q L M c E site U
      H.image (torusFirstTreesMovingPhysicalOutput site) = {E.val.1, E.val.2} →
      (∀ U ∈ V, U.Nonempty) →
      (∑ U ∈ V, ENNReal.ofReal (‖(∑' i, planar U i) - planar U ⟨0, fun _ => .inr E⟩‖ *
        Real.exp (a * anchoredTreeLength ((H ∪ U).image (firstTreeWindowOutput sites d))))) ≤ B) →
    (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal (‖movingFirstStepBulkKernel Q K L M sites q S.val
          (Finsupp.single E.toFirstSourceEdge 1) -
        movingFirstStepBareSingleEdge D β ξ K q L M sites E S.val‖ * c^S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤ B := by
  intro hwin
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro V
  let I := {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty}
  let edges := torusFirstTreesSourceOccurrenceSupport E
  let all := insert edges (V.image Subtype.val)
  have hedge : FirstTreePhysicalSupport edges := by
    intro x hx
    simp only [edges, torusFirstTreesSourceOccurrenceSupport, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact torusFirstTrees_bulkOccurrence_physical _
  obtain ⟨d, hd⟩ := torusFirstTrees_bulkFiniteOutputs_inWindow sites all (by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hedge
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
      exact u.property.1)
  let mark (S : I) := firstTreeWindowLabels sites d S.val
  let P := firstTreeWindowOutput sites d
  let site := firstTreeWindowSite sites d
  have hin (S : I) (hS : S ∈ V) : S.val ⊆ firstTreeWindowSupport sites d :=
    hd S.val (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hS))
  have himage (S : I) (hS : S ∈ V) : (mark S).image P = S.val :=
    firstTreeWindowLabels_image sites d S.val (hin S hS)
  have hinj (S : I) (hS : S ∈ V) (U : I) (hU : U ∈ V) (he : mark S = mark U) : S = U := by
    apply Subtype.ext
    rw [← himage S hS, ← himage U hU, he]
  let H := firstTreeWindowLabels sites d edges
  have himageH : H.image P = edges :=
    firstTreeWindowLabels_image sites d edges (hd edges (Finset.mem_insert_self _ _))
  have hH : H.image (torusFirstTreesMovingPhysicalOutput site) = {E.val.1, E.val.2} := by
    have he : torusFirstTreesMovingPhysicalOutput site = torusFirstTreesBulkField ∘ P :=
      torusFirstTrees_bulkOutput_window sites d
    rw [he, ← Finset.image_image, himageH]
    simp only [edges, torusFirstTreesSourceOccurrenceSupport, Finset.image_insert,
      Finset.image_singleton, torusFirstTrees_bulkField_occurrence]
  have hb := hwin d H (V.image mark) hH (by
    intro U hU
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
    exact Finset.image_nonempty.mp ((himage S hS).symm ▸ S.property.2))
  rw [Finset.sum_image hinj] at hb
  refine le_of_eq_of_le (Finset.sum_congr rfl fun S hS => ?_) hb
  let k := firstTreeSupportWindowSize sites S.val
  have hsize : k ≤ d := firstTreeSupportWindowSize_le sites d S.val (hin S hS)
  let planar (n : ℕ) := torusFirstTreesMovingMarkedPlanarTerm D β ξ K q L M 1 E
    (firstTreeWindowSite sites n) (firstTreeWindowLabels sites n S.val)
  have he (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) : planar k i = planar d i :=
    torusFirstTrees_movingMarkedPlanarTerm_extend D β ξ K q L M 1 E sites hsize S.val
      (firstTreePhysicalSupport_subset_window sites S.val S.property.1) i
  have hk := movingFirstStepBulkKernel_singleEdge_eq_planarMarkedSum_of_doubleSummable
    Q K q L M sites E R hR hsum S.val S.property.1
  let bare : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput := ⟨0, fun _ => .inr E⟩
  change movingFirstStepBulkKernel Q K L M sites q S.val (Finsupp.single E.toFirstSourceEdge 1) =
    initialEndpoint_supportSign sites S.val * ∑' i, planar k i at hk
  have hsBare : movingFirstStepBareSingleEdge D β ξ K q L M sites E S.val =
      initialEndpoint_supportSign sites S.val * planar k bare := by
    simp only [movingFirstStepBareSingleEdge, if_pos S.property.1]
    rfl
  have hsign : ‖initialEndpoint_supportSign sites S.val‖ = 1 := by
    have hi : Function.Injective (initialEndpoint_windowTuple sites k (firstTreeWindowLabels sites k S.val)) :=
      (firstTreeWindowOutput_injective sites k).comp (Finset.orderEmbOfFin _ rfl).injective
    obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ hi
    unfold initialEndpoint_supportSign
    change ‖initialEndpoint_orderingSign (initialEndpoint_windowTuple sites k
      (firstTreeWindowLabels sites k S.val))‖ = 1
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hcard : (mark S).card = S.val.card := by
    rw [← himage S hS, Finset.card_image_of_injective _ (firstTreeWindowOutput_injective sites d)]
  have hscale := torusFirstTrees_movingMarkedPlanarDefect_scale_norm
    D β ξ K q L M c hc E site (mark S)
  dsimp only at hscale
  rw [hk, hsBare, ← mul_sub, norm_mul, hsign, one_mul, tsum_congr he, he bare,
    Finset.image_union, himageH, himage S hS, hscale, hcard]
  congr 1
  ring

end TiltedIsing.Impl.RG
