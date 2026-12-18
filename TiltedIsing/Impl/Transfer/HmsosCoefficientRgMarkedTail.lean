-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgParameter
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitComponentWitness

/-! # Clause (iii) on the HMSOS marked family

Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.48 [`thm:interacting-witness-tail`]. The density reindexing of the
admissible family leaves the six-class marks and all overlap bounds unchanged.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open scoped Classical BigOperators ENNReal
open MeasureTheory Filter
noncomputable section

/-- The six-class marked input on the slope-indexed HMSOS family. -/
def hmsosCoefficientRgMarkedFamily (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedWitnessBounds (hmsosCoefficientRgFamily K hK) :=
  let W := hmsosRgMarkedWitnessBounds_sixClass K hK
  { W with
    marked := fun β _ => W.marked β ()
    markedThin := fun β _ => W.markedThin β ()
    markedFat := fun β _ => W.markedFat β ()
    marked_classified := fun β _ => W.marked_classified β ()
    marked_translation_covariant := fun β _ => W.marked_translation_covariant β ()
    marked_classes_translation_covariant := fun β _ => W.marked_classes_translation_covariant β ()
    overlapThinEnvelope := fun β _ => W.overlapThinEnvelope β ()
    overlapFatEnvelope := fun β _ => W.overlapFatEnvelope β ()
    overlap_envelope_nonneg := fun β hβ _ _ => W.overlap_envelope_nonneg β hβ () trivial
    overlap_bound := fun β hβ _ _ => W.overlap_bound β hβ () trivial
    overlap_thin_bound := fun β hβ _ _ => W.overlap_thin_bound β hβ () trivial
    overlap_fat_bound := fun β hβ _ _ => W.overlap_fat_bound β hβ () trivial
    overlap_envelopes_vanish := fun β hβ _ _ => W.overlap_envelopes_vanish β hβ () trivial
    overlap_thin_root_count := fun β hβ _ _ => W.overlap_thin_root_count β hβ () trivial
    overlap_fat_size := fun β hβ _ _ => W.overlap_fat_size β hβ () trivial
    overlap_fat_shape := fun β hβ _ _ => W.overlap_fat_shape β hβ () trivial
    overlap_fat_root_count := fun β hβ _ _ => W.overlap_fat_root_count β hβ () trivial }

/-- The normalized equal-weight liquid point. -/
def equalLiquidWeights : LiquidHoneycombWeights :=
  ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- The constant compact family of equal liquid weights. -/
def equalCompactLiquidWeights (K : Set (ℝ × ℝ)) :
    CoefficientRgCompactLiquidWeights K where
  weight := fun _ _ => equalLiquidWeights
  range_compact := by
    apply Set.Finite.isCompact
    apply Set.Finite.subset (Set.finite_singleton (fun _ : Fin 3 => (1 : ℝ)))
    rintro _ ⟨a, rfl⟩
    simp [equalLiquidWeights]

/-- The sector probability expressed as a ratio agrees with the normalized
coefficient-RG PMF event, for the full marked collection. -/
theorem coefficientRgSectorEventMass_eq_witnessProbability
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
    (W : RGMarkedWitnessBounds F) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    [Fintype (RGTorusPerfectEdgeMatching T)] :
    coefficientRgPMFEventMass (coefficientRgSectorLaw F hβ hξ T hT k hk)
      (fun M => coefficientRgMarkedTailEvent W hβ hξ T hT x s M) =
    interactingWitnessSectorProbability (F.torusCoefficient β ξ T hT) k
      (W.marked β ξ T hT) x s := by
  let w := interactingWitnessSectorWeight (F.torusCoefficient β ξ T hT) k
  let E (M : RGTorusPerfectEdgeMatching T) := coefficientRgMarkedTailEvent W hβ hξ T hT x s M
  have hw (M : RGTorusPerfectEdgeMatching T) : 0 ≤ w M := by
    unfold w interactingWitnessSectorWeight
    split_ifs
    · exact (F.torusWeight_positive β hβ ξ hξ T hT M).le
    · exact le_rfl
  have hweight (M : RGTorusPerfectEdgeMatching T) :
      coefficientRgSectorWeight F hβ hξ T hT k M = ENNReal.ofReal (w M) := by
    unfold coefficientRgSectorWeight w interactingWitnessSectorWeight
    change (if rgTorusPerfectMatchingOrientationCounts M = k then _ else _) =
      ENNReal.ofReal (if rgTorusPerfectMatchingOrientationCounts M = k then _ else _)
    split_ifs <;> simp
  let u (M : RGTorusPerfectEdgeMatching T) := w M * interactingWitnessIndicator (E M)
  have hu (M : RGTorusPerfectEdgeMatching T) : 0 ≤ u M := by
    by_cases h : E M <;> simp [u, interactingWitnessIndicator, h, hw]
  have hZ : (∑' U, coefficientRgSectorWeight F hβ hξ T hT k U) =
      ENNReal.ofReal (∑ U, w U) := by
    rw [tsum_fintype]
    simp_rw [hweight]
    exact (ENNReal.ofReal_sum_of_nonneg (fun M _ => hw M)).symm
  have hpoint (M : RGTorusPerfectEdgeMatching T) :
      (if E M then coefficientRgSectorLaw F hβ hξ T hT k hk M else 0) =
      ENNReal.ofReal (u M) * (ENNReal.ofReal (∑ U, w U))⁻¹ := by
    rw [coefficientRgSectorLaw, PMF.normalize_apply, hZ, hweight]
    by_cases h : E M <;> simp [u, h, interactingWitnessIndicator]
  change (∑ M, if E M then coefficientRgSectorLaw F hβ hξ T hT k hk M else 0).toReal = _
  simp_rw [hpoint]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun M _ => hu M),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Finset.sum_nonneg fun M _ => hw M),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun M _ => hu M)]
  simp only [interactingWitnessSectorProbability, tsum_fintype, u, w, E, coefficientRgMarkedTailEvent,
    div_eq_mul_inv]

end
end TiltedIsing.Impl.Transfer
end
