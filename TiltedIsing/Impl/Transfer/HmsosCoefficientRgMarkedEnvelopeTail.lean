-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgParameter
public import TiltedIsing.Impl.RG.HmsosRgMarkedEnvelopeFinal
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitComponentWitness

/-! # The condition (W) on the HMSOS slope-indexed family

Definition 4.4 [`def:rg-witness`] (`it:rg-marked`), Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.48 [`thm:interacting-witness-tail`]. This is the counterpart
of `HmsosCoefficientRgMarkedTail.lean` for the faithful record `RGMarkedEnvelopeBounds`: the density
re-indexing of the admissible family (`hmsosCoefficientRgFamily`) leaves the six-class marked family,
the envelopes and all their bounds unchanged, because the HMSOS coefficients do not depend on the
slope parameter.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open scoped Classical BigOperators ENNReal
open MeasureTheory Filter
noncomputable section

/-- The condition (W) on the slope-indexed HMSOS family: the faithful record
`hmsosRgMarkedEnvelopeBounds` of the unit-parameter family, re-indexed by the compact slope set.

Source: `it:rg-marked`, Definition 4.4 [`def:rg-witness`], as used in `thm:coefficient-rg`
(Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.48 [`thm:interacting-witness-tail`]). Lean: `RGMarkedEnvelopeBounds (hmsosCoefficientRgFamily K hK)`.
`K, hK` are fixed first; every field is that of `hmsosRgMarkedEnvelopeBounds K hK` with the
parameter `ξ ∈ K` ignored (the HMSOS coefficients, envelopes and marked family do not depend on the
limiting slope, `hmsosCoefficientRgFamily`). No premise: every clause is proved there. -/
def hmsosCoefficientRgMarkedEnvelopeFamily (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedEnvelopeBounds (hmsosCoefficientRgFamily K hK) :=
  let W := hmsosRgMarkedEnvelopeBounds K hK
  { W with
    marked := fun β _ => W.marked β ()
    marked_translation_covariant := fun β _ => W.marked_translation_covariant β ()
    marked_size := fun β hβ _ _ => W.marked_size β hβ () trivial
    thinEnvelope := fun β _ => W.thinEnvelope β ()
    fatEnvelope := fun β _ => W.fatEnvelope β ()
    envelope_nonneg := fun β hβ _ _ => W.envelope_nonneg β hβ () trivial
    envelope_bound := fun β hβ _ _ => W.envelope_bound β hβ () trivial
    thin_bound := fun β hβ _ _ => W.thin_bound β hβ () trivial
    fat_bound := fun β hβ _ _ => W.fat_bound β hβ () trivial
    envelopes_vanish := fun β hβ _ _ => W.envelopes_vanish β hβ () trivial
    thin_support_count := fun β hβ _ _ => W.thin_support_count β hβ () trivial
    fat_support_shape := fun β hβ _ _ => W.fat_support_shape β hβ () trivial
    fat_support_count := fun β hβ _ _ => W.fat_support_count β hβ () trivial }

/-- The marked family of the slope-indexed record is the HMSOS six-class family, for every
parameter. -/
theorem hmsosCoefficientRgMarkedEnvelopeFamily_marked (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape)
    (hT : T ∈ (hmsosCoefficientRgFamily K hK).tori) :
    (hmsosCoefficientRgMarkedEnvelopeFamily K hK).marked β ξ T hT =
      hmsosRgSixClassWitnessFamily K hK β T hT := rfl

/-- The sector probability of the marked-witness event, for an arbitrary family `S` of marked
patterns, as a ratio. This is the family-generic form of
`coefficientRgSectorEventMass_eq_witnessProbability` (`HmsosCoefficientRgMarkedTail.lean`): the
proof there uses the record `RGMarkedWitnessBounds` only through its family of marked patterns. -/
theorem coefficientRgSectorEventMass_eq_witnessProbability_of_family
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
    (S : Finset (RGTorusPattern T)) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    [Fintype (RGTorusPerfectEdgeMatching T)] :
    coefficientRgPMFEventMass (coefficientRgSectorLaw F hβ hξ T hT k hk)
      (fun M => interactingWitnessEvent S x s M.1) =
    interactingWitnessSectorProbability (F.torusCoefficient β ξ T hT) k S x s := by
  let w := interactingWitnessSectorWeight (F.torusCoefficient β ξ T hT) k
  let E (M : RGTorusPerfectEdgeMatching T) := interactingWitnessEvent S x s M.1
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
  simp only [interactingWitnessSectorProbability, tsum_fintype, u, w, E, div_eq_mul_inv]

/-- The sector probability of the marked-witness event of a condition-(W) record, as a ratio
(counterpart of `coefficientRgSectorEventMass_eq_witnessProbability`, with
`RGMarkedEnvelopeBounds` as premise). -/
theorem coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
    (W : RGMarkedEnvelopeBounds F) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    [Fintype (RGTorusPerfectEdgeMatching T)] :
    coefficientRgPMFEventMass (coefficientRgSectorLaw F hβ hξ T hT k hk)
      (fun M => interactingWitnessEvent (W.marked β ξ T hT) x s M.1) =
    interactingWitnessSectorProbability (F.torusCoefficient β ξ T hT) k
      (W.marked β ξ T hT) x s :=
  coefficientRgSectorEventMass_eq_witnessProbability_of_family F hβ hξ T hT k hk _ x s

end
end TiltedIsing.Impl.Transfer
end
