-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCompactAgreement
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCollections
import TiltedIsing.Impl.Interface.InterfaceMarkedGasFiberSum

/-! # The chosen interface completion on actual prescribed-sector matchings -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Sos Filter
open scoped Classical ENNReal

/-! ## Statement (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`], prescribed-sector equality)
Fix the compact slope range and the contact perturbation. Choose the
temperature thresholds before the torus, reference, and RG shape data.
On the encoded matching of each physical sector reference, the left side
is the matching completion of the signed, reference-independent chosen
coefficients. The right side is the full positive history sum over that
reference, at weight temperature `t` with the geometry set by `β`.
-/

/-- On a prescribed-sector matching the chosen RG coefficients give exactly the
positive primitive completion, uniformly on the compact slope range. -/
theorem interfaceRgChosenCompletion_eq_primitive_on_compact_slopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ t₀ : ℝ, ∀ β ≥ β₀, ∀ t ≥ t₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
        ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K →
        ∀ (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
          (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
          ENNReal.ofReal (rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β t T hL)
            (interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
              (physicalFootprintReference (interfaceReferenceSurface M)
                (sosPhysicalImageReference_monotone M)).matching.descend)) =
            interfaceInputPositivePrimitiveCompletion (φ := interfaceReferenceSurface M)
              U t hn M.1 M.2 (sosPhysicalImageReference_monotone M) := by
  obtain ⟨β₀, hagree⟩ := interfaceRgChosenCoefficient_eq_on_compact_slopes K hK
  obtain ⟨t₁, hsum⟩ := interfaceMarkedGas_summable_uniform U
  obtain ⟨t₂, hid⟩ := interfaceMarkedGas_primitiveIdentity_uniform U
  refine ⟨β₀, max t₁ t₂, ?_⟩
  intro β hβ t ht n Θ₁ Θ₂ hn hslopes T hL M
  let F := (physicalFootprintReference (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)).matching.descend
  let R := interfaceRgMatchingEdges T n Θ₁ Θ₂ hL F
  rw [interfaceRgTorusCompletion_eq_of_coefficients R _ _
    (hagree U β hβ hn hslopes t T hL M)]
  change ENNReal.ofReal (rgTorusPatternCompletion
    (fun P => interfaceRgPeriodicCoefficient U hn M β t (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) R) = _
  rw [interfaceRgTorusCompletion_eq_canonical_of_containment T n Θ₁ Θ₂ hL F R
    (interfaceRgTorusPattern_containment_of_matching_image T n Θ₁ Θ₂ hL F R
      (interfaceRgMatchingEdges_image T n Θ₁ Θ₂ hL F))]
  change ENNReal.ofReal (∑ F' ∈ canonicalCompletionCollections F,
    ∏ P ∈ F', interfaceRgPeriodicCoefficient U hn M β t P) = _
  rw [← interfaceMarkedGas_patternCompletion_eq_canonical M U hn β t]
  rw [← interfaceMarkedGas_partition_patterns U hn M β t
    (hsum t ((le_max_left _ _).trans ht) β hn M).norm]
  exact hid t ((le_max_right _ _).trans ht) β hn M

end TiltedIsing.Impl.RG
end
