-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesBalance
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedTranslation
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesMomentSummability
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSeparation
import Mathlib.Tactic

/-! # The actual balanced physical initial interaction

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The coefficient is the first-step
infinite kernel, with its exact output-coordinate sign. All physical
class fields are proved on that same coefficient.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge
variable [LinearOrder FieldOccurrence]

/-- The actual translation-invariant lattice interaction underlying V₀.
The norm-finiteness argument is an internal constructor argument, to be
discharged by the bulk first-step theorem at its original witnesses. -/
@[expose] noncomputable def initialEndpoint_bulkLattice
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm (initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites) a c ≠ ⊤) :
    RGTranslationInvariantOrderedKernel where
  coefficient := fun _ α x => initialEndpoint_orderedSupport
    (initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites)
    (initialEndpoint_originalTuple α x)
  translation_invariant := by
    intro n α x z
    have he : initialEndpoint_originalTuple α (fun i => x i + z) =
        firstBulkFieldTranslation (-z.1,z.2) ∘ initialEndpoint_originalTuple α x := by
      funext i
      simp [initialEndpoint_originalTuple, firstBulkFieldTranslation,
        firstBulkFourierShift, selectedPatchFourierCoord]
    rw [he]
    apply initialEndpoint_bulkOrdered_translate
    intro i
    dsimp [initialEndpoint_originalTuple, initialEndpoint_originalColor]
    have h : (α i).val % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show (α i).val % 2 = 0 ∨ (α i).val % 2 = 1 by omega) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  alternating := by
    intro n i j hij α x
    exact initialEndpoint_orderedSupport_swap _ (initialEndpoint_originalTuple α x) i j hij
  moment_summable := initialEndpoint_orderedMoment_summable _ a c hK

/-- The balanced physical V₀ of the actual first-step kernel. Its Fermi
points and radius are the original liquid roots and cutoff radius. -/
@[expose] noncomputable def initialEndpoint_physicalInteraction
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm (initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites) a c ≠ ⊤)
    (hangle : D.d.val ≤ liquidRootAngle₁ D.weights/4)
    (hboundary : 4*D.d.val + max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi) :
    RenormalizedQuasiparticleInteraction where
  lattice := initialEndpoint_bulkLattice Q L T D twist ζ radius sites a c hK
  balanced := initialEndpoint_orderedSignedKernel_balanced _ _ L T D ζ radius sites
  fermiPoint := initialEndpoint_fermiPoints D.weights
  radius := D.d.val
  radius_pos := D.d.property
  separated := initialEndpoint_fermiPoints_separated D.weights D.d.val D.d.property hangle hboundary

/-- Exact identification with the actual phased first-step lift. -/
theorem initialEndpoint_physicalInteraction_kernel
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm (initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites) a c ≠ ⊤)
    (hangle : D.d.val ≤ liquidRootAngle₁ D.weights/4)
    (hboundary : 4*D.d.val + max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi) :
    (initialEndpoint_physicalInteraction Q L T D twist ζ radius sites a c hK hangle hboundary).kernel =
      initialEndpoint_fermiKernel (initialEndpoint_bulkSignedKernel Q L T D twist ζ radius sites)
        (initialEndpoint_fermiPoints D.weights) := rfl

end TiltedIsing.Impl.RG
