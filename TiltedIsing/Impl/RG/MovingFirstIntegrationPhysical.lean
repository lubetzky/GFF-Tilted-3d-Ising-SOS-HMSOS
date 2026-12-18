-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedTranslation
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesMomentSummability
public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalKernels
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignTransport
import Mathlib.Tactic

/-! # Physical interaction from the moving first step

Lemma 5.27 [`lem:moving-first-integration`]. The physical lattice coefficient is the alternating
lift of the signed moving Gaussian series in reflected lattice coordinates.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge
/-- Negating all positions preserves the anchor at zero. -/
@[expose] def movingFirstStepReflectAnchored (k : ℕ) :
    RGAnchoredPositionTuple k ≃ RGAnchoredPositionTuple k where
  toFun x := ⟨fun i => -x.val i, by simp [x.property]⟩
  invFun x := ⟨fun i => -x.val i, by simp [x.property]⟩
  left_inv x := Subtype.ext (funext fun i => neg_neg (x.val i))
  right_inv x := Subtype.ext (funext fun i => neg_neg (x.val i))

/-- Reflection of the anchored tuple preserves its total length. -/
theorem movingFirstStepReflectAnchored_length (k : ℕ) (x : RGAnchoredPositionTuple k) :
    rgAnchoredTupleLength (movingFirstStepReflectAnchored k x) = rgAnchoredTupleLength x := by
  unfold rgAnchoredTupleLength
  apply Finset.sum_congr rfl
  intro i _
  simp [movingFirstStepReflectAnchored, momentumNorm]

variable {ι : Type*} {C : FirstStepFamilyConstants}
variable [LinearOrder FieldOccurrence]

/-- Translation invariance of the alternating ordered coefficient, after
sign cancellation on the same actual initial interaction. -/
theorem movingFirstStepOrdered_translate
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ)
    (sites : ℕ ≃ HexCoord) {n : ℕ} (v : Fin n → FieldOccurrence)
    (hv : ∀ i, (v i).1 = 0 ∨ (v i).1 = 1) (z : HexCoord) :
    initialEndpoint_orderedSupport
      (movingFirstStepSignedKernel Q D L T c sites y)
      (firstBulkFieldTranslation z ∘ v) =
      initialEndpoint_orderedSupport
        (movingFirstStepSignedKernel Q D L T c sites y) v := by
  by_cases hinj : Function.Injective v
  · have hS : FirstTreePhysicalSupport (Finset.univ.image v) := by
      rintro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hv i
    have hdec (w : Fin n → FieldOccurrence) : @Finset.image (Fin n) FieldOccurrence
        (fun a b => LinearOrder.toDecidableEq a b) w Finset.univ = Finset.univ.image w := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have him : Finset.univ.image (firstBulkFieldTranslation z ∘ v) =
        (Finset.univ.image v).image (firstBulkFieldTranslation z) := by
      rw [Finset.image_image]
    unfold initialEndpoint_orderedSupport
    rw [initialEndpoint_orderingSign_transport _ v hinj, hdec, hdec, him,
      movingFirstStepSignedKernel_translate Q L T D y c sites z _ hS]
    have hs := initialEndpoint_transportSign_sq (firstBulkFieldTranslation z) (Finset.univ.image v)
    calc
      _ = initialEndpoint_orderingSign v *
          movingFirstStepSignedKernel Q D L T c sites y (Finset.univ.image v) *
            (initialEndpoint_transportSign (firstBulkFieldTranslation z) (Finset.univ.image v) *
              initialEndpoint_transportSign (firstBulkFieldTranslation z) (Finset.univ.image v)) := by ring
      _ = _ := by rw [hs, mul_one]
  · rw [initialEndpoint_orderedSupport_repeated _ v hinj,
      initialEndpoint_orderedSupport_repeated _ _ (fun h => hinj (Function.Injective.of_comp h))]

/-- The same actual ordered kernel, after forgetting Fermi flavor, is
balanced in the label convention consumed by physical localization. -/
theorem movingFirstStepOrdered_balanced
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (n : ℕ) (α : Fin n → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (x : Fin n → ℤ × ℤ) :
    initialEndpoint_orderedSupport
      (movingFirstStepSignedKernel Q D L T c sites y)
      (initialEndpoint_originalTuple α x) = 0 := by
  by_cases hi : Function.Injective (initialEndpoint_originalTuple α x)
  · have hS : ¬ InitialEndpointBalancedSupport
        (Finset.univ.image (initialEndpoint_originalTuple α x)) := by
      intro hs
      apply hα
      unfold InitialEndpointBalancedSupport at hs
      rw [Finset.filter_image, Finset.filter_image,
        Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi] at hs
      simpa only [initialEndpoint_originalTuple, initialEndpoint_originalColor, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, InfraredBalancedLabels] using hs
    unfold initialEndpoint_orderedSupport
    have hdec : @Finset.image (Fin n) FieldOccurrence
        (fun a b => LinearOrder.toDecidableEq a b) (initialEndpoint_originalTuple α x) Finset.univ =
        Finset.univ.image (initialEndpoint_originalTuple α x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [hdec, movingFirstStepSignedKernel_unbalanced Q D L T c sites y _ hS,
      mul_zero]
  · exact initialEndpoint_orderedSupport_repeated _ _ hi

/-- The actual translation-invariant lattice interaction underlying V₀.
The signed series stores outputs at the opposite lattice displacement.
The norm-finiteness argument is an internal constructor argument, to be
discharged by the bulk first-step theorem at its original witnesses. -/
@[expose] noncomputable def movingFirstStepLattice
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (y : ι)
    (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites y) a c ≠ ⊤) :
    RGTranslationInvariantOrderedKernel where
  coefficient := fun _ α x => initialEndpoint_orderedSupport
    (movingFirstStepSignedKernel Q D L T 1 sites y)
    (initialEndpoint_originalTuple α (fun i => -x i))
  translation_invariant := by
    intro n α x z
    change initialEndpoint_orderedSupport _ (initialEndpoint_originalTuple α (fun i => -(x i + z))) =
      initialEndpoint_orderedSupport _ (initialEndpoint_originalTuple α (fun i => -x i))
    have he : initialEndpoint_originalTuple α (fun i => -(x i + z)) =
        firstBulkFieldTranslation (z.1, -z.2) ∘
          initialEndpoint_originalTuple α (fun i => -x i) := by
      funext i
      simp [initialEndpoint_originalTuple, firstBulkFieldTranslation,
        firstBulkFourierShift, selectedPatchFourierCoord]
      exact add_comm _ _
    rw [he]
    apply movingFirstStepOrdered_translate
    intro i
    dsimp [initialEndpoint_originalTuple, initialEndpoint_originalColor]
    have h : (α i).val % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show (α i).val % 2 = 0 ∨ (α i).val % 2 = 1 by omega) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  alternating := by
    intro n i j hij α x
    exact initialEndpoint_orderedSupport_swap _
      (initialEndpoint_originalTuple α (fun i => -x i)) i j hij
  moment_summable := by
    intro k α r
    have h := ((movingFirstStepReflectAnchored k).summable_iff).mpr
      (initialEndpoint_orderedMoment_summable _ a c hK k α r)
    change Summable (fun x : RGAnchoredPositionTuple k =>
      ‖initialEndpoint_orderedSupport _ (initialEndpoint_originalTuple α
        (movingFirstStepReflectAnchored k x).val)‖ * (1 + rgAnchoredTupleLength x) ^ r)
    simpa only [Function.comp_def, movingFirstStepReflectAnchored_length] using h

/-- Lift the actual signed series to the physical interaction on an
enclosing chart at the moving pair of Fermi points. -/
@[expose] noncomputable def movingFirstStepPhysicalInteraction
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (y : ι)
    (sites : ℕ ≃ HexCoord) (a c r : {x : ℝ // 0 < x})
    (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites y) a c ≠ ⊤) :
    RenormalizedQuasiparticleInteraction where
  lattice := movingFirstStepLattice Q L T D y sites a c hK
  balanced n α hα x :=
    movingFirstStepOrdered_balanced Q L T D y 1 sites n α hα (fun i => -x i)
  fermiPoint := p
  radius := r.val
  radius_pos := r.property
  separated := hp

end TiltedIsing.Impl.RG
