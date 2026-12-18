-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarLift
import Mathlib.Tactic

/-! # The planar fibre of a regular torus tuple, by translates and labels

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. For a regular source-free torus tuple `⟨r, v ↦ Sum.inl P'_v⟩` with
regular planar lifts `P_v` (size below `n / (18 C)`), the bulk sum over its planar fibre
(`torusFirstStepImageBulkFibreSum`) runs over the output lifts `x`, the input shifts
`Z : Fin (r + 1) → Γ` and the thin/fat labels `b : Fin (r + 1) → Bool`, the planar
inputs being the translates `firstBulkTranslatePattern (Z v) P_v` with label `b v`
(`torusFirstStepImageBulkFibreSum_eq_tsum_translates`, route step R2). Each such bulk
value is the lifted BBF expression of the reference tuple `⟨r, v ↦ (P_v, b_v)⟩` at the
shifts `Z` (`torusFirstStepImageBulkValue_translate_eq_liftedBBFSum`, route step R3).

These are proof-structure lemmas, not source statements.
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped Classical

/-- The planar lifts of one regular torus input, with their thin/fat label. -/
@[expose] noncomputable def torusFirstStepCanonicalInputLiftEquiv {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P₀ : RGPlanarPattern)
    (hP₀ : (rgPlanarPatternSize P₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T P₀ = some P') :
    rgPeriodLattice T.basis × Bool ≃
      {x : FirstTreeCanonicalInput //
        torusFirstStepCanonicalInputProjection T x = some (Sum.inl P')} :=
  ((torusFirstStepPeriodLiftEquiv F T hT P₀ hP₀ P' hproj).prodCongr (Equiv.refl Bool)).trans
    { toFun := fun x => ⟨(x.1.val, x.2),
        (torusFirstStepCanonicalInputProjection_eq_some_iff T _ P').mpr x.1.property⟩
      invFun := fun x => (⟨x.val.1,
        (torusFirstStepCanonicalInputProjection_eq_some_iff T x.val P').mp x.property⟩, x.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem torusFirstStepCanonicalInputLiftEquiv_apply {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P₀ : RGPlanarPattern)
    (hP₀ : (rgPlanarPatternSize P₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T P₀ = some P')
    (d : rgPeriodLattice T.basis) (b : Bool) :
    (torusFirstStepCanonicalInputLiftEquiv F T hT P₀ hP₀ P' hproj (d, b)).val =
      (firstBulkTranslatePattern d.val P₀, b) := rfl

/-- **R2: the planar fibre by translates and labels.** See the module docstring. -/
theorem torusFirstStepImageBulkFibreSum_eq_tsum_translates
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {Ξ' : Type} [TopologicalSpace Ξ'] (F' : RGAdmissible Ξ')
    (T : RGTorusShape) (hT : T ∈ F'.tori) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (r : ℕ)
    (P' : Fin (r + 1) → RGTorusPattern T) (P : Fin (r + 1) → RGPlanarPattern)
    (hsmall : ∀ v, (rgPlanarPatternSize (P v) : ℝ) < (18 * F'.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hproj : ∀ v, torusFirstStepPlanarPatternProjection T (P v) = some (P' v)) :
    torusFirstStepImageBulkFibreSum Q D L M sites T y n q ⟨r, fun v => Sum.inl (P' v)⟩ =
      ∑' w : (Fin (n + 1) → rgPeriodLattice T.basis) ×
          ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (r + 1) → Bool)),
        torusFirstStepImageBulkValue Q D L M sites T y n q
          (w.1, ⟨r, fun v => (firstBulkTranslatePattern (w.2.1 v).val (P v), w.2.2 v)⟩) := by
  rw [torusFirstStepImageBulkFibreSum_eq_tsum_inputFibres]
  let e (v : Fin (r + 1)) := torusFirstStepCanonicalInputLiftEquiv F' T hT (P v) (hsmall v)
    (P' v) (hproj v)
  let E : ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (r + 1) → Bool)) ≃
      ((v : Fin (r + 1)) → {z : FirstTreeCanonicalInput //
        torusFirstStepCanonicalInputProjection T z = some (Sum.inl (P' v))}) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight e)
  rw [← ((Equiv.refl (Fin (n + 1) → rgPeriodLattice T.basis)).prodCongr E).tsum_eq]
  rfl

/-- The planar occurrences are physical. -/
theorem firstTreePhysicalSupport_planarOccurrence {k : ℕ} (x : Fin k → HexVertex) :
    FirstTreePhysicalSupport (Finset.univ.image fun j => firstTreePlanarOccurrence (x j)) := by
  intro o ho
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
  unfold firstTreePlanarOccurrence
  split_ifs <;> simp

/-- **R3: a translated bulk value is the lifted BBF expression.** See the module
docstring. `hdet` is the planar determinant hypothesis of the reference inputs. -/
theorem torusFirstStepImageBulkValue_translate_eq_liftedBBFSum
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (x : Fin (n + 1) → rgPeriodLattice T.basis) (r : ℕ)
    (P : Fin (r + 1) → RGPlanarPattern) (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (b : Fin (r + 1) → Bool)
    (hdet : ∀ j, firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1)
        (P j, b j) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (P j, b j)).2.2
        D.cutoff.weights).det ≠ 0) :
    torusFirstStepImageBulkValue Q D L M sites T y n q
        (x, ⟨r, fun v => (firstBulkTranslatePattern (Z v).val (P v), b v)⟩) =
      (∏ j, torusFirstStepImageTwist T y n q.1 j (x j)) *
        torusFirstStepBulkLiftedBBFSum Q D L M sites
          (fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
            (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
              !q.1 j))
          ⟨r, fun v => (P v, b v)⟩ (fun v => (Z v).val) := by
  unfold torusFirstStepImageBulkValue
  dsimp only
  congr 1
  exact torusFirstStep_bulkOrderedTuple_lift_eq_liftedBBFSum Q D L M sites _
    ⟨r, fun v => (P v, b v)⟩ (fun v => (Z v).val)
    (fun v => (firstBulkTranslatePattern (Z v).val (P v), b v))
    (fun j => firstBulkTranslatePattern_set _ _) (fun _ => rfl) hdet
    (firstTreePhysicalSupport_planarOccurrence _)

end TiltedIsing.Impl.RG

/-! ## STATEMENTS (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not source nodes)

* `torusFirstStepImageBulkFibreSum_eq_tsum_translates` (R2) — for a source-free torus tuple
  `⟨r, v ↦ Sum.inl (P' v)⟩` and planar lifts `P v` with `proj (P v) = some (P' v)` and
  size `< n/(18 C')` on a torus `T ∈ F'.tori`:
  `fibreSum(q, ⟨r, inl ∘ P'⟩) = Σ'_{(x, Z, b)} bulkValue(q, (x, ⟨r, v ↦ (translate (Z v) (P v), b v)⟩))`.
  No summability premise (reindexing by an equivalence). No constants.
* `torusFirstStepImageBulkValue_translate_eq_liftedBBFSum` (R3) — the bulk value at the
  translated tuple is `∏ twist(x) · liftedBBFSum(outputs(x), ⟨r, (P, b)⟩, Z)`, the outputs
  being the colour-reversed lifted legs. Premise: `hdet`, the planar determinant
  hypothesis of the reference inputs (it is the `hdet` of
  `torusFirstStep_bulkOrderedTuple_lift_eq_liftedBBFSum`). No constants.
* Helpers: `torusFirstStepCanonicalInputLiftEquiv` (+ `_apply`),
  `firstTreePhysicalSupport_planarOccurrence`.
-/
