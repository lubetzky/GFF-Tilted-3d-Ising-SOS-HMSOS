-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarPerm
import Mathlib.Tactic

/-! # The planar side of a regular tuple in permutation form

Part of the finite-size comparison of
`lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). For a regular source-free torus
tuple `⟨r, v ↦ Sum.inl P'_v⟩` with regular planar lifts `P_v`, a row `q` and window
labels `genW x` of the lifted colour-reversed outputs of every output lift `x`, the bulk
sum over the planar fibre times `(r + 1)!` is
`Σ_S Σ_ι Σ'_{(Z, x)} λ(S, Z, x) · Entry_P(S, Z, x, ι)`, the sum over label sets `S`,
flat permutation indices `ι` and lifts, of the planar prefactor (twists, ordering signs,
phases and coefficients) times the planar BBF permutation entry
(`torusFirstStepImageBulkFibreSum_eq_sum_permEntry`). The exchange of the lift sum with
the finite sums uses the absolute summability of every family `(Z, x) ↦ λ · Entry_P`
(premise `hsum`).

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- Label sets are Boolean functions. -/
@[expose] def finsetEquivBoolFun (k : ℕ) : Finset (Fin k) ≃ (Fin k → Bool) where
  toFun S v := decide (v ∈ S)
  invFun b := Finset.univ.filter fun v => b v = true
  left_inv S := by ext v; simp
  right_inv b := by funext v; simp

/-- **R2 with label sets.** As `torusFirstStepImageBulkFibreSum_eq_tsum_translates`, the
thin/fat labels being `v ∈ S` for a label set `S`. -/
theorem torusFirstStepImageBulkFibreSum_eq_tsum_labelSets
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
          ((Fin (r + 1) → rgPeriodLattice T.basis) × Finset (Fin (r + 1))),
        torusFirstStepImageBulkValue Q D L M sites T y n q
          (w.1, ⟨r, fun v => (firstBulkTranslatePattern (w.2.1 v).val (P v),
            decide (v ∈ w.2.2))⟩) := by
  rw [torusFirstStepImageBulkFibreSum_eq_tsum_translates Q D L M sites F' T hT y n q r P' P
    hsmall hproj]
  rw [← ((Equiv.refl (Fin (n + 1) → rgPeriodLattice T.basis)).prodCongr
    ((Equiv.refl (Fin (r + 1) → rgPeriodLattice T.basis)).prodCongr
      (finsetEquivBoolFun (r + 1)))).tsum_eq]
  rfl

/-- **One translated bulk value in permutation form.** The bulk value at output lift `x`,
input shifts `Z` and label set `S`, times `(r + 1)!`, is the sum over the flat
permutation index of the planar prefactor times the planar entry. -/
theorem torusFirstStepImageBulkValue_mul_factorial_eq_sum_permEntry
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (x : Fin (n + 1) → rgPeriodLattice T.basis) (r : ℕ)
    (P : Fin (r + 1) → RGPlanarPattern) (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (S : Finset (Fin (r + 1)))
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (genW : Fin (n + 2) → Fin (2 * firstTreeSupportWindowSize sites (Finset.univ.image
      fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j))))
    (hgenW : Function.Injective genW)
    (hout : ∀ j, firstTreeWindowOutput sites _ (genW j) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j))
    (himage : Finset.univ.image genW = firstTreeWindowLabels sites _
      (Finset.univ.image fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j))) :
    let outs : Fin (n + 2) → FieldOccurrence := fun j => firstTreePlanarOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j, !q.1 j)
    let d := firstTreeSupportWindowSize sites (Finset.univ.image outs)
    let p (v : Fin (r + 1)) : FirstTreeCanonicalInput := (P v, decide (v ∈ S))
    let nS v := (firstTreeCanonicalInputData L M (p v)).1
    let Sz v := (firstTreeCanonicalInputData L M (p v)).2.2.translate (Z v).val
    let e := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites d)
    let words := firstTreePatchWord nS
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex nS
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
        (selectedPatchMatrix (firstTreeCanonicalInputData L M (p v)).2.2 D.cutoff.weights).det)
    let lam := ((∏ j, torusFirstStepImageTwist T y n q.1 j (x j)) *
      (initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ genW) *
        initialEndpoint_orderingSign
          (initialEndpoint_windowTuple sites d (Finset.univ.image genW)))) * ΦP
    torusFirstStepImageBulkValue Q D L M sites T y n q
        (x, ⟨r, fun v => (firstBulkTranslatePattern (Z v).val (P v), decide (v ∈ S))⟩) *
        ((r + 1).factorial : ℂ) =
      ∑ ι, lam * torusFirstStepBBFPermEntry (firstTreePatchCovariance Sz D.cutoff)
        (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (e ∘ label) genW ι := by
  intro outs d p nS Sz e words label idx ΦP lam
  have hfac : ((r + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have H3 := torusFirstStepImageBulkValue_translate_eq_liftedBBFSum Q D L M sites T y n q x r P Z
    (fun v => decide (v ∈ S)) (fun j => hdet _)
  have H4 := torusFirstStep_liftedBBFSum_eq_sum_permEntry Q D L M sites outs ⟨r, p⟩
    (fun v => (Z v).val) genW hgenW hout himage
  dsimp only at H4
  have key : ∀ (t a b Φ s f : ℂ), f ≠ 0 →
      t * ((a * b * f⁻¹ * Φ) * s) * f = ((t * (a * b)) * Φ) * s := by
    intro t a b Φ s f hf
    field_simp
  rw [H3, H4, ← Finset.mul_sum]
  exact key _ _ _ _ _ _ hfac

/-- **The planar side of a regular tuple.** See the module docstring. -/
theorem torusFirstStepImageBulkFibreSum_eq_sum_permEntry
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
    (hproj : ∀ v, torusFirstStepPlanarPatternProjection T (P v) = some (P' v))
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0)
    (genW : ∀ x : Fin (n + 1) → rgPeriodLattice T.basis, Fin (n + 2) →
      Fin (2 * firstTreeSupportWindowSize sites (Finset.univ.image
        fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
          (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
            !q.1 j))))
    (hgenW : ∀ x, Function.Injective (genW x))
    (hout : ∀ x j, firstTreeWindowOutput sites _ (genW x j) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j))
    (himage : ∀ x, Finset.univ.image (genW x) = firstTreeWindowLabels sites _
      (Finset.univ.image fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j,
          !q.1 j))) :
    let outs (x : Fin (n + 1) → rgPeriodLattice T.basis) : Fin (n + 2) → FieldOccurrence :=
      fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, x)) j, !q.1 j)
    let dW x := firstTreeSupportWindowSize sites (Finset.univ.image (outs x))
    let p (S : Finset (Fin (r + 1))) (v : Fin (r + 1)) : FirstTreeCanonicalInput :=
      (P v, decide (v ∈ S))
    let nS S v := (firstTreeCanonicalInputData L M (p S v)).1
    let Sz S (Z : Fin (r + 1) → rgPeriodLattice T.basis) v :=
      (firstTreeCanonicalInputData L M (p S v)).2.2.translate (Z v).val
    let eW S Z (d : ℕ) := firstTreePatchConvolutionVector (Sz S Z) D.cutoff D.profile.toFun
      D.cutoff.d.val 1 (firstTreeWindowSite sites d)
    let words S := firstTreePatchWord (nS S)
    let label S := firstTreeInputSlotLabel (words S)
    let idx S := firstTreePatchSlotIndex (nS S)
    let ΦP S := ∏ v, firstTreeCanonicalWordPhase L M (p S v) *
      (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p S v) /
        (selectedPatchMatrix (firstTreeCanonicalInputData L M (p S v)).2.2 D.cutoff.weights).det)
    let lam S (w : (Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (n + 1) → rgPeriodLattice T.basis)) :=
      ((∏ j, torusFirstStepImageTwist T y n q.1 j (w.2 j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) * ΦP S
    let entry S (w : (Fin (r + 1) → rgPeriodLattice T.basis) ×
        (Fin (n + 1) → rgPeriodLattice T.basis)) ι :=
      torusFirstStepBBFPermEntry (firstTreePatchCovariance (Sz S w.1) D.cutoff)
        (firstTreeInputWordFamily (words S)) (fun j => (label S j).2) (idx S) (idx S)
        (eW S w.1 (dW w.2) ∘ label S) (genW w.2) ι
    (∀ S ι, Summable fun w => ‖lam S w * entry S w ι‖) →
    torusFirstStepImageBulkFibreSum Q D L M sites T y n q ⟨r, fun v => Sum.inl (P' v)⟩ *
        ((r + 1).factorial : ℂ) =
      ∑ S, ∑ ι, ∑' w, lam S w * entry S w ι := by
  intro outs dW p nS Sz eW words label idx ΦP lam entry hsum
  have hfac : ((r + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  let G (S : Finset (Fin (r + 1)))
      (w : (Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (n + 1) → rgPeriodLattice T.basis)) :
      ℂ := ∑ ι, lam S w * entry S w ι
  -- termwise: every bulk value times `(r+1)!` is `G`
  have hterm (x : Fin (n + 1) → rgPeriodLattice T.basis) (Z : Fin (r + 1) → rgPeriodLattice T.basis)
      (S : Finset (Fin (r + 1))) :
      torusFirstStepImageBulkValue Q D L M sites T y n q
        (x, ⟨r, fun v => (firstBulkTranslatePattern (Z v).val (P v), decide (v ∈ S))⟩) =
        ((r + 1).factorial : ℂ)⁻¹ * G S (Z, x) := by
    rw [eq_inv_mul_iff_mul_eq₀ hfac, mul_comm]
    exact torusFirstStepImageBulkValue_mul_factorial_eq_sum_permEntry Q D L M sites T y n q x r P
      Z S hdet (genW x) (hgenW x) (hout x) (himage x)
  -- summability of `G`
  have hGS (S : Finset (Fin (r + 1))) : Summable fun w => ‖G S w‖ := by
    refine (summable_sum (s := Finset.univ) (f := fun ι w => ‖lam S w * entry S w ι‖)
      fun ι _ => hsum S ι).of_nonneg_of_le (fun _ => norm_nonneg _) fun w => ?_
    exact norm_sum_le _ _
  have hG : Summable fun x : Finset (Fin (r + 1)) × ((Fin (r + 1) → rgPeriodLattice T.basis) ×
      (Fin (n + 1) → rgPeriodLattice T.basis)) => G x.1 x.2 := by
    refine Summable.of_norm ?_
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hGS, Summable.of_finite⟩
  rw [torusFirstStepImageBulkFibreSum_eq_tsum_labelSets Q D L M sites F' T hT y n q r P' P hsmall
    hproj]
  let e : ((Fin (n + 1) → rgPeriodLattice T.basis) ×
      ((Fin (r + 1) → rgPeriodLattice T.basis) × Finset (Fin (r + 1)))) ≃
      (Finset (Fin (r + 1)) × ((Fin (r + 1) → rgPeriodLattice T.basis) ×
        (Fin (n + 1) → rgPeriodLattice T.basis))) :=
    { toFun := fun w => (w.2.2, (w.2.1, w.1))
      invFun := fun w => (w.2.2, (w.2.1, w.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hre : ∑' w : (Fin (n + 1) → rgPeriodLattice T.basis) ×
      ((Fin (r + 1) → rgPeriodLattice T.basis) × Finset (Fin (r + 1))),
        torusFirstStepImageBulkValue Q D L M sites T y n q
          (w.1, ⟨r, fun v => (firstBulkTranslatePattern (w.2.1 v).val (P v),
            decide (v ∈ w.2.2))⟩) =
      ∑' x : Finset (Fin (r + 1)) × ((Fin (r + 1) → rgPeriodLattice T.basis) ×
        (Fin (n + 1) → rgPeriodLattice T.basis)), ((r + 1).factorial : ℂ)⁻¹ * G x.1 x.2 := by
    rw [← e.symm.tsum_eq]
    exact tsum_congr fun x => hterm x.2.2 x.2.1 x.1
  have hcancel : ∀ f X : ℂ, f ≠ 0 → f⁻¹ * X * f = X := fun f X hf => by field_simp
  rw [hre, tsum_mul_left, hG.tsum_prod' fun S => (hGS S).of_norm, tsum_fintype,
    hcancel _ _ hfac]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact Summable.tsum_finsetSum (s := Finset.univ) (f := fun ι w => lam S w * entry S w ι)
    fun ι _ => (hsum S ι).of_norm

end TiltedIsing.Impl.RG

/-! ## STATEMENTS (proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; not source nodes)

* `torusFirstStepImageBulkFibreSum_eq_tsum_labelSets` — R2 with label sets `S`
  (`b_v = (v ∈ S)`); reindexing by an equivalence, no premise beyond R2's.
* `torusFirstStepImageBulkValue_mul_factorial_eq_sum_permEntry` — R3 + window labels:
  `bulkValue(x, translate(Z, P), S) · (r+1)! = Σ_ι λ(S, Z, x) · Entry_P(S, Z, x, ι)`.
  Premises: planar determinant hypothesis `hdet` (twist 1), window labels of the lifted
  outputs (`genW`, injective, `hout`, `himage`).
* `torusFirstStepImageBulkFibreSum_eq_sum_permEntry` — the planar side:
  `fibreSum(q, ⟨r, inl ∘ P'⟩) · (r+1)! = Σ_S Σ_ι Σ'_{(Z,x)} λ · Entry_P`.
  Premises: R2's (`hT`, `hsmall`, `hproj`), `hdet`, window labels for every `x`, and
  `hsum`: absolute summability of every family `(Z, x) ↦ λ · Entry_P` (route step R6;
  discharged separately). No constants.
-/
