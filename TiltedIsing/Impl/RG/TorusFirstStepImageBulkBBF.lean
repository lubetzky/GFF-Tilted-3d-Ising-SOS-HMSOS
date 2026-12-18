-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
public import TiltedIsing.Impl.RG.TorusFirstStepImageBulkPatchSign
public import TiltedIsing.Impl.RG.TorusFirstStepImageExceptional
import TiltedIsing.Impl.RG.BulkFirstStepZeroSource
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm

/-! # Signed BBF coefficients of the actual planar row -/

public section

open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The transformed planar tuple uses the same BBF contraction and label
indices as an occurrence tuple with torus covariance. Its fat-patch
normalization is the determinant of the actual selected exterior map. -/
theorem torusFirstStep_patchCumulantCoordinate_eq_bbfSum
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (coefficient : V → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (firstTreePatchCumulant S D coefficient e) =
      (∏ v, coefficient v / (selectedPatchMatrix (S v) D.weights).det) *
        torusFirstStepBBFCoordinateSum (firstTreePatchCovariance S D)
          (firstTreeInputWordFamily (firstTreePatchWord n))
          (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2)
          (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n)
          (e ∘ firstTreeInputSlotLabel (firstTreePatchWord n)) U := by
  unfold firstTreePatchCumulant
  rw [← firstTreePatchFullInput_insertion e]
  exact torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
    (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))

/-- The selected-patch BBF expression for a single ordered bulk input
tuple, with its exterior signs and logarithmic multiplicity. -/
@[expose] noncomputable def torusFirstStepBulkPatchBBFSum
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (phase : Fin (i.1 + 1) → ℂ) : ℂ :=
    let P := Finset.univ.image v
    let d := firstTreeSupportWindowSize sites P
    let U := firstTreeWindowLabels sites d P
    let p := i.2
    let S := fun j => (firstTreeCanonicalInputData L M (p j)).2.2
    let e := firstTreePatchConvolutionVector S D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites d)
    let words := firstTreePatchWord (fun j => (firstTreeCanonicalInputData L M (p j)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun j => (firstTreeCanonicalInputData L M (p j)).1)
    (initialEndpoint_orderingSign v * initialEndpoint_supportSign sites P *
      (((i.1 + 1).factorial : ℂ)⁻¹) *
      (∏ j, phase j * (firstTreeCanonicalInputCoefficient Q D.cutoff.weights
        (fun _ => 1) (p j) / (selectedPatchMatrix (S j) D.cutoff.weights).det))) *
      ∑' k, torusFirstStepBBFCoordinateEntry (firstTreePatchCovariance S D.cutoff)
        (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx (e ∘ label) U k

/-- The actual signed bulk tuple coefficient is the corresponding BBF
coordinate sum on its containing window, with the two output-order
signs, the paired-word phases and exactly one cumulant factorial. -/
theorem torusFirstStep_bulkOrderedTuple_eq_bbfSum_of_patchDet
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (hdet : ∀ j, firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (i.2 j) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 j)).2.2 D.cutoff.weights).det ≠ 0)
    (hphys : FirstTreePhysicalSupport (Finset.univ.image v)) :
    ∃ phase : Fin (i.1 + 1) → ℂ, (∀ j, ‖phase j‖ = 1) ∧
      torusFirstStepBulkOrderedTuple Q D L M sites v i =
        torusFirstStepBulkPatchBBFSum Q D L M sites v i phase := by
  let P := Finset.univ.image v
  let d := firstTreeSupportWindowSize sites P
  let U := firstTreeWindowLabels sites d P
  obtain ⟨phase, hphase, hpatch⟩ :=
    torusFirstStep_bulkCanonicalSourceCumulant_eq_phase_smul_of_patchDet Q L M D.cutoff
      (fun _ => 1) D.profile.toFun D.cutoff.d.val 1 (firstTreeWindowSite sites d) i.2 hdet
  refine ⟨phase, hphase, ?_⟩
  unfold torusFirstStepBulkOrderedTuple
  rw [initialEndpoint_signedGlobalCoefficient_eq, firstBulkZeroSourceGlobalCoefficient_eq]
  unfold firstTreeSourceGlobalCoefficient
  rw [ite_eq_left hphys]
  change initialEndpoint_orderingSign v *
    ((monomialBasis d).coord U
      (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val 1 (firstTreeWindowSite sites d) i) *
        initialEndpoint_supportSign sites P) = _
  rw [firstTreeCanonicalSourceSeriesTerm, hpatch, map_smul, map_smul]
  unfold firstTreeCanonicalCumulant
  rw [torusFirstStep_patchCumulantCoordinate_eq_bbfSum,
    torusFirstStep_bbfCoordinateSum_eq_tsum]
  unfold torusFirstStepBulkPatchBBFSum
  simp only [smul_eq_mul, Finset.prod_mul_distrib]
  ring

/-- The full bulk row is the twisted sum over output lifts and canonical
input tuples, with the regular tuples expanded into signed BBF summands
and the exceptional tuples retained with their initial-size reserve. -/
theorem torusFirstStep_bulkImageRow_eq_bbfSum_of_sizeMoment
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (n : ℕ)
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (q : TorusFirstStepImageRow Γ n) (c threshold : ℝ) (hc : 0 ≤ c)
    (hdet : ∀ p, firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0) :
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let row (γ : Fin (n + 1) → Γ) :=
      let x : Fin (n + 2) → HexCoord :=
        Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
      fun j => firstTreePlanarOccurrence (x j, q.1 j)
    let twist (γ : Fin (n + 1) → Γ) := ∏ j, τ q.1 j (γ j)
    let value (p : (Fin (n + 1) → Γ) × I) :=
      twist p.1 * torusFirstStepBulkOrderedTuple Q D L M sites (row p.1) p.2
    let large (p : (Fin (n + 1) → Γ) × I) :=
      ∃ j, threshold ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ)
    let big (p : (Fin (n + 1) → Γ) × I) := if large p then value p else 0
    let mass (p : (Fin (n + 1) → Γ) × I) :=
      Real.exp (c * firstSourceTupleSize p.2) * ‖value p‖
    Summable mass →
    ∃ phase : (p : (Fin (n + 1) → Γ) × I) → Fin (p.2.1 + 1) → ℂ,
      (∀ p j, ‖phase p j‖ = 1) ∧
      torusFirstStepImageBulkRow Γ
        (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
          D.profile.toFun D.cutoff.d.val sites) n τ q =
        (∑' p, if large p then 0 else twist p.1 *
          torusFirstStepBulkPatchBBFSum Q D L M sites (row p.1) p.2 (phase p)) +
        ∑' p, big p ∧
      Summable (fun p => ‖big p‖) ∧
      (∑' p, ‖big p‖) ≤ Real.exp (-c * threshold) * ∑' p, mass p := by
  intro I row twist value large big mass hs
  have hphysical (γ : Fin (n + 1) → Γ) : FirstTreePhysicalSupport (Finset.univ.image (row γ)) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    change (if q.1 j then (0 : Fin 4) else 1) = 0 ∨ (if q.1 j then (0 : Fin 4) else 1) = 1
    split <;> simp
  have he (p : (Fin (n + 1) → Γ) × I) :=
    torusFirstStep_bulkOrderedTuple_eq_bbfSum_of_patchDet Q D L M sites (row p.1) p.2
      (fun j => hdet (p.2.2 j)) (hphysical p.1)
  choose phase hphase hvalue using he
  obtain ⟨hrow, hsum, hbudget⟩ :=
    torusFirstStep_bulkImageRow_exceptionalSplit_of_sizeMoment Q D L M sites Γ n τ q c threshold hc hs
  refine ⟨phase, hphase, hrow.trans ?_, hsum, hbudget⟩
  congr 1
  apply tsum_congr
  intro p
  change (if large p then 0 else value p) = _
  unfold value
  rw [hvalue p]

/-- Fixing the ordered input patterns leaves a finite choice of their fat
parts, represented by the subset of input vertices carrying that part. -/
private noncomputable def bulkTupleSplitEquiv :
    (Σ t : FirstTreeInputTupleIndex RGPlanarPattern, Finset (Fin (t.1 + 1))) ≃
      FirstTreeInputTupleIndex FirstTreeCanonicalInput where
  toFun i := ⟨i.1.1, fun j => (i.1.2 j, decide (j ∈ i.2))⟩
  invFun p := ⟨⟨p.1, fun j => (p.2 j).1⟩, Finset.univ.filter (fun j => (p.2 j).2)⟩
  left_inv := by
    rintro ⟨⟨r, p⟩, E⟩
    have h : Finset.univ.filter (fun j => decide (j ∈ E) = true) = E := by
      ext j
      simp
    exact congrArg (fun E' => (⟨⟨r, p⟩, E'⟩ :
      Σ t : FirstTreeInputTupleIndex RGPlanarPattern, Finset (Fin (t.1 + 1)))) h
  right_inv := by
    rintro ⟨r, p⟩
    apply congrArg (fun f : Fin (r + 1) → FirstTreeCanonicalInput =>
      (⟨r, f⟩ : FirstTreeInputTupleIndex FirstTreeCanonicalInput))
    funext j
    apply Prod.ext
    · rfl
    · simp

/-- The planar BBF row grouped in the order used for the torus: first
the ordered tuple of original patterns, then the subset taking the fat
scalar part. The lift and all exterior signs are retained, and the size
test is independent of the thin/fat choice. -/
theorem torusFirstStep_bulkImageRow_eq_splitBBFSum_of_sizeMoment
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (n : ℕ)
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (q : TorusFirstStepImageRow Γ n) (c threshold : ℝ) (hc : 0 ≤ c)
    (hdet : ∀ p, firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 D.cutoff.weights).det ≠ 0) :
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let J := FirstTreeInputTupleIndex RGPlanarPattern
    let tag (p : J) (E : Finset (Fin (p.1 + 1))) : I :=
      ⟨p.1, fun j => (p.2 j, decide (j ∈ E))⟩
    let row (γ : Fin (n + 1) → Γ) :=
      let x : Fin (n + 2) → HexCoord :=
        Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
      fun j => firstTreePlanarOccurrence (x j, q.1 j)
    let twist (γ : Fin (n + 1) → Γ) := ∏ j, τ q.1 j (γ j)
    let value (p : (Fin (n + 1) → Γ) × I) :=
      twist p.1 * torusFirstStepBulkOrderedTuple Q D L M sites (row p.1) p.2
    let large (p : J) := ∃ j, threshold ≤ (rgPlanarPatternSize (p.2 j) : ℝ)
    let mass (p : (Fin (n + 1) → Γ) × I) :=
      Real.exp (c * firstSourceTupleSize p.2) * ‖value p‖
    Summable mass →
    ∃ phase : (p : (Fin (n + 1) → Γ) × I) → Fin (p.2.1 + 1) → ℂ,
      (∀ p j, ‖phase p j‖ = 1) ∧
      (∀ γ p E, torusFirstStepBulkOrderedTuple Q D L M sites (row γ) (tag p E) =
        torusFirstStepBulkPatchBBFSum Q D L M sites (row γ) (tag p E) (phase (γ, tag p E))) ∧
      torusFirstStepImageBulkRow Γ
        (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
          D.profile.toFun D.cutoff.d.val sites) n τ q =
        (∑' p : (Fin (n + 1) → Γ) × J, if large p.2 then 0 else
          ∑ E : Finset (Fin (p.2.1 + 1)), twist p.1 *
            torusFirstStepBulkPatchBBFSum Q D L M sites (row p.1) (tag p.2 E)
              (phase (p.1, tag p.2 E))) +
        (∑' p : (Fin (n + 1) → Γ) × J, if large p.2 then
          ∑ E : Finset (Fin (p.2.1 + 1)), value (p.1, tag p.2 E) else 0) := by
  classical
  intro I J tag row twist value large mass hs
  let A := (Fin (n + 1) → Γ) × J
  let e₀ : (Σ p : A, Finset (Fin (p.2.1 + 1))) ≃
      (Fin (n + 1) → Γ) × (Σ p : J, Finset (Fin (p.1 + 1))) :=
    ⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩), fun p => ⟨(p.1, p.2.1), p.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e := e₀.trans ((Equiv.refl _).prodCongr bulkTupleSplitEquiv)
  have he (p : A) (E : Finset (Fin (p.2.1 + 1))) : e ⟨p, E⟩ = (p.1, tag p.2 E) := rfl
  have hphysical (γ : Fin (n + 1) → Γ) : FirstTreePhysicalSupport (Finset.univ.image (row γ)) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    change (if q.1 j then (0 : Fin 4) else 1) = 0 ∨ (if q.1 j then (0 : Fin 4) else 1) = 1
    split <;> simp
  choose phase hphase hvalue using fun p : (Fin (n + 1) → Γ) × I =>
    torusFirstStep_bulkOrderedTuple_eq_bbfSum_of_patchDet Q D L M sites (row p.1) p.2
      (fun j => hdet (p.2.2 j)) (hphysical p.1)
  refine ⟨phase, hphase, fun γ p E => hvalue (γ, tag p E), ?_⟩
  have hrow := (torusFirstStep_bulkImageRow_exceptionalSplit_of_sizeMoment
    Q D L M sites Γ n τ q c threshold hc hs).1
  rw [hrow]
  have habs : Summable (fun p => ‖value p‖) := hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _)))
  let cut (p : (Fin (n + 1) → Γ) × I) := ∃ j, threshold ≤ (rgPlanarPatternSize (p.2.2 j).1 : ℝ)
  have regroup (f : ((Fin (n + 1) → Γ) × I) → ℂ) (hf : Summable (fun p => ‖f p‖)) :
      (∑' p, f p) = ∑' p : A, ∑ E : Finset (Fin (p.2.1 + 1)), f (p.1, tag p.2 E) := by
    rw [← e.tsum_eq f]
    change (∑' p, (f ∘ e) p) = _
    rw [(e.summable_iff.mpr hf.of_norm).tsum_sigma' (fun _ => Summable.of_finite)]
    apply tsum_congr
    intro p
    simp only [tsum_fintype, Function.comp_apply, he]
  change (∑' p, if cut p then 0 else value p) + (∑' p, if cut p then value p else 0) = _
  congr 1
  · rw [regroup _ (habs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by split <;> simp))]
    apply tsum_congr
    intro p
    by_cases hp : large p.2
    · simp only [show ∀ E, cut (p.1, tag p.2 E) ↔ large p.2 from fun _ => Iff.rfl, hp, ite_true, Finset.sum_const_zero]
    · simp only [show ∀ E, cut (p.1, tag p.2 E) ↔ large p.2 from fun _ => Iff.rfl, hp, ite_false]
      exact Finset.sum_congr rfl (fun E _ => congrArg (twist p.1 * ·) (hvalue (p.1, tag p.2 E)))
  · rw [regroup _ (habs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by split <;> simp))]
    apply tsum_congr
    intro p
    simp only [show ∀ E, cut (p.1, tag p.2 E) ↔ large p.2 from fun _ => Iff.rfl]
    split <;> simp_all

end TiltedIsing.Impl.RG
