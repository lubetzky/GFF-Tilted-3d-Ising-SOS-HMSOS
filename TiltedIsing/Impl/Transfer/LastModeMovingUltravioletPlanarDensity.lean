-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumEmbeddedFibre
public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseMatch
import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarWindow

/-! # The planar vacuum terms with the matched moving covariance -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- The planar counterpart of one rooted moving ultraviolet tuple.
There are no external slots at vacuum degree. The planar coefficient,
complete patch word and moving fast kernel are the data of the
principal summand in the comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastMode_movingPlanarVacuumRootTerm
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (x : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : ℂ :=
  if x ∈ witnessFirstStepPlanarVacuumCells i then
    (monomialBasis 0).coord ∅
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) 0 Fin.elim0 i) /
        ((witnessFirstStepPlanarVacuumCells i).card : ℂ)
  else 0

/-- Resolve the signed moving planar vacuum term into the same complete
patch words used on the torus. The determinant and ordering phase occur
once per input, before the finite BBF sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuumRootTerm_lift_eq_bbfSum_of_patchDet
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (x : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (Z : Fin (i.1 + 1) → HexCoord) (p' : Fin (i.1 + 1) → FirstTreeCanonicalInput)
    (hp : ∀ v, (p' v).1.1.1 = rgTranslatePlanarEdge (Z v) '' (i.2 v).1.1.1)
    (hb : ∀ v, (p' v).2 = (i.2 v).2)
    (hx : x ∈ witnessFirstStepPlanarVacuumCells ⟨i.1, p'⟩) :
    let patch v := (firstTreeCanonicalInputData L M (i.2 v)).2.2.translate (Z v)
    let coeff v := firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 v)
    let cov := firstStepFamilyPatchCovariance patch D member
    let words := firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (i.2 v)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun v => (firstTreeCanonicalInputData L M (i.2 v)).1)
    (∀ v, coeff v ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 v)).2.2 D.weights).det ≠ 0) →
    lastMode_movingPlanarVacuumRootTerm Q L M D member x ⟨i.1, p'⟩ =
      ((∏ v, firstTreeCanonicalWordPhase L M (i.2 v) *
        (coeff v / (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 v)).2.2 D.weights).det)) *
        torusFirstStepBBFCoordinateSum (d := 0) cov (firstTreeInputWordFamily words)
          (fun j => (label j).2) idx idx (fun _ => 0) ∅ /
          ((i.1 + 1).factorial : ℂ)) /
            ((witnessFirstStepPlanarVacuumCells ⟨i.1, p'⟩).card : ℂ) := by
  intro patch coeff cov words label idx hdet
  let e := firstStepFamilyPatchOriginalExternal patch D member 0 (Fin.elim0 : Fin 0 → HexCoord)
  let phase v := firstTreeCanonicalWordPhase L M (i.2 v)
  have hword (v : Fin (i.1 + 1)) :
      coeff v • ((firstTreeCanonicalSourceWord L M (i.2 v)).map
        (fun z => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, z.1⟩, z.2)))).prod =
        phase v • (coeff v • firstTreePatchFullInput e v) := by
    have he := firstTreeCanonicalWordPhase_spec L M (i.2 v) _
      (fun z => firstTreePatchFullVector e (⟨v, z.1⟩, z.2))
    simp only [List.map_append, List.prod_append, List.map_ofFn, Function.comp_def,
      ← ExteriorAlgebra.ιMulti_apply] at he
    rw [he, smul_comm]
    rfl
  have hsource : firstStepFamilyCanonicalSourceCumulant Q L M D member
      (fun _ => 1) 0 (Fin.elim0 : Fin 0 → HexCoord) p' =
        (∏ v, phase v) • firstStepFamilyPatchCumulant patch D member coeff
          (fun _ => 0 : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (i.2 v)).1) →
            GeneratorSpace 0) := by
    rw [lastMode_movingPlanarSourceCumulant_liftReference Q L M D member 0 Fin.elim0
      Z i.2 p' hp hb]
    change gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance patch D member)
      (fun v => coeff v • ((firstTreeCanonicalSourceWord L M (i.2 v)).map
        (fun z => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, z.1⟩, z.2)))).prod) = _
    simp_rw [hword]
    have hdet' (v) (hv : coeff v ≠ 0) : (selectedPatchMatrix (patch v) D.weights).det ≠ 0 := by
      dsimp only [patch]
      rw [selectedPatchMatrix_translate]
      exact hdet v hv
    rw [firstTreeCovarianceCumulant_smul_inputs,
      firstStepFamilyPatchOriginalCumulant_eq patch D member 0 Fin.elim0 coeff hdet']
    rw [show firstStepFamilyPatchConvolutionVector patch D member 0
      (Fin.elim0 : Fin 0 → HexCoord) = (fun _ => 0) by
        funext _ j
        exact Fin.elim0 j]
  rw [lastMode_movingPlanarVacuumRootTerm, ite_eq_left hx, firstStepFamilyCanonicalSourceSeriesTerm,
    hsource, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold firstStepFamilyPatchCumulant
  rw [← firstTreePatchFullInput_insertion,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even _))]
  simp only [phase, patch, selectedPatchMatrix_translate, Finset.prod_mul_distrib, div_eq_mul_inv]
  ring

/-- Read the moving planar covariance on translated reference patches.
Its matrix entries are the principal-image entries after removal of the
torus phases (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarVacuum_liftedCovariance_apply
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (patch : ∀ v, SelectedPatchSupport (n v) (t v)) (Z : V → HexCoord)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (kernel : HexCoord → ℂ) (hkernel : ∀ x, D.covariance.kernel member x = kernel x)
    (i j : Fin (Fintype.card (Σ v, Fin (n v)))) :
    let row := firstTreePatchEnum n i
    let col := firstTreePatchEnum n j
    firstStepFamilyPatchCovariance (fun v => (patch v).translate (Z v)) D member i j =
      ∑ l, selectedPatchMatrix (patch col.1) D.weights l col.2 *
        kernel (torusFirstStepModeCoordinates
          (((patch row.1).white row.2 + Z row.1) - ((patch col.1).black l + Z col.1))) := by
  intro row col
  rw [firstStepFamilyPatchCovariance_apply, selectedPatchMatrix_translate]
  apply Finset.sum_congr rfl
  intro l _
  rw [hkernel]
  have harg :
      selectedPatchFourierCoord (-((patch col.1).black l + Z col.1)) -
        selectedPatchFourierCoord (-((patch row.1).white row.2 + Z row.1)) =
      torusFirstStepModeCoordinates
        (((patch row.1).white row.2 + Z row.1) - ((patch col.1).black l + Z col.1)) := by
    change torusFirstStepModeCoordinates (-_) - torusFirstStepModeCoordinates (-_) = _
    rw [← map_sub, neg_sub_neg]
  rw [← harg]
  rfl

/-- The rooted source-free summand is independent of the absolute
origin, by translation of the signed connected series and its root
weight (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuumRootTerm_translate
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (x z : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    lastMode_movingPlanarVacuumRootTerm Q L M D member (x + z) (firstBulkTupleTranslation z i) =
      lastMode_movingPlanarVacuumRootTerm Q L M D member x i := by
  have hi : Function.Injective (· + z) := fun _ _ => add_right_cancel
  have hmem : x + z ∈ (witnessFirstStepPlanarVacuumCells i).image (· + z) ↔
      x ∈ witnessFirstStepPlanarVacuumCells i := by
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact (hi he) ▸ hy
    · intro h
      exact Finset.mem_image.mpr ⟨x, h, rfl⟩
  have hterm := firstStepFamilyCanonicalSeriesTerm_translate Q L L M M D member
    (fun _ => 1) 0 (Fin.elim0 : Fin 0 → HexCoord) z i
  rw [show (fun j : Fin 0 => Fin.elim0 j + firstBulkFourierShift z) = Fin.elim0 from
    funext fun j => j.elim0] at hterm
  simp only [lastMode_movingPlanarVacuumRootTerm, witnessFirstStepPlanarVacuumCells_translate,
    hmem, Finset.card_image_of_injective _ hi, hterm]

/-- The summed moving planar vacuum density has the same value at each
possible input-cell root (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuumDensity_eq_at_zero
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (x : HexCoord) :
    (∑' i, lastMode_movingPlanarVacuumRootTerm Q L M D member x i) =
      ∑' i, lastMode_movingPlanarVacuumRootTerm Q L M D member 0 i := by
  rw [← (firstBulkTupleTranslation x).tsum_eq (lastMode_movingPlanarVacuumRootTerm Q L M D member x)]
  apply tsum_congr
  intro i
  simpa only [zero_add] using lastMode_movingPlanarVacuumRootTerm_translate Q L M D member 0 x i

/-- Regroup the embedded part of the actual moving planar vacuum by
ordered torus tuples, retaining the absolute root and the thin/fat label
of every planar input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_eq_tsum_canonicalEmbeddedFibres_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (T : RGTorusShape) (x : HexCoord)
    (hs : Summable (lastMode_movingPlanarVacuumRootTerm Q L M D member x)) :
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let Rooted := {p : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) // q x ∈ witnessFirstStepVacuumCells p}
    let E (p : Rooted) := torusFirstStep_canonicalTupleFibreEquiv T p.val.1 p.val.2
    let Embedded (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    (∑' i : WitnessFirstStepEmbeddedVacuumTuple T x,
      lastMode_movingPlanarVacuumRootTerm Q L M D member x i.val) =
      ∑' p : Rooted, ∑' g : {g // Embedded (E p g).val},
        lastMode_movingPlanarVacuumRootTerm Q L M D member x (E p g.val).val := by
  intro q Rooted E Embedded
  let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
  let f (i : WitnessFirstStepEmbeddedVacuumTuple T x) := term i.val
  let fiber := Equiv.sigmaFiberEquiv (witnessFirstStepEmbeddedVacuumTuple_project T x)
  have hf : Summable f := hs.comp_injective Subtype.val_injective
  refine (fiber.tsum_eq f).symm.trans ((fiber.summable_iff.mpr hf).tsum_sigma.trans
    (tsum_congr fun p => ?_))
  obtain ⟨e, he⟩ := witnessFirstStepVacuum_embeddedFibreEquiv T x p
  let g (i : {i : WitnessFirstStepEmbeddedVacuumTuple T x //
      witnessFirstStepEmbeddedVacuumTuple_project T x i = p}) := term i.val.val
  exact (e.tsum_eq g).symm.trans (tsum_congr fun i => congrArg term (he i))

end TiltedIsing.Impl.Transfer
