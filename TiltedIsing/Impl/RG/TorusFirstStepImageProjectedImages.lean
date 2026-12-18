-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarLift
public import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchGram
import Mathlib.Tactic

/-! # Images of the selected torus covariance on projected canonical patches

The torus side of the comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) expands each entry of the
selected torus covariance of the projected canonical patches into period images:
"the periodized propagator with character θ is the sum over the period lattice of
the plane propagator at the translated positions, multiplied by unit phases".
The comparison needs the images centred at a LIFT of the inputs, so that the zero
image is the planar entry of the lifted configuration.

`torusFirstStep_projectedSelectedFast_images`: for every choice of period lifts
`z v` of the inputs, the entry `(i, j)` of the selected torus covariance is the
absolutely convergent sum of its images centred at the lifted endpoints, and the
zero image is the planar selected covariance (`firstTreePatchCovariance`) of the
reference canonical patches translated by `z v`, multiplied by the row phase of
the lifted white endpoint and the column phase of the lifted column. These are the
`hzero`/`htotal` entries of `torusFirstStep_selectedResidual_commonImage_of_slotGram`
before the Gram representation.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- A period translate projects to the same quotient point. -/
theorem quotientMk_add_period (T : RGTorusShape) (x : HexCoord) (z : rgPeriodLattice T.basis) :
    ((x + z.val : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) = (x : HexCoord ⧸ _) := by
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff z.val).mpr z.property, add_zero]

theorem selectedPatchFourierCoord_sub_eq_mode (b w : HexCoord) :
    selectedPatchFourierCoord (-b) - selectedPatchFourierCoord (-w) =
      torusFirstStepModeCoordinates (w - b) := by
  unfold selectedPatchFourierCoord
  change (_ : HexCoord) = ((w - b).1, -(w - b).2)
  ext <;> simp <;> ring

/-- The unit phase of a selected column at its own centre: the white-site
character for a transformed column, and the black-site gauge for an identity
column (the same phase as `torusFirstTreesPhysicalColumnPhase`). -/
@[expose] noncomputable def torusFirstStepProjectedColumnPhase (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n) : ℂ :=
  if S.patch j = none then
    torusFirstStepModeGauge y *
      torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (S.black j))
  else torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (S.white j))

theorem torusFirstStepProjectedColumnPhase_norm (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n) :
    ‖torusFirstStepProjectedColumnPhase y S j‖ = 1 := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  unfold torusFirstStepProjectedColumnPhase
  split <;> simp [hg, torusFirstStepOrientationCharacter_norm]

/-- One term of the zero image of a selected column, for a selected matrix that
is diagonally gauge equivalent to the planar one (as for projected canonical
patches, `torusFirstStep_projectedCanonicalPatch_matrix_gauge`). -/
theorem torusFirstStep_gaugedColumn_zeroImage_term
    (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n t : ℕ} (S : SelectedPatchSupport n t) (Kt : Matrix (Fin n) (Fin n) ℂ)
    (hK : Kt = Matrix.diagonal (fun i => if S.patch i = none then 1 else
        (torusFirstStepModeGauge y)⁻¹ *
          (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹) *
      selectedPatchMatrix S D.cutoff.weights *
      Matrix.diagonal (fun j => if S.patch j = none then 1 else
        rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))))
    (z w : HexCoord) (l j : Fin n) :
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    Kt l j * torusFirstStepFastPairImage T D y (S.black l + z) w 0 =
      ((τ (R w))⁻¹ * τ (R z) * torusFirstStepProjectedColumnPhase y S j) *
        (selectedPatchMatrix S D.cutoff.weights l j *
          firstIntegrationFastKernel D.cutoff (R (w - (S.black l + z)))) := by
  dsimp only
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  have hτ (x : HexCoord) : torusFirstStepOrientationCharacter y x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  have hloc (x : HexCoord) :
      rgTorusLocalTwistGauge y x = torusFirstStepOrientationCharacter y x :=
    torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2 x
  have hz : S.white j - honeycombOffset 2 = S.white j := by
    rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl, sub_zero]
  have hz0 : ((0 : torusFirstStepModePeriodLattice T) : HexCoord) = 0 := rfl
  have hbl : torusFirstStepModeCoordinates (S.black l + z) =
      torusFirstStepModeCoordinates (S.black l) + torusFirstStepModeCoordinates z :=
    map_add torusFirstStepModeCoordinates _ _
  subst hK
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold torusFirstStepFastPairImage torusFirstTreesWhiteSiteGauge torusFirstTreesBlackSiteGauge
    torusFirstStepProjectedColumnPhase
  rw [hz0, AddChar.map_zero_eq_one, add_zero, hbl, AddChar.map_add_eq_mul]
  simp only [hloc, hz, sub_add_eq_sub_sub]
  by_cases hl : S.patch l = none
  · by_cases hlj : l = j
    · subst hlj
      simp only [hl, ite_true, selectedPatchMatrix]
      first | (field_simp; ring) | field_simp
    · simp [hl, hlj, selectedPatchMatrix]
  · by_cases hsame : S.patch j = S.patch l
    · have hj : S.patch j ≠ none := hsame ▸ hl
      simp only [hl, hj, ite_false, selectedPatchMatrix, hsame, ite_true]
      have h1 := hτ (torusFirstStepModeCoordinates (S.black l))
      have h2 := hτ (torusFirstStepModeCoordinates w)
      first | (field_simp; ring) | field_simp
    · simp [hl, hsame, selectedPatchMatrix]

/-- **Images of the selected torus covariance at a lift.** For period lifts `z v`
of the inputs of a canonical tuple whose patterns embed, the selected torus
covariance entry `(i, j)` of the projected canonical patches is the sum of its
period images centred at the lifted endpoints, and the zero image is the planar
selected covariance of the reference patches translated by `z`, times the unit
row phase of the lifted white endpoint and the column phase of the lifted column. -/
theorem torusFirstStep_projectedSelectedFast_images
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hpatch : ∀ v (k : Fin (firstTreeCanonicalInputData L M (p v)).2.1), ∃ V : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (firstTreeCanonicalInputData L M (p v)).2.2.patch i = some k →
        (firstTreeCanonicalInputData L M (p v)).2.2.black i ∈ V ∧
          (firstTreeCanonicalInputData L M (p v)).2.2.white i ∈ V)
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let i := firstTreePatchEnum n a
    let j := firstTreePatchEnum n b
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let S'' v := (S v).translate (z v).val
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let image (γ : torusFirstStepModePeriodLattice T) :=
      ∑ l, K j.1 l j.2 * torusFirstStepFastPairImage T D y ((S'' j.1).black l)
        ((S'' i.1).white i.2) γ
    Summable (fun γ => ‖image γ‖) ∧
    HasSum image (torusFirstTreesSelectedCovariance K
        (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y) a b) ∧
    image 0 = ((τ (R ((S'' i.1).white i.2)))⁻¹ * τ (R (z j.1).val) *
        torusFirstStepProjectedColumnPhase y (S j.1) j.2) *
      firstTreePatchCovariance S'' D.cutoff a b := by
  intro n i j S ST K S'' τ R image
  have hb (v : Fin (r + 1)) (l : Fin (n v)) :
      (↑((S'' v).black l) : HexCoord ⧸ rgPeriodLattice T.basis) = ((ST v).black l).val.1 :=
    quotientMk_add_period T _ (z v)
  have hw (v : Fin (r + 1)) (l : Fin (n v)) :
      (↑((S'' v).white l) : HexCoord ⧸ rgPeriodLattice T.basis) = ((ST v).white l).val.1 :=
    quotientMk_add_period T _ (z v)
  obtain ⟨hs, hsum⟩ := torusFirstStep_selectedFastLine_hasSum ST K D y
    (fun v l => (S'' v).black l) (fun v l => (S'' v).white l) hb hw i j
  change HasSum image (torusFirstTreesSelectedCovariance K
    (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    ((firstTreePatchEnum n).symm (firstTreePatchEnum n a))
    ((firstTreePatchEnum n).symm (firstTreePatchEnum n b))) at hsum
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hsum
  refine ⟨hs, hsum, ?_⟩
  -- the zero image
  have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge T L M (p j.1) (hi j.1)
    D.cutoff.weights y hy0 hy1 hy2 (hpatch j.1)
  have hterm (l : Fin (n j.1)) := torusFirstStep_gaugedColumn_zeroImage_term T D y hy0 hy1 hy2
    (S j.1) (K j.1) hK (z j.1).val ((S'' i.1).white i.2) l j.2
  change (∑ l, K j.1 l j.2 * torusFirstStepFastPairImage T D y ((S j.1).black l + (z j.1).val)
    ((S'' i.1).white i.2) 0) = _
  rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.mul_sum]
  congr 1
  rw [firstTreePatchCovariance_apply]
  change _ = ∑ k, selectedPatchMatrix ((S j.1).translate (z j.1).val) D.cutoff.weights k j.2 *
    firstIntegrationFastKernel D.cutoff
      (selectedPatchFourierCoord (-((S j.1).black k + (z j.1).val)) -
        selectedPatchFourierCoord (-((S i.1).white i.2 + (z i.1).val)))
  rw [selectedPatchMatrix_translate]
  apply Finset.sum_congr rfl
  intro l _
  rw [selectedPatchFourierCoord_sub_eq_mode]
  rfl

end TiltedIsing.Impl.RG
