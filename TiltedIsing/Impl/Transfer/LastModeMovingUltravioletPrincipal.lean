-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletImage
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumPhases
import TiltedIsing.Impl.RG.TorusFirstStepImageBBFGauge
import Mathlib.Tactic

/-! # The signed planar term of a canonical moving vacuum lift -/

public section

open scoped Classical

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann

private theorem movingColumn_zeroImage_term
    (T : RGTorusShape) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {n t : ℕ} (S : SelectedPatchSupport n t) (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K = Matrix.diagonal (fun i => if S.patch i = none then 1 else
        (torusFirstStepModeGauge y)⁻¹ *
          (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹) *
      selectedPatchMatrix S w *
      Matrix.diagonal (fun j => if S.patch j = none then 1 else
        rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))))
    (lift x : HexCoord) (l j : Fin n) :
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    K l j * lastMode_movingFastPairImage T F z y (S.black l + lift) x 0 =
      ((τ (R x))⁻¹ * τ (R lift) * torusFirstStepProjectedColumnPhase y S j) *
        (selectedPatchMatrix S w l j *
          dressedSourceFastSpatialMatrixElement F z (R (x - (S.black l + lift)))) := by
  dsimp only
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  have hτ (x : HexCoord) : torusFirstStepOrientationCharacter y x ≠ 0 :=
    (torusFirstStepOrientationCharacter y).val_isUnit x |>.ne_zero
  have hloc (x : HexCoord) :
      rgTorusLocalTwistGauge y x = torusFirstStepOrientationCharacter y x :=
    torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2 x
  have hz : S.white j - honeycombOffset 2 = S.white j := by
    rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl, sub_zero]
  have hz0 : ((0 : torusFirstStepModePeriodLattice T) : HexCoord) = 0 := rfl
  subst K
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, lastMode_movingFastPairImage,
    torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge, torusFirstStepProjectedColumnPhase,
    hz0, AddChar.map_zero_eq_one, AddChar.inv_apply, map_neg, neg_zero, one_mul, add_zero,
    map_add torusFirstStepModeCoordinates, AddChar.map_add_eq_mul, hloc, hz]
  by_cases hl : S.patch l = none
  · by_cases hlj : l = j
    · subst j
      simp only [hl, ite_true, selectedPatchMatrix]
      ring
    · simp [hl, hlj, selectedPatchMatrix]
  · by_cases hsame : S.patch j = S.patch l
    · have hj : S.patch j ≠ none := hsame ▸ hl
      simp only [hl, hj, ite_false, selectedPatchMatrix, hsame, ite_true]
      field_simp [hg, hτ] <;> ring
    · simp [hl, hsame, selectedPatchMatrix]

/-- At vacuum degree on a regular canonical lift, the phases of the
moving principal covariance and the canonical torus input coefficients
cancel. The signed summand uses the planar moving fast kernel on the
same lifted supports (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_principalTerm_eq
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ A.tori)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {r d : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Z : Fin (r + 1) → HexCoord) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    ∀ (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))))),
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ (hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack),
    firstTreeRoleCount role .external = 0 →
    let q := firstTreeRoleCount role .fastBlack
    let row i := firstTreePatchEnum n (idx (firstTreeRoleBlackSlot role hbal i))
    let col j := firstTreePatchEnum n (idx (firstTreeRoleWhiteSlot role hbal j))
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (col j).1 l (col j).2 * lastMode_movingFastPairImage T F z y
        ((Sc (col j).1).black l + Z (col j).1)
        ((Sc (row i).1).white (row i).2 + Z (row i).1) 0
    let CP : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (Sc (col j).1) w l (col j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((Sc (row i).1).white (row i).2 + Z (row i).1) -
              ((Sc (col j).1).black l + Z (col j).1)))
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
        (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
        (selectedPatchMatrix (Sc v) w).det)
    ∀ (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
      (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length),
    ΦT * torusFirstStepBBFCoordinateSummand (d := d) a CT Fin.elim0 ∅ S h Fin.elim0 =
      ΦP * torusFirstStepBBFCoordinateSummand (d := d) a CP Fin.elim0 ∅ S h Fin.elim0 := by
  intro n Sc label idx P role hbal hvac q row col K CT CP ΦT ΦP a S h
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let gB (i : Fin q) := (τ (R ((Sc (row i).1).white (row i).2 + Z (row i).1)))⁻¹
  let gW (j : Fin q) := τ (R (Z (col j).1)) *
    torusFirstStepProjectedColumnPhase y (Sc (col j).1) (col j).2
  have hCT : CT = torusFirstStepImageGaugeMatrix gB gW CP := by
    ext i j
    change (∑ l, _) = gB i * (∑ l, _) * gW j
    rw [mul_comm _ (gW j), ← mul_assoc, mul_comm (gW j) (gB i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [movingColumn_zeroImage_term T w F z y hy₀ hy₁ hy₂ (Sc (col j).1) (K (col j).1)
      (torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small A T hT L M
        (p (col j).1) (hi (col j).1) (hsmall (col j).1) w y hy₀ hy₁ hy₂)
      (Z (col j).1) ((Sc (row i).1).white (row i).2 + Z (row i).1) l (col j).2]
    dsimp only [gB, gW, τ, R]
    ring
  have hsign := torusFirstStep_bbfCoordinateSummand_gauge (d := d) a CP gB gW
    Fin.elim0 Fin.elim0 (fun _ => 1) ∅ S h Fin.elim0
  have hempty (g : Fin 0 → GeneratorSpace d) : g = Fin.elim0 := Subsingleton.elim _ _
  simp only [hempty, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hsign
  have hphase : ΦT * ((∏ i, gB i) * ∏ j, gW j) = ΦP :=
    witnessFirstStepVacuum_slotPhase_prefactor A T hT Q L M p hi hsmall w y hy₀ hy₁ hy₂ Z P hbal hvac
  rw [hCT, hsign, ← mul_assoc, hphase]

end TiltedIsing.Impl.Transfer
