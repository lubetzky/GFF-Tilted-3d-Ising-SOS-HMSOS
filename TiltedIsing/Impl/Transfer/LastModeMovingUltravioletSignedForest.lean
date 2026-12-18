-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTreeLift
public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Signed ultraviolet vacuum summands on rooted lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- When the tree uses every pair, the residual determinant and its cube
integral are one, for the moving torus covariance and every planar lift. -/
theorem lastMode_movingVacuum_residualIntegral_eq_one
    {m q : ℕ} (S : Finset (ForestPair (Fin (m + 1))))
    (h : ContractionHistory q S.toList.length) (he : q - S.toList.length = 0)
    (b w : Fin q → Fin (m + 1)) (C : Matrix (Fin q) (Fin q) ℂ) :
    (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C s h).det) = 1 := by
  let : IsEmpty (Fin (q - S.toList.length)) := ⟨fun i => (Fin.cast he i).elim0⟩
  simp only [Matrix.det_isEmpty]
  simp [Measure.real, Real.volume_Icc_pi]

/-- Compare a signed, vacuum-degree BBF summand of the actual moving
covariance with its principal images rooted at an input cell. The
normally summable unsigned residual error is sufficient to obtain the
signed identity and its norm bound. The input coefficient and logarithm
factorial can be attached after this comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_signedForest_defect_of_residualMass
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    {q d : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + 0))
    (hr : ∀ i, (rows i).1 = a.blackVertex i) (hc : ∀ j, (cols j).1 = a.whiteVertex j)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length)
    (hcompat : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    (root : Fin (m + 1)) (cells : Finset HexCoord) (x : HexCoord)
    (hcell : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord))
    (hx : QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
      cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis))) :
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    let entry (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (cols j).1 l (cols j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols j).1 l + (Z.val (cols j).1).val)
          (w (rows i).1 (rows i).2 + (Z.val (rows i).1).val) 0
    let det M := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex M s h).det
    let line Z := contractionCovarianceProduct (entry Z) h
    let err Z := line Z * (det C - det (entry Z))
    let planar Z := torusFirstStepBBFCoordinateSummand (d := d) a (entry Z) Fin.elim0 ∅ S h Fin.elim0
    let torus := torusFirstStepBBFCoordinateSummand (d := d) a C Fin.elim0 ∅ S h Fin.elim0
    (q - S.toList.length ≠ 0 → Summable (fun Z => ‖err Z‖)) →
      Summable planar ∧
      torus - (∑' Z, planar Z) = (a.wickSign * (contractionHistorySign h : ℂ)) * (∑' Z, err Z) ∧
      (q - S.toList.length = 0 → torus = ∑' Z, planar Z) := by
  intro C RootedLift entry det line err planar torus hmass
  have hzero (he : q - S.toList.length = 0) (Z : RootedLift) : err Z = 0 := by
    dsimp only [err, det]
    rw [lastMode_movingVacuum_residualIntegral_eq_one S h he,
      lastMode_movingVacuum_residualIntegral_eq_one S h he, sub_self, mul_zero]
  have herr : Summable (fun Z => ‖err Z‖) := by
    by_cases he : q - S.toList.length = 0
    · simpa only [hzero he, norm_zero] using (summable_zero : Summable (fun _ : RootedLift => (0 : ℝ)))
    · exact hmass he
  have hends (i : Fin S.toList.length) :=
    contractionHistoryCompatible_get S.toList a.blackVertex a.whiteVertex h hcompat i
  have hline : HasSum line (contractionCovarianceProduct C h) := by
    refine (lastMode_movingSelectedTreeLines_hasSum_of_rootCell patch K F z y b w hb hw rows cols S hS h
      root cells x hcell hx (by simpa only [hr, hc] using hends)).congr_fun fun Z => ?_
    exact (torusFirstStep_contractionCovarianceProduct_eq_selectedLines (entry Z) h)
  let sign := a.wickSign * (contractionHistorySign h : ℂ)
  have hs (M : Matrix (Fin q) (Fin q) ℂ) :
      torusFirstStepBBFCoordinateSummand (d := d) a M Fin.elim0 ∅ S h Fin.elim0 =
        sign * (contractionCovarianceProduct M h * det M) := by
    have hzero : (monomialBasis d).coord ∅
        (ExteriorAlgebra.ιMulti ℂ 0 (fun j => Pi.single (Fin.elim0 j) 1)) = 1 := by
      rw [ExteriorAlgebra.ιMulti_zero_apply, ← monomialBasis_empty]
      simp
    simp only [torusFirstStepBBFCoordinateSummand, Finset.univ_eq_empty, Finset.prod_empty,
      hzero, mul_one, sign, det, mul_assoc]
  have hseries : HasSum (fun Z => sign * (line Z * det C) - sign * err Z)
      (torus - sign * ∑' Z, err Z) := by
    rw [show torus = sign * (contractionCovarianceProduct C h * det C) from hs C]
    exact ((hline.mul_right (det C)).mul_left sign).sub (herr.of_norm.hasSum.mul_left sign)
  have hp : HasSum planar (torus - sign * ∑' Z, err Z) := by
    refine hseries.congr_fun fun Z => ?_
    change torusFirstStepBBFCoordinateSummand (d := d) a (entry Z) Fin.elim0 ∅ S h Fin.elim0 = _
    rw [hs]
    dsimp only [err, line]
    ring
  refine ⟨hp.summable, by rw [hp.tsum_eq]; ring, fun he => ?_⟩
  rw [hp.tsum_eq]
  simp only [hzero he, tsum_zero, mul_zero, sub_zero]

end TiltedIsing.Impl.Transfer
