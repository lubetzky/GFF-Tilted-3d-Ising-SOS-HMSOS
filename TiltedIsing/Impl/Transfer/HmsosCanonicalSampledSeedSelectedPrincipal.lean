-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedAbsolutePrincipal
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedPlanar
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletJointWinding
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPlanarSummand
import Mathlib.Tactic

/-! # The signed principal summand in the shared selected chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- The two fast image conventions agree as complex numbers. The moving
column includes the same Fourier gauge as the sampled site covariance. -/
theorem hmsosSampledUVPairImage_eq_movingFastPairImage
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (y : Fin 3 → ℂ) (b w : HexCoord) (γ : torusFirstStepModePeriodLattice T) :
    hmsosSampledUVPairImage T F z y b w γ = lastMode_movingFastPairImage T F z y b w γ := by
  simp only [hmsosSampledUVPairImage, hmsosSampledUVPlanarLine, lastMode_movingFastPairImage,
    torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge, map_sub,
    AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, AddChar.inv_apply, div_eq_mul_inv,
    mul_inv_rev, inv_inv, AddChar.map_neg_eq_inv]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The exact selected principal term of the positive-degree
winding bound in the physical sampled row. The complex equality carries
the mixed prefactors, including a free-source edge with its own bare
coefficient, and the signed exterior phase at every absolute lift.
The result applies also with an empty residual (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPrincipalTerm_eq_planarLift [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (F₀ : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F₀.toSmall.s₀.val F₀.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F₀ z x‖))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot
      (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack)
    (a : GaussianOccurrenceFamily (Fin (r + 1))
      (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external))
    (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    {m : ℕ} (out : Fin (m + 2) → HexVertex)
    (x : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence ((out i).1 +
        (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x i).val, !(out i).2))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleBlackSlot role hbal i)
    let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleWhiteSlot role hbal j)
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role hbal j)
    let δ (j : Fin (firstTreeRoleCount role .external)) :=
      Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j)
    let o (j : Fin (firstTreeRoleCount role .external)) := out (σ j)
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let Sz v := (Sc v).translate (Z v).val
    let rows (i : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (rowIx i)
    let cols (j : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (colIx j)
    let CW : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
      ∑ b, selectedPatchMatrix (Sz (cols j).1) D.cutoff.weights b (cols j).2 *
        dressedSourceFastSpatialMatrixElement F₀ z
          (torusFirstStepModeCoordinates ((Sz (rows i).1).white (rows i).2 -
            (Sz (cols j).1).black b))
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let _gB i := (τ (R ((Sz (rows i).1).white (rows i).2)))⁻¹
    let _gW j := τ (R (Z (cols j).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (cols j).1) (cols j).2
    let entry : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
      ∑ b, K (cols j).1 b (cols j).2 * lastMode_movingFastPairImage T F₀ z y
        ((Sc (cols j).1).black b + (Z (cols j).1).val)
        ((Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val) 0
    let exterior := ∏ j, lastModeUltravioletLiftedExternalEntry K D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val)
      (fun v => (Sc v).black) (fun v => (Sc v).white) (slot j) (o j).2
      (o j).1 (Z (slot j).1.1) (δ j)
    let planar := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    let vT := (torusFirstStepImageSiteEquiv T).symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ out
    let phase := (∏ i, torusFirstStepImageVertexPhase y (out i)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
        (ExteriorAlgebra.ιMulti ℂ (m + 2) (fun i => Pi.single (vT i) 1))
    let ΦT := prefactors.torus
    let ΦP := prefactors.plane
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    Function.Injective vT →
    phase * ΦT * (factor * (contractionCovarianceProduct entry h * exterior) * planar) =
      (((∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2
        (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) * ΦP) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
          (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j)) := by
  intro n Sc label idx role rowIx colIx slot δ o K Sz rows cols CW τ R gB gW entry exterior planar
    eW vT phase ΦT ΦP factor hv
  let γ (l : Fin S.toList.length) := torusFirstStep_periodModeEquiv T
    (Z (rows ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l))).1 -
     Z (cols ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l))).1)
  let β (j : Fin (firstTreeRoleCount role .external)) := torusFirstStep_periodModeEquiv T
    (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)
  have hy : ∀ j, ‖y j‖ = 1 := by
    intro j
    fin_cases j
    · change ‖y 0‖ = 1
      rw [hy0, norm_one]
    · exact hy1
    · exact hy2
  have hEntry (i j) :
      (∑ b, K (cols j).1 b (cols j).2 * hmsosSampledUVPairImage T F₀ z y
        ((Sc (cols j).1).black b) ((Sc (rows i).1).white (rows i).2)
          (torusFirstStep_periodModeEquiv T (Z (rows i).1 - Z (cols j).1))) = entry i j := by
    apply Finset.sum_congr rfl
    intro b _
    rw [hmsosSampledUVPairImage_eq_movingFastPairImage,
      lastMode_movingFastPairImage_eq_principal_at_lifts]
  have hmat : entry = torusFirstStepImageGaugeMatrix gB gW CW := by
    ext i j
    rw [← hEntry i j]
    have H := hmsosSampledUVProjectedSelected_eq_at_lifts F T hT L M F₀ z hs
      D.cutoff.weights y hy0 hy p hi hsmall Z (rows i) (cols j)
      (torusFirstStep_periodModeEquiv T (Z (rows i).1 - Z (cols j).1)) rfl
    have hCW : CW i j = ∑ l, selectedPatchMatrix (Sc (cols j).1) D.cutoff.weights l (cols j).2 *
        dressedSourceFastSpatialMatrixElement F₀ z
          (R (((Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val) -
            ((Sc (cols j).1).black l + (Z (cols j).1).val))) := by
      change (∑ l, selectedPatchMatrix ((Sc (cols j).1).translate (Z (cols j).1).val)
        D.cutoff.weights l (cols j).2 * _) = _
      simp only [selectedPatchMatrix_translate, Sz]
      rfl
    refine H.trans ?_
    rw [torusFirstStepImageGaugeMatrix, hCW]
    change (gB i * gW j) * _ = gB i * _ * gW j
    rw [mul_right_comm]
  have hfast : contractionCovarianceProduct entry h = ∏ l : Fin S.toList.length,
      let i := rows ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm l))
      let j := cols ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm l))
      ∑ b, K j.1 b j.2 * hmsosSampledUVPairImage T F₀ z y
        ((Sc j.1).black b) ((Sc i.1).white i.2) (γ l) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    apply Finset.prod_congr rfl
    intro l _
    exact (hEntry _ _).symm
  have hext : exterior = ∏ j, torusFirstStepProjectedExternalImage T L M D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) p hi 0 (slot j) (o j) (β j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [lastMode_ultravioletLiftedExternal_eq_projectedZero]
    exact (torusFirstStep_projectedExternalImage_shift T L M D y _ _ p hi Z (slot j) (o j) (δ j)).symm
  have H := hmsosSampledUVAbsolutePrincipalTerm_eq_of_prefactors F T hT L M D hprofile F₀ z hs
    y hy0 hy1 hy2 p hi hsmall prefactors P hbal a S h out x sites dW genW hgenW hk σ Z γ β
    (fun _ => rfl) (fun _ => rfl) hv
  have hp : planar = ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (torusFirstStepImageGaugeMatrix gB gW CW) s h).det := by
    unfold planar
    rw [hmat]
  apply Eq.trans (b := phase * ΦT * (factor * (contractionCovarianceProduct entry h * exterior * planar)))
  · exact congrArg (phase * ΦT * ·) (mul_assoc _ _ _)
  · have hm := congrArg₂ (fun x y : ℂ => x * y) hfast hext
    have hl := congrArg (fun x : ℂ => phase * ΦT * (factor * x))
      (congrArg₂ (fun x y : ℂ => x * y) hm hp)
    refine hl.trans ?_
    dsimp (config := { zetaHave := true }) only at H
    dsimp only [ΦT, ΦP, factor, CW, eW, gB, gW, rows, cols, Sz, τ, R,
      phase, vT, K, o, δ, rowIx, colIx, slot, role, idx, label, Sc, n]
    with_reducible exact H

/-- Moving every selected input and exterior position by one common
period leaves the signed principal history unchanged. The source can
therefore be evaluated on all absolute input lifts while the BBF
kernel is computed in the relative output chart. -/
theorem hmsosSampledUVSelectedPrincipal_commonPeriod
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    {q k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (slot : Fin k → FirstTreePatchLabel n) (o : Fin k → Bool)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (occ : GaussianOccurrenceFamily V (q + q + k))
    (Z : V → rgPeriodLattice T.basis) (x : Fin k → HexCoord) (γ : rgPeriodLattice T.basis) :
    let mat (P : V → rgPeriodLattice T.basis) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T F z y
        (b (cols j).1 l + (P (cols j).1).val) (w (rows i).1 (rows i).2 + (P (rows i).1).val) 0
    let ext (P : V → rgPeriodLattice T.basis) (u : Fin k → HexCoord) :=
      ∏ j, lastModeUltravioletLiftedExternalEntry K D y cB cW b w
        (slot j) (o j) (u j) (P (slot j).1.1) 0
    let coeff (P : V → rgPeriodLattice T.basis) (u : Fin k → HexCoord) :=
      contractionCovarianceProduct (mat P) h * ext P u *
        ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S occ.blackVertex occ.whiteVertex (mat P) s h).det
    coeff (fun v => Z v + γ) (fun j => x j + γ.val) = coeff Z x := by
  intro mat ext coeff
  have hmat : mat (fun v => Z v + γ) = mat Z := by
    ext i j
    change (∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T F z y _ _ 0) = _
    apply Finset.sum_congr rfl
    intro l _
    have H := lastMode_movingFastPairImage_eq_principal_at_lifts T F z y
      (b (cols j).1 l + (Z (cols j).1).val) (w (rows i).1 (rows i).2 + (Z (rows i).1).val) γ γ
    exact congrArg (K (cols j).1 l (cols j).2 * ·)
      (by simpa only [AddSubgroup.coe_add, add_assoc, sub_self, map_zero] using H.symm)
  have hext : ext (fun v => Z v + γ) (fun j => x j + γ.val) = ext Z x := by
    unfold ext
    apply Finset.prod_congr rfl
    intro j _
    rw [lastMode_ultravioletLiftedExternalEntry_sub_period,
      lastMode_ultravioletLiftedExternalEntry_sub_period K D y cB cW b w _ _ _ (Z (slot j).1.1)]
    have harg : x j + γ.val + (0 - (Z (slot j).1.1 + γ)).val =
        x j + (0 - Z (slot j).1.1).val := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, ZeroMemClass.coe_zero]
      abel
    simp only [lastModeUltravioletLiftedExternalEntry, harg]
  unfold coeff
  rw [hmat, hext]

end TiltedIsing.Impl.Transfer

end
