-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedSummand
public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFGauge
public import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
public import TiltedIsing.Impl.RG.TorusFirstStepImageWindowChart
import Mathlib.Tactic

/-! # The planar summand at the lifts of a joint image (step (e2))

The finite-size comparison of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])
lifts the contraction tree and its external lines. A joint image `(γ, β)` of the
tree lines and the external lines of one BBF summand (images centred at the zero
lift, `torusFirstStep_projectedSummand_jointImages`) determines lifts `Z` of the
inputs and shifts `δ` of the outputs; on these lifts every line image is the
principal (zero) image of the lifted endpoints.

* `torusFirstStep_projectedFastImage_shift`, `torusFirstStep_projectedExternalImage_shift`:
  a line image centred at the zero lift is the zero image at the shifted lifts.
* `torusFirstStep_projectedFastImage_zero_eq`: the zero fast image is the phased
  planar covariance `torusFirstStepPhasedPlanarCovariance` at the lifts.
* `torusFirstStep_projectedSummand_planarLift`: for a consistent joint image, the
  exactly-closing summand `factor · line · planar` of step (e1), multiplied by the
  planar exterior coordinate, is the torus exterior coordinate times the slot
  phases times the planar BBF summand of the lifted patches
  (`torusFirstStepBBFCoordinateSummand` with the planar selected covariance and
  the planar window convolution vectors), in the window labels `k`.

These are proof-structure lemmas, not source statements.
-/

public section

open MeasureTheory
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **Shifting a line image to its lifted endpoints.** For a kernel `f`, the line
image `((τ(R a))⁻¹ τ(R b)) · (τ⁻¹ γ · f(R(a − b) + γ))` at the image
`γ = R(u − v)` is the zero image of the endpoints shifted to `a + u`, `b + v`. -/
theorem torusFirstStep_pairImage_shift (y : Fin 3 → ℂ) (f : HexCoord → ℂ)
    (a b a' b' u v γ : HexCoord) (ha : a' = a + u) (hb : b' = b + v)
    (hγ : γ = torusFirstStepModeCoordinates (u - v)) :
    ((torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates a))⁻¹ *
        torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates b)) *
      ((torusFirstStepOrientationCharacter y)⁻¹ γ *
        f (torusFirstStepModeCoordinates (a - b) + γ)) =
    ((torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates a'))⁻¹ *
        torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates b')) *
      ((torusFirstStepOrientationCharacter y)⁻¹ 0 *
        f (torusFirstStepModeCoordinates (a' - b') + 0)) := by
  subst ha hb hγ
  have harg : torusFirstStepModeCoordinates (a - b) + torusFirstStepModeCoordinates (u - v) =
      torusFirstStepModeCoordinates ((a + u) - (b + v)) := by
    rw [← map_add]
    congr 1
    abel
  rw [harg, add_zero, AddChar.map_zero_eq_one, one_mul]
  simp only [AddChar.inv_apply, map_add, map_sub, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    AddChar.map_sub_eq_div, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **A selected fast line image at its lifted endpoints.** The image of the
selected fast line `(a, b)` centred at the zero lift, at the period
`Z(owner a) − Z(owner b)`, is the zero image centred at the lift `Z`. -/
theorem torusFirstStep_projectedFastImage_shift (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) :
    torusFirstStepProjectedFastImage T L M D y p hi 0 a b
      (torusFirstStep_periodModeEquiv T
        (Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1) a).1 -
          Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1) b).1)) =
    torusFirstStepProjectedFastImage T L M D y p hi Z a b 0 := by
  unfold torusFirstStepProjectedFastImage
  dsimp only
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [torusFirstStep_fastPairImage_eq_principal_at_lifts]
  simp only [SelectedPatchSupport.translate, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero]

/-- **An external line image at its lifted endpoints.** The image of the external
line from the slot `x` to the output lift `o`, centred at the zero lift, at the
period `Z(owner) − δ` (white slot) or `δ − Z(owner)` (black slot), is the zero
image centred at the lift `Z` with the output shifted by `δ`. -/
theorem torusFirstStep_projectedExternalImage_shift (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (rB rW : ℝ) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : HexVertex) (δ : rgPeriodLattice T.basis) :
    torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x o
      (torusFirstStep_periodModeEquiv T (if x.2 then Z x.1.1 - δ else δ - Z x.1.1)) =
    torusFirstStepProjectedExternalImage T L M D y rB rW p hi Z x (o.1 + δ.val, o.2) 0 := by
  rcases x with ⟨⟨v, i⟩, c⟩
  unfold torusFirstStepProjectedExternalImage
  dsimp only
  cases c with
  | true =>
    simp only [ite_true]
    split_ifs with ho
    · congr 1
      exact torusFirstStep_pairImage_shift y _ _ _ _ _ (Z v).val δ.val _
        (by simp only [SelectedPatchSupport.translate, Pi.zero_apply, ZeroMemClass.coe_zero,
          add_zero]) rfl rfl
    · rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with ho
    · congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      exact torusFirstStep_pairImage_shift y _ _ _ _ _ δ.val (Z v).val _ rfl
        (by simp only [SelectedPatchSupport.translate, Pi.zero_apply, ZeroMemClass.coe_zero,
          add_zero]) rfl
    · rfl

/-- **The zero fast image is the phased planar covariance.** On the regular
class, the zero image of the selected fast line `(a, b)` centred at the lift `Z`
is the entry `(a, b)` of `torusFirstStepPhasedPlanarCovariance` at `Z`. -/
theorem torusFirstStep_projectedFastImage_zero_eq {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) :
    torusFirstStepProjectedFastImage T L M D y p hi Z a b 0 =
      torusFirstStepPhasedPlanarCovariance L M D y p (fun v => (Z v).val) a b := by
  have h := (torusFirstStep_projectedSelectedFast_images_of_small F T hT L M D y hy0 hy1 hy2
    p hi hsmall Z a b).2.2
  unfold torusFirstStepProjectedFastImage
  dsimp only at h ⊢
  rw [h]
  unfold torusFirstStepPhasedPlanarCovariance
  simp only [Matrix.of_apply]
  ring

/-- **The planar summand at the lifts of a consistent joint image (step (e2)).**
Fix a BBF summand of the projected canonical patches (residual slot maps
`rowIx, colIx`, external slots `slot` with torus output labels `gen` and output
lifts `o`), lifts `Z` of the inputs and shifts `δ` of the outputs, window labels
`k` of the shifted outputs, and a joint image `(γ, β)` consistent with `(Z, δ)`
(`hγ`, `hβ`). With the normalisation `rB = 1/√d`, `rW = √d` of the tuple
coefficient, the exactly-closing summand `factor · (line · planar)` of
`torusFirstStep_projectedSummand_jointImages`, times the planar exterior
coordinate `coordW`, is the torus exterior coordinate `coordT` times the slot
phases (row phases `gB`, column phases `gW`, external phases and planar output
signs `g`) times the planar BBF summand of the lifted patches: planar selected
covariance `CW`, planar window convolution vectors `eW`, window labels `k`. -/
theorem torusFirstStep_projectedSummand_planarLift {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r d : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {q t : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (U : Finset (Fin (2 * d))) (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory q S.toList.length)
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (UW : Finset (Fin (2 * dW))) (k : Fin t → Fin (2 * dW))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (δ : Fin t → rgPeriodLattice T.basis)
    (hk : ∀ j, firstTreeWindowOutput sites dW (k j) =
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2))
    (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T)
    (β : Fin t → torusFirstStepModePeriodLattice T)
    (hγ : ∀ l, γ l = torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1)
          (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1)
          (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1))
    (hβ : ∀ j, β j = torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast := ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext := ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar := ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det
    let Sz v := (Sc v).translate (Z v).val
    let CW : Matrix (Fin q) (Fin q) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance Sz D.cutoff (rowIx i) (colIx j)
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin q) :=
      (τ (R ((Sz (firstTreePatchEnum n (rowIx i)).1).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin q) := τ (R (Z (firstTreePatchEnum n (colIx j)).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
        (firstTreePatchEnum n (colIx j)).2
    let g (j : Fin t) := torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1)
        (Z (slot j).1.1).val (slot j).1.2 (slot j).2 ((o j).1 + (δ j).val) *
      torusFirstTreesPlanarOutputSign (k j)
    let coordT := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    let coordW := (monomialBasis dW).coord UW
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (k j) 1))
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) * coordT
    factor * (fast * ext * planar) * coordW =
      coordT * ((((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j)) UW S h k) := by
  intro n Sc rowL colL fast ext cube planar Sz CW eW τ R gB gW g coordT coordW factor
  have hgauge : (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
      (fun v => (Z v).val) (rowIx i) (colIx j)) = torusFirstStepImageGaugeMatrix gB gW CW := by
    ext i j
    simp only [torusFirstStepPhasedPlanarCovariance, Matrix.of_apply,
      torusFirstStepImageGaugeMatrix, gB, gW, CW, Sz, Sc, n, τ, R]
    ring
  have hfast : fast = ∏ l, torusFirstStepPhasedPlanarCovariance L M D y p
      (fun v => (Z v).val) (rowL l) (colL l) := Finset.prod_congr rfl fun l _ => by
    rw [hγ l, torusFirstStep_projectedFastImage_shift,
      torusFirstStep_projectedFastImage_zero_eq F T hT L M D y hy0 hy1 hy2 p hi hsmall]
  have hext : ext = ∏ j, g j * eW (slot j) (k j) := Finset.prod_congr rfl fun j _ => by
    rw [hβ j, torusFirstStep_projectedExternalImage_shift,
      torusFirstStep_projectedExternal_zeroImage F T hT L M D hprofile y hy0 hy1 hy2 p hi hsmall
        Z (slot j) _ sites dW (k j) (hk j)]
  have hplanar : planar = ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
      (torusFirstStepImageGaugeMatrix gB gW CW) s h).det := by
    simp only [planar, hgauge]
  have hcov : contractionCovarianceProduct (torusFirstStepImageGaugeMatrix gB gW CW) h =
      ∏ l, torusFirstStepPhasedPlanarCovariance L M D y p (fun v => (Z v).val) (rowL l) (colL l) := by
    rw [← hgauge, torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    rfl
  have hG := torusFirstStep_bbfCoordinateSummand_gauge a CW gB gW (fun j => eW (slot j)) g
    (fun _ => 1) UW S h k
  simp only [Finset.prod_const_one, mul_one] at hG
  rw [← hG]
  unfold torusFirstStepBBFCoordinateSummand
  rw [hcov, hfast, hext, hplanar]
  ring

/-- Permuting the generators of a monomial word multiplies each exterior
coordinate by the sign of the permutation. -/
theorem monomialCoord_perm {N k : ℕ} (u : Fin k → Fin (2 * N)) (σ : Equiv.Perm (Fin k))
    (U : Finset (Fin (2 * N))) :
    (monomialBasis N).coord U
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (u (σ i)) (1 : ℂ))) =
      (σ.sign : ℂ) * (monomialBasis N).coord U
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (u i) (1 : ℂ))) := by
  have h := AlternatingMap.map_perm (ExteriorAlgebra.ιMulti ℂ k)
    (fun i => (Pi.single (u i) (1 : ℂ) : GeneratorSpace N)) σ
  have hc : ((fun i => (Pi.single (u i) (1 : ℂ) : GeneratorSpace N)) ∘ ⇑σ) =
      fun i => Pi.single (u (σ i)) (1 : ℂ) := rfl
  rw [hc] at h
  rw [h, map_zsmul_unit, Units.smul_def, zsmul_eq_mul]

/-- The exterior coordinate of an injective monomial word on its own support is
a sign: its square is one. -/
theorem monomialCoord_image_sq {N k : ℕ} (u : Fin k → Fin (2 * N)) (hu : Function.Injective u) :
    ((monomialBasis N).coord (Finset.univ.image u)
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (u i) (1 : ℂ)))) ^ 2 = 1 := by
  obtain ⟨σ, hσ⟩ := torusFirstStep_monomialWord_eq_sign_smul u hu
  rw [hσ, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

/-- **Step (e2) in the leg labels.** As `torusFirstStep_projectedSummand_planarLift`,
when the torus labels and the window labels are the leg generators `genT`, `genW`
(supports `U = image genT`, `UW = image genW`) composed with one
permutation `σ` of the legs (`genW` injective): the exactly-closing summand `factor · (line · planar)`
equals the `σ`-independent sign `coordT(genT) · coordW(genW)` times the slot
phases times the planar BBF summand of the lifted patches. -/
theorem torusFirstStep_projectedSummand_planarLift_legs {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r d : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {q t : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length)
    (genT : Fin t → Fin (2 * d))
    (σ : Equiv.Perm (Fin t)) (o : Fin t → HexVertex)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (genW : Fin t → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (δ : Fin t → rgPeriodLattice T.basis)
    (hk : ∀ j, firstTreeWindowOutput sites dW (genW (σ j)) =
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2))
    (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T)
    (β : Fin t → torusFirstStepModePeriodLattice T)
    (hγ : ∀ l, γ l = torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1)
          (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum (fun v => (firstTreeCanonicalInputData L M (p v)).1)
          (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1))
    (hβ : ∀ j, β j = torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast := ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext := ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar := ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det
    let Sz v := (Sc v).translate (Z v).val
    let CW : Matrix (Fin q) (Fin q) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance Sz D.cutoff (rowIx i) (colIx j)
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin q) :=
      (τ (R ((Sz (firstTreePatchEnum n (rowIx i)).1).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin q) := τ (R (Z (firstTreePatchEnum n (colIx j)).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
        (firstTreePatchEnum n (colIx j)).2
    let g (j : Fin t) := torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1)
        (Z (slot j).1.1).val (slot j).1.2 (slot j).2 ((o j).1 + (δ j).val) *
      torusFirstTreesPlanarOutputSign (genW (σ j))
    let legSign := (monomialBasis d).coord (Finset.univ.image genT)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT j) 1)) *
      (monomialBasis dW).coord (Finset.univ.image genW)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genW j) 1))
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord (Finset.univ.image genT)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT (σ j)) 1))
    factor * (fast * ext * planar) =
      legSign * ((((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j)) (Finset.univ.image genW)
          S h (fun j => genW (σ j))) := by
  intro n Sc rowL colL fast ext cube planar Sz CW eW τ R gB gW g legSign factor
  let W := (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) *
    torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j)) (Finset.univ.image genW)
      S h (fun j => genW (σ j))
  let wh := a.wickSign * (contractionHistorySign h : ℂ)
  let X := fast * ext * planar
  have H : (wh * (monomialBasis d).coord (Finset.univ.image genT)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT (σ j)) 1))) * X *
      (monomialBasis dW).coord (Finset.univ.image genW)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genW (σ j)) 1)) =
      (monomialBasis d).coord (Finset.univ.image genT)
          (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT (σ j)) 1)) * W :=
    torusFirstStep_projectedSummand_planarLift F T hT L M D hprofile y hy0 hy1 hy2 p hi
      hsmall a rowIx colIx slot (Finset.univ.image genT) S h (fun j => genT (σ j)) o sites dW
      (Finset.univ.image genW) (fun j => genW (σ j)) Z δ hk γ β hγ hβ
  have hW := monomialCoord_image_sq genW hgenW
  have hs : ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h' | h' <;> simp [h']
  rw [monomialCoord_perm genT σ, monomialCoord_perm genW σ] at H
  change (wh * (monomialBasis d).coord (Finset.univ.image genT)
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT (σ j)) 1))) * X = legSign * W
  rw [monomialCoord_perm genT σ]
  linear_combination (((σ.sign : ℤ) : ℂ) * (monomialBasis dW).coord (Finset.univ.image genW)
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genW j) 1))) * H +
    ((monomialBasis dW).coord (Finset.univ.image genW)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genW j) 1)) *
      (monomialBasis d).coord (Finset.univ.image genT)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT j) 1)) * W -
      wh * ((σ.sign : ℤ) : ℂ) * (monomialBasis d).coord (Finset.univ.image genT)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT j) 1)) * X) * hs +
    (-(wh * ((σ.sign : ℤ) : ℂ) ^ 3 * (monomialBasis d).coord (Finset.univ.image genT)
        (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (genT j) 1)) * X)) * hW

end TiltedIsing.Impl.RG

/-! ## Statements (steps of the proof)

* `torusFirstStep_projectedSummand_planarLift` — source: the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] ("On short trees, lifting and projection are inverse and preserve total length, since every pair of lifted positions is at distance less than `λ_N/4`. On this class periodization gives"). Lean: for a
  joint image `(γ, β)` consistent with input lifts `Z` and output shifts `δ` (`hγ`,
  `hβ`), `factor·(line·planar)·coordW = coordT·(ΠgB·ΠgW·Πg)·(planar BBF summand of the
  lifted patches, window labels k)`. Premises: `hprofile : D.profile =
  firstParametersProfile` and the normalisation `rB = 1/√d`, `rW = √d` (those of the
  tuple coefficient), the window-label identification `hk` of the shifted outputs.
* `torusFirstStep_projectedSummand_planarLift_legs` — same with `gen = genT ∘ σ`,
  `k = genW ∘ σ`: the sign is `coordT(genT)·coordW(genW)`, independent of `σ`.
-/
