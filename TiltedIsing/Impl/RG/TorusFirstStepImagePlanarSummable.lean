-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePrincipalSum
public import TiltedIsing.Impl.RG.TorusFirstStepImageTupleExplicit
import Mathlib.Tactic

/-! # Absolute summability of the planar families (route step R6)

The premise `hsum` of `torusFirstStep_tupleDifference_le_explicit`. For one flat index
the planar family `w ↦ λ(w) · Entry_P(w)` is, termwise, the exactly-closing torus term
`rowPhase · ΦT · factor · line(E w) · planar(w.1)` (the termwise form of item (e3),
`torusFirstStep_principalTerm_eq_all`, both sides `0` at a colour mismatch). The planar
residual integral is bounded uniformly in the lifts: by the mass bound of the
exactly-closing residual images (`torusFirstStep_planarResidual_norm_le`) when the residual
is nonempty, and by `1` when it is empty (`torusFirstStep_planarResidual_norm_le_empty`).
The lines are absolutely summable (`torusFirstStep_projectedLines_hasSum`) and `E` is an
equivalence.

Proof structure for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], not a source statement.
-/

public section
open scoped BigOperators Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **The planar residual integral is bounded uniformly in the lifts (nonempty
residual).** -/
theorem torusFirstStep_planarResidual_norm_le {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
    {V : Type} [Fintype V] [LinearOrder V] {q k : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length)
    (bv wv : Fin q → V)
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (ρ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hρ : ∀ (z : Fin (r + 1) → rgPeriodLattice T.basis) i j,
      Summable (fun γ => ‖torusFirstStepProjectedFastImage T L M D y p hi z
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖) ∧
      ∑' γ, ‖torusFirstStepProjectedFastImage T L M D y p hi z
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖ ≤ ρ i j)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) :
    let Rc := max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2))
    let Scn := max (max 1 (Cg / u)) (max 1 (CgP / uP))
    ‖∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S bv wv (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D
          y p (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det‖ ≤
      Rc ^ (k + 1) * Scn ^ (k + 1) + ∑ i, ∑ j, Rc ^ k * Scn ^ k * ρ i j := by
  intro Rc Scn
  obtain ⟨signed, -, hsP, hsm, hle⟩ := torusFirstStep_projectedResidual_weightedImage_integral F T
    hT L M D y hy0 hy1 hy2 p hi hsmall Z Cg u W B hrep CgP uP WP BP hrepP S hS h hk bv wv rowIx
    colIx (fun _ _ _ => 1) ρ (fun _ _ _ => le_rfl) (fun i j => by simpa only [one_mul] using hρ Z i j)
  dsimp only at hsP hsm hle
  have hwt : ∀ i : TorusFirstStepMinorImageIndex (torusFirstStepModePeriodLattice T) (k + 1),
      Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) i = 1 := by
    rintro (_ | _) <;> rfl
  simp only [hwt, one_mul] at hsm hle
  let f := fun i : TorusFirstStepMinorImageIndex (torusFirstStepModePeriodLattice T) (k + 1) =>
    if torusFirstStepMinorClosing i = 0 then signed i else 0
  have hpt : ∀ i, ‖f i‖ ≤ ‖signed i‖ := fun i => by
    simp only [f]
    split_ifs
    · exact le_rfl
    · simp
  have hfs : Summable (fun i => ‖f i‖) := hsm.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  have hP : HasSum f (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S bv wv (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D
          y p (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det) := by
    convert hsP using 1
    rfl
  rw [← hP.tsum_eq]
  calc ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm hfs
    _ ≤ ∑' i, ‖signed i‖ := hfs.tsum_le_tsum hpt hsm
    _ ≤ _ := hle

/-- **The planar residual integral of an empty residual is `1`.** -/
theorem torusFirstStep_planarResidual_norm_le_empty {V : Type} [Fintype V] [LinearOrder V]
    {q : ℕ} (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (h0 : q - S.toList.length = 0) (bv wv : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    ‖∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S bv wv C s h).det‖ ≤ 1 := by
  have : IsEmpty (Fin (q - S.toList.length)) := by
    rw [h0]
    infer_instance
  simp only [Matrix.det_isEmpty, integral_const, measureReal_restrict_apply_univ,
    Real.volume_Icc_pi, sub_zero, Finset.prod_const_one, smul_eq_mul, mul_one]
  simp [Measure.real, Real.volume_Icc_pi]

/-- **The principal term identity for every lift (item (e3), termwise).** The termwise
form of `torusFirstStep_principalSum_eq`: for every `(Z, x)` the exactly-closing torus
term at the joint images `E (Z, x)` equals the planar BBF term of the lifted patches
(both vanish at a colour mismatch). -/
theorem torusFirstStep_principalTerm_eq_all [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β₀ : ℝ} {hβ : β₀ ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β₀ hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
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
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : (Fin (m + 1) → rgPeriodLattice T.basis) → ℕ)
    (genW : ∀ x, Fin (m + 2) → Fin (2 * dW x))
    (hgenW : ∀ x, Function.Injective (genW x))
    (hk : ∀ x i, firstTreeWindowOutput sites (dW x) (genW x i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, x)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (E : ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis)) ≃
      ((Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
            .external) → torusFirstStepModePeriodLattice T))) :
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
    let o (j : Fin (firstTreeRoleCount role .external)) := torusFirstStepLegRep T m q (σ j)
    (∀ Z x,
      (∀ l, (E (Z, x)).1 l = torusFirstStep_periodModeEquiv T
        (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
              (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
          Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
              (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)) ∧
      (∀ j, (E (Z, x)).2 j = torusFirstStep_periodModeEquiv T
        (if (slot j).2 then Z (slot j).1.1 - Fin.cons (α := fun _ => rgPeriodLattice T.basis)
            0 x (σ j)
          else Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j) - Z (slot j).1.1))) →
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T) :=
      ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext (β : Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T) :=
      ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar (Z : Fin (r + 1) → rgPeriodLattice T.basis) :=
      ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det
    let Sz (Z : Fin (r + 1) → rgPeriodLattice T.basis) v := (Sc v).translate (Z v).val
    let CW (Z : Fin (r + 1) → rgPeriodLattice T.basis) :
        Matrix (Fin (firstTreeRoleCount role .fastBlack))
          (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance (Sz Z) D.cutoff (rowIx i) (colIx j)
    let eW (Z : Fin (r + 1) → rgPeriodLattice T.basis) (d : ℕ) :=
      firstTreePatchConvolutionVector (Sz Z) D.cutoff D.profile.toFun D.cutoff.d.val 1
        (firstTreeWindowSite sites d)
    let vT := torusFirstStepImageRowGenerator T m q
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 *
          firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) / (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) D.cutoff.weights).det)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    ∀ w : (Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis),
      torusFirstStepImageTorusRowPhase T y m q * ΦT *
        (factor * (fast (E w).1 * ext (E w).2 * planar w.1)) =
        (((∏ j, torusFirstStepImageTwist T y m q.1 j (w.2 j)) *
          (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
            initialEndpoint_orderingSign
              (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) *
            ΦP) *
          torusFirstStepBBFCoordinateSummand a (CW w.1) (fun j => eW w.1 (dW w.2) (slot j))
            (Finset.univ.image (genW w.2 ∘ σ)) S h (fun j => genW w.2 (σ j)) := by
  intro n Sc label idx role rowIx colIx slot o hE rowL colL fast ext cube planar Sz CW eW vT K ΦT
    ΦP factor w
  obtain ⟨Z, x⟩ := w
  obtain ⟨hγ, hβ⟩ := hE Z x
  by_cases hcol : ∀ j, (slot j).2 = !q.1 (σ j)
  · have H := torusFirstStep_principalTerm_eq F T hT Q L M D hprofile y hy0 hy1 hy2 p hi hsmall
      P hbal a S h m q hq x sites (dW x) (genW x) (hgenW x) (hk x) σ Z (E (Z, x)).1
      (E (Z, x)).2 hγ hβ hcol
    dsimp only at H
    dsimp only
    rw [H]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hcol
    have hj₀' : (slot j₀).2 = q.1 (σ j₀) := by
      revert hj₀
      cases (slot j₀).2 <;> cases q.1 (σ j₀) <;> simp
    have hext : ext (E (Z, x)).2 = 0 :=
      torusFirstStep_externalImages_prod_eq_zero_of_colour T L M D y _ _ p hi 0 slot o
        (E (Z, x)).2 j₀ hj₀'
    have hW : torusFirstStepBBFCoordinateSummand a (CW Z) (fun j => eW Z (dW x) (slot j))
        (Finset.univ.image (genW x ∘ σ)) S h (fun j => genW x (σ j)) = 0 :=
      torusFirstStep_planarSummand_eq_zero_of_colour_row F T hT L M D hprofile y hy0
        hy1 hy2 p hi hsmall a rowIx colIx slot S h m q x sites (dW x) (genW x) (hgenW x) (hk x) σ
        Z ⟨j₀, hj₀'⟩
    dsimp only
    rw [hW, hext]
    simp only [mul_zero, zero_mul]


/-- `‖A · (B · (f · e · p))‖ ≤ ‖A · B‖ · R · ‖f · e‖` when `‖p‖ ≤ R`. -/
theorem norm_principalForm_le (A Bc f e pl : ℂ) (R : ℝ) (h : ‖pl‖ ≤ R) :
    ‖A * (Bc * (f * e * pl))‖ ≤ ‖A * Bc‖ * R * ‖f * e‖ := by
  simp only [norm_mul]
  have h0 : 0 ≤ ‖A‖ * ‖Bc‖ * (‖f‖ * ‖e‖) := by positivity
  calc ‖A‖ * (‖Bc‖ * (‖f‖ * ‖e‖ * ‖pl‖)) = (‖A‖ * ‖Bc‖ * (‖f‖ * ‖e‖)) * ‖pl‖ := by ring
    _ ≤ (‖A‖ * ‖Bc‖ * (‖f‖ * ‖e‖)) * R := mul_le_mul_of_nonneg_left h h0
    _ = ‖A‖ * ‖Bc‖ * R * (‖f‖ * ‖e‖) := by ring

/-- **The planar family of one flat index is absolutely summable (R6, in the vocabulary
of `torusFirstStep_principalSum_eq`).** -/
theorem torusFirstStep_principalFamily_summable [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β₀ : ℝ} {hβ : β₀ ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β₀ hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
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
    (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : (Fin (m + 1) → rgPeriodLattice T.basis) → ℕ)
    (genW : ∀ x, Fin (m + 2) → Fin (2 * dW x))
    (hgenW : ∀ x, Function.Injective (genW x))
    (hk : ∀ x i, firstTreeWindowOutput sites (dW x) (genW x i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, x)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (E : ((Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis)) ≃
      ((Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
            .external) → torusFirstStepModePeriodLattice T))) :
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
    let o (j : Fin (firstTreeRoleCount role .external)) := torusFirstStepLegRep T m q (σ j)
    (∀ Z x,
      (∀ l, (E (Z, x)).1 l = torusFirstStep_periodModeEquiv T
        (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
              (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
          Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
              (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)) ∧
      (∀ j, (E (Z, x)).2 j = torusFirstStep_periodModeEquiv T
        (if (slot j).2 then Z (slot j).1.1 - Fin.cons (α := fun _ => rgPeriodLattice T.basis)
            0 x (σ j)
          else Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j) - Z (slot j).1.1))) →
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T) :=
      ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext (β : Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T) :=
      ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar (Z : Fin (r + 1) → rgPeriodLattice T.basis) :=
      ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det
    let Sz (Z : Fin (r + 1) → rgPeriodLattice T.basis) v := (Sc v).translate (Z v).val
    let CW (Z : Fin (r + 1) → rgPeriodLattice T.basis) :
        Matrix (Fin (firstTreeRoleCount role .fastBlack))
          (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance (Sz Z) D.cutoff (rowIx i) (colIx j)
    let eW (Z : Fin (r + 1) → rgPeriodLattice T.basis) (d : ℕ) :=
      firstTreePatchConvolutionVector (Sz Z) D.cutoff D.profile.toFun D.cutoff.d.val 1
        (firstTreeWindowSite sites d)
    let vT := torusFirstStepImageRowGenerator T m q
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 *
          firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) / (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) D.cutoff.weights).det)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    Summable fun w : (Fin (r + 1) → rgPeriodLattice T.basis) ×
        (Fin (m + 1) → rgPeriodLattice T.basis) => ‖
        (((∏ j, torusFirstStepImageTwist T y m q.1 j (w.2 j)) *
          (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
            initialEndpoint_orderingSign
              (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) *
            ΦP) *
          torusFirstStepBBFCoordinateSummand a (CW w.1) (fun j => eW w.1 (dW w.2) (slot j))
            (Finset.univ.image (genW w.2 ∘ σ)) S h (fun j => genW w.2 (σ j))‖ := by
  intro n Sc label idx role rowIx colIx slot o hE rowL colL fast ext cube planar Sz CW eW vT K ΦT
    ΦP factor
  have Hpt : ∀ w : (Fin (r + 1) → rgPeriodLattice T.basis) × (Fin (m + 1) → rgPeriodLattice T.basis),
      torusFirstStepImageTorusRowPhase T y m q * ΦT *
        (factor * (fast (E w).1 * ext (E w).2 * planar w.1)) =
        (((∏ j, torusFirstStepImageTwist T y m q.1 j (w.2 j)) *
          (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
            initialEndpoint_orderingSign
              (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) *
            ΦP) *
          torusFirstStepBBFCoordinateSummand a (CW w.1) (fun j => eW w.1 (dW w.2) (slot j))
            (Finset.univ.image (genW w.2 ∘ σ)) S h (fun j => genW w.2 (σ j)) := by
    intro w
    obtain ⟨Z, x⟩ := w
    obtain ⟨hγ, hβ⟩ := hE Z x
    by_cases hcol : ∀ j, (slot j).2 = !q.1 (σ j)
    · have H := torusFirstStep_principalTerm_eq F T hT Q L M D hprofile y hy0 hy1 hy2 p hi hsmall
        P hbal a S h m q hq x sites (dW x) (genW x) (hgenW x) (hk x) σ Z (E (Z, x)).1
        (E (Z, x)).2 hγ hβ hcol
      dsimp only at H
      dsimp only
      rw [H]
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hcol
      have hj₀' : (slot j₀).2 = q.1 (σ j₀) := by
        revert hj₀
        cases (slot j₀).2 <;> cases q.1 (σ j₀) <;> simp
      have hext : ext (E (Z, x)).2 = 0 :=
        torusFirstStep_externalImages_prod_eq_zero_of_colour T L M D y _ _ p hi 0 slot o
          (E (Z, x)).2 j₀ hj₀'
      have hW : torusFirstStepBBFCoordinateSummand a (CW Z) (fun j => eW Z (dW x) (slot j))
          (Finset.univ.image (genW x ∘ σ)) S h (fun j => genW x (σ j)) = 0 :=
        torusFirstStep_planarSummand_eq_zero_of_colour_row F T hT L M D hprofile y hy0
          hy1 hy2 p hi hsmall a rowIx colIx slot S h m q x sites (dW x) (genW x) (hgenW x) (hk x) σ
          Z ⟨j₀, hj₀'⟩
      dsimp only
      rw [hW, hext]
      simp only [mul_zero, zero_mul]
  have ho (j : Fin (firstTreeRoleCount role .external)) :
      quotientHex (rgPeriodLattice T.basis) (o j) = torusFirstStepImageSiteEquiv T (vT (σ j)) :=
    torusFirstStepLegRep_quotient T m q (σ j)
  obtain ⟨ρ0, hρ0⟩ := torusFirstStep_projectedFastImage_normRow T L M D y p hi
  have hR : ∃ R : ℝ, ∀ Z, ‖planar Z‖ ≤ R := by
    by_cases h0 : firstTreeRoleCount role .fastBlack - S.toList.length = 0
    · exact ⟨1, fun Z => torusFirstStep_planarResidual_norm_le_empty S h h0 a.blackVertex
        a.whiteVertex _⟩
    · have hk1 : (firstTreeRoleCount role .fastBlack - S.toList.length - 1) + 1 =
          firstTreeRoleCount role .fastBlack - S.toList.length :=
        Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      exact ⟨_, fun Z => torusFirstStep_planarResidual_norm_le F T hT L M D y hy0 hy1 hy2 p hi
        hsmall Cg u W B hrep CgP uP WP BP hrepP S hS h hk1 a.blackVertex a.whiteVertex rowIx colIx
        (fun i j => ρ0 (rowIx (contractionResidualBlack h (finCongr hk1 i)))
          (colIx (contractionResidualWhite h (finCongr hk1 j)))) (fun z i j => hρ0 z _ _) Z⟩
  obtain ⟨R, hR⟩ := hR
  have hline : Summable (fun x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T) =>
        ‖fast x.1 * ext x.2‖) :=
    (torusFirstStep_projectedLines_hasSum F T hT L M D y hy0 hy1 hy2
      (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
      p hi hsmall 0 rowL colL slot (fun j => vT (σ j)) o ho).2.2.2.2
  have hS1 := hline.comp_injective E.injective
  have hS2 := hS1.mul_left (‖torusFirstStepImageTorusRowPhase T y m q * ΦT * factor‖ * R)
  refine hS2.of_nonneg_of_le (fun _ => norm_nonneg _) fun w => ?_
  exact (congrArg norm (Hpt w)).symm.le.trans (norm_principalForm_le _ _ _ _ _ R (hR w.1))

end TiltedIsing.Impl.RG


/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStep_planarResidual_norm_le` — data: torus, embedded patterns below `n/(18C)`,
  Gram representations, a Wick tree `S`, a history `h` with nonempty residual
  (`k + 1 = q − |S|`), residual slot maps, unweighted residual rows bounded by `ρ` for EVERY
  lift (`hρ`; supplied by `torusFirstStep_projectedFastImage_normRow`), a lift `Z`.
  Conclusion: `‖∫_cube det(residual of the phased planar covariance at Z)‖ ≤
  Rc^{k+1} Scn^{k+1} + Σ_{i,j} Rc^k Scn^k ρ i j` (independent of `Z`).
* `torusFirstStep_planarResidual_norm_le_empty` — for `q − |S| = 0` the residual integral
  has norm `≤ 1` (determinant of the empty matrix, unit cube).
* `torusFirstStep_principalTerm_eq_all` — the termwise form of
  `torusFirstStep_principalSum_eq` (same data and premises): for every `w = (Z, x)`,
  `rowPhase · ΦT · (factor · (fast (E w).1 · ext (E w).2 · planar w.1))` equals the planar
  BBF term of the lifted patches at `w`.
* `norm_principalForm_le` — `‖A (B (f e p))‖ ≤ ‖A B‖ R ‖f e‖` for `‖p‖ ≤ R`.
* `torusFirstStep_principalFamily_summable` — data of `torusFirstStep_principalSum_eq` plus
  Gram representations and `hS`. Conclusion: the planar BBF terms of the lifted patches
  are absolutely summable over `(Z, x)`.
-/
