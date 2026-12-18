-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
public import TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteFields
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import all TiltedIsing.Impl.RG.TorusFirstTreesBulkWeightTransport
import Mathlib.Tactic

/-! # The signed sampled-grid seed of a balanced witness insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem dualSiteField_black
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (w : Fin 2) (x : Q[Γ]) :
    let v : ℂ := Fintype.card Q[Γ]
    let F := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
    firstBulkDualGeneratorMap d (F (jetBlackLabel w) JetMultiIndex.zero x) =
      v⁻¹ • F (jetWhiteLabel w) JetMultiIndex.zero (-x) := by
  intro v F
  have hb : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hw : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hfl : infraredLabelFlavor (jetBlackLabel w) = infraredLabelFlavor (jetWhiteLabel w) := by
    fin_cases w <;> rfl
  simp only [F, finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul, finiteVolumeBBFGridField,
    finiteVolumeBBFCharge, hb, hw, ite_true, ite_false, map_sum, map_smul, Finset.smul_sum,
    AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv, smul_smul, firstBulkDualGeneratorMap_black, hfl]
  apply Finset.sum_congr rfl
  intro χ _
  exact congrArg (fun z : ℂ => z • whiteVector (grid.symm (infraredLabelFlavor (jetWhiteLabel w), χ)))
    (mul_comm (χ x) v⁻¹)

private theorem dualSiteField_white
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (w : Fin 2) (x : Q[Γ]) :
    let v : ℂ := Fintype.card Q[Γ]
    let F := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
    firstBulkDualGeneratorMap d (F (jetWhiteLabel w) JetMultiIndex.zero x) =
      (-v) • F (jetBlackLabel w) JetMultiIndex.zero (-x) := by
  intro v F
  have hb : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hw : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hfl : infraredLabelFlavor (jetBlackLabel w) = infraredLabelFlavor (jetWhiteLabel w) := by
    fin_cases w <;> rfl
  have hv : v ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [F, finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul, finiteVolumeBBFGridField,
    finiteVolumeBBFCharge, hb, hw, ite_true, ite_false, map_sum, map_smul, Finset.smul_sum,
    AddChar.inv_apply', AddChar.map_neg_eq_inv, smul_smul, firstBulkDualGeneratorMap_white, hfl]
  apply Finset.sum_congr rfl
  intro χ _
  rw [smul_neg, ← neg_smul]
  congr 1
  change -(χ x)⁻¹ = -v * ((χ x)⁻¹ * v⁻¹)
  field_simp

private theorem dualAnchorTreeLength_eq
    (Γ : AddSubgroup (ℤ × ℤ)) (S : Finset (QuotientHexVertex Γ)) :
    torusFirstTreesQuotientTreeLength Γ Prod.fst
      (S.image (fun u : QuotientHexVertex Γ => (-u.1, !u.2))) =
      torusFirstTreesQuotientTreeLength Γ Prod.fst S := by
  classical
  let flip (u : QuotientHexVertex Γ) : QuotientHexVertex Γ := (-u.1, !u.2)
  have hinj : Function.Injective flip := Function.Involutive.injective (by
    intro u
    simp [flip])
  change torusFirstTreesQuotientTreeLength Γ Prod.fst (S.image flip) = _
  rw [torusFirstTrees_quotientTreeLength_image Γ Prod.fst S flip hinj.injOn]
  apply quotientTreeLength_congr_pos
  intro i _ j _
  change torusFirstTreesQuotientEdgeCost Γ (-i.1) (-j.1) = _
  unfold torusFirstTreesQuotientEdgeCost
  rw [show -i.1 - -j.1 = -(i.1 - j.1) by abel, torusFirstTrees_quotientDistance_neg]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The dual used by the sampled
finite prefix sends a balanced witness seed to the grid readout of an
insertion of the same anchored norm. Reflecting the sites also reflects
the anchor. The two field-normalization factors cancel in each balanced
monomial. This change of coordinates includes the scalar coefficient. -/
theorem witnessEndpoint_sampledSignedSeed_norm_eq
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (a c : ℝ) :
    let flip (u : QuotientHexVertex (rgPeriodLattice T.basis)) :
        QuotientHexVertex (rgPeriodLattice T.basis) := (-u.1, !u.2)
    let rW := Real.sqrt cut.cutoff.d.val
    let rB := 1 / rW
    let φ := lastModeSpatialGridMap y rB rW out grid p
    let φ' := lastModeSpatialGridMap y rB rW (flip ∘ out) grid p
    ∃ Y' : Algebra n, SpatialKernelColourBalanced (flip ∘ out) Y' ∧
      singleInsertionNorm (flip ∘ out) a c (flip x) Y' = singleInsertionNorm out a c x Y ∧
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ) Y = ExteriorAlgebra.map φ' Y' := by
  intro flip rW rB φ φ'
  let Γ := torusFirstStepModePeriodLattice T
  let v : ℂ := Fintype.card Q[Γ]
  let f := lastModeFourierNormalization T
  let g := torusFirstStepModeGauge y
  let b := f * (v⁻¹ * (rB : ℂ)⁻¹)
  let w := f⁻¹ * (g * (rW : ℂ)⁻¹)
  have hv : v ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : f ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  have hrW : 0 < rW := Real.sqrt_pos_of_pos cut.cutoff.d.property
  have hrB : 0 < rB := one_div_pos.mpr hrW
  have hb : b ≠ 0 := by
    dsimp only [b]
    exact mul_ne_zero hf (mul_ne_zero (inv_ne_zero hv) (inv_ne_zero (Complex.ofReal_ne_zero.mpr hrB.ne')))
  have hw : w ≠ 0 := by
    dsimp only [w]
    exact mul_ne_zero (inv_ne_zero hf) (mul_ne_zero hg (inv_ne_zero (Complex.ofReal_ne_zero.mpr hrW.ne')))
  let phase (j : Fin (2 * n)) := if (out j).2 then b / w else -w / b
  let Y' := ExteriorAlgebra.map (gaussianDiagonalScale phase) Y
  have hcoord (S : Finset (Fin (2 * n))) :
      (monomialBasis n).coord S Y' = (∏ j ∈ S, phase j) * (monomialBasis n).coord S Y :=
    initialEndpoint_diagonal_coordinate phase S Y
  have hflip (S : Finset (Fin (2 * n))) (b : Bool) :
      S.filter (fun j => (flip (out j)).2 = b) = S.filter (fun j => (out j).2 = !b) := by
    ext j
    cases b <;> cases hj : (out j).2 <;> simp [flip, hj]
  have hY' : SpatialKernelColourBalanced (flip ∘ out) Y' := by
    intro S hS
    have hs : (monomialBasis n).coord S Y ≠ 0 := by
      intro hz
      exact hS (by rw [hcoord, hz, mul_zero])
    simpa only [Function.comp_apply, hflip, Bool.not_true, Bool.not_false] using (hY S hs).symm
  have hnorm (S : Finset (Fin (2 * n))) :
      ‖(monomialBasis n).coord S Y'‖ = ‖(monomialBasis n).coord S Y‖ := by
    rw [hcoord, norm_mul]
    by_cases hs : (monomialBasis n).coord S Y = 0
    · simp [hs]
    have hphase : ‖∏ j ∈ S, phase j‖ = 1 := by
      unfold phase
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have he : S.filter (fun j => ¬ (out j).2 = true) = S.filter (fun j => (out j).2 = false) := by
        ext j
        cases hj : (out j).2 <;> simp [hj]
      rw [he, ← hY S hs, ← mul_pow, show b / w * (-w / b) = -1 by field_simp,
        norm_pow, norm_neg, norm_one, one_pow]
    rw [hphase, one_mul]
  have hTree (S : Finset (Fin (2 * n))) :
      torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
        (insert (flip x) (S.image (flip ∘ out))) =
      torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst (insert x (S.image out)) := by
    rw [← Finset.image_image, ← Finset.image_insert]
    exact dualAnchorTreeLength_eq _ _
  refine ⟨Y', hY', ?_, ?_⟩
  · simp only [singleInsertionNorm, hnorm, hTree]
  have heq : (firstBulkDualGeneratorMap d).comp φ = φ'.comp (gaussianDiagonalScale phase) := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro j
    simp only [Pi.basisFun_apply, LinearMap.comp_apply]
    have he : gaussianDiagonalScale phase (Pi.single j 1 : GeneratorSpace n) =
        phase j • (Pi.single j 1 : GeneratorSpace n) := by
      funext i
      by_cases h : i = j <;> simp [gaussianDiagonalScale, h]
    rw [he, map_smul]
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let q := torusFirstStepModeQuotientEquiv T (out j).1
    let F := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
    have hV : (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℂ) = v :=
      congrArg (fun k : ℕ => (k : ℂ)) (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv)
    have hneg : -torusFirstStepModeQuotientEquiv T (- (out j).1) = q := by
      rw [map_neg, neg_neg]
    dsimp only [φ, φ']
    rw [lastModeSpatialGridMap_single, lastModeSpatialGridMap_single]
    rw [hV]
    cases hj : (out j).2
    · simp only [hj, Bool.false_eq_true, ite_false, Function.comp_apply, flip, Bool.not_false, ite_true, hneg,
        map_smul, map_sum, phase]
      change (v⁻¹ * (f⁻¹ * (v * (g * (rW : ℂ)⁻¹)))) •
        (∑ u : Fin 2, firstBulkDualGeneratorMap d (F (jetWhiteLabel u) JetMultiIndex.zero (-q))) =
        (-w / b) • ((v * b) • ∑ u : Fin 2, F (jetBlackLabel u) JetMultiIndex.zero q)
      have hfield (u : Fin 2) : firstBulkDualGeneratorMap d
          (F (jetWhiteLabel u) JetMultiIndex.zero (-q)) =
          (-v) • F (jetBlackLabel u) JetMultiIndex.zero q := by
        simpa only [F, neg_neg] using dualSiteField_white Γ τ grid u (-q)
      simp_rw [hfield]
      rw [← Finset.smul_sum, smul_smul, smul_smul]
      apply congrArg (fun z : ℂ => z • ∑ u : Fin 2, F (jetBlackLabel u) JetMultiIndex.zero q)
      have hscale : v⁻¹ * (f⁻¹ * (v * (g * (rW : ℂ)⁻¹))) = w := by
        dsimp only [w]
        field_simp
      rw [hscale]
      field_simp [hb]
    · simp only [hj, ite_true, Function.comp_apply, flip, Bool.not_true, Bool.false_eq_true, ite_false, hneg,
        map_smul, map_sum, phase]
      change (v * b) •
        (∑ u : Fin 2, firstBulkDualGeneratorMap d (F (jetBlackLabel u) JetMultiIndex.zero (-q))) =
        (b / w) • ((v⁻¹ * (f⁻¹ * (v * (g * (rW : ℂ)⁻¹)))) •
          ∑ u : Fin 2, F (jetWhiteLabel u) JetMultiIndex.zero q)
      have hfield (u : Fin 2) : firstBulkDualGeneratorMap d
          (F (jetBlackLabel u) JetMultiIndex.zero (-q)) =
          v⁻¹ • F (jetWhiteLabel u) JetMultiIndex.zero q := by
        simpa only [F, neg_neg] using dualSiteField_black Γ τ grid u (-q)
      simp_rw [hfield]
      rw [← Finset.smul_sum, smul_smul, smul_smul]
      apply congrArg (fun z : ℂ => z • ∑ u : Fin 2, F (jetWhiteLabel u) JetMultiIndex.zero q)
      have hscale : v⁻¹ * (f⁻¹ * (v * (g * (rW : ℂ)⁻¹))) = w := by
        dsimp only [w]
        field_simp
      rw [hscale]
      field_simp [hv, hw]
  rw [heq, ← ExteriorAlgebra.map_comp_map]
  rfl

end TiltedIsing.Impl.Transfer
