-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLegProfile

/-! # Centred leg budgets descend to the quotient -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical ENNReal BigOperators

/-- A scalar majorant for the principal external kernel pushes forward
to the corresponding positive image sum on the quotient. -/
theorem torusFirstStep_externalImage_le_profile_of_principal
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (centre : HexCoord) (cost : ℝ≥0∞) (f : HexCoord → ℝ≥0∞)
    (h : ∀ o : HexVertex, ENNReal.ofReal
      ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x o 0‖ ≤
        cost * f (torusFirstStepModeCoordinates (o.1 - centre)))
    (o : QuotientHexVertex (rgPeriodLattice T.basis)) :
    torusFirstStepExternalImageMassAt T L M D y rB rW p hi x o ≤
      cost * torusFirstStepImageSum T f centre o.1 := by
  let Λ := rgPeriodLattice T.basis
  let q := quotientHex Λ
  let v : HexVertex := (o.1.out, o.2)
  let e : Λ ≃ {z : HexVertex // q z = q v} :=
    { toFun := fun l => ⟨(v.1 + l.val, v.2), Prod.ext (quotientMk_add_period T v.1 l) rfl⟩
      invFun := fun z => ⟨z.val.1 - v.1,
        QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.fst z.property)⟩
      left_inv := fun l => Subtype.ext (by change v.1 + l.val - v.1 = l.val; abel)
      right_inv := fun z => Subtype.ext (Prod.ext (by change v.1 + (z.val.1 - v.1) = z.val.1; abel)
        (congrArg Prod.snd z.property).symm) }
  unfold torusFirstStepExternalImageMassAt torusFirstStepImageSum
  rw [torusFirstStep_externalImageMass_eq_fibre, torusFirstStep_imageSum_eq_tsum_period,
    ← e.tsum_eq, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  exact h (v.1 + l.val, v.2)

/-- The actual white row or selected black column shares the common
periodized normalized root profile. Both the pinned and unpinned
estimates use the same exact external budget. -/
theorem torusFirstStep_externalImage_legBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (sites : ℕ ≃ HexCoord) (a : ℝ) (ha : 0 ≤ a)
    (hs : Summable fun z => firstIntegrationSpatialWeight a z *
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0 z‖)
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1)) :
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    let centre := torusFirstStepModeCoordinates.symm (-(firstTreePatchLabelPosition S x).1)
    let mass := torusFirstStepExternalImageMassAt T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) p hi x
    let cost := ENNReal.ofReal (firstTreePatchExternalBudget S D.cutoff D.profile.toFun
      D.cutoff.d.1 a 2 x)
    let profile := fun z => ENNReal.ofReal
      (firstTreeCommonMarkedLeg D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) a 0 z)
    (∑' o, mass o) ≤ cost ∧ ∀ o, mass o ≤ cost * torusFirstStepImageSum T profile centre o.1 := by
  intro S centre mass cost profile
  let rad := D.cutoff.d.val
  let kernel := firstTreePatchLegKernel S D.cutoff D.profile.toFun rad x
  let scale := firstTreePatchLegScale rad 1 x
  have hscale : 0 ≤ scale := firstTreePatchLegScale_nonneg _ _ zero_le_one _
  let K := firstIntegrationExternalWeightedL1 a kernel
  have hk : Summable (fun z => firstIntegrationSpatialWeight a z * ‖kernel z‖) := by
    unfold kernel firstTreePatchLegKernel
    split
    · exact hs
    · exact (firstBalanceBlackKernel_weightedL1_le _ _ _ _ _ a ha hs).1
  have hweight (z : HexCoord) : 1 ≤ firstIntegrationSpatialWeight a z := by
    unfold firstIntegrationSpatialWeight
    exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))
  have hk0 (z : HexCoord) : 0 ≤ firstIntegrationSpatialWeight a z * ‖kernel z‖ :=
    mul_nonneg (zero_le_one.trans (hweight z)) (norm_nonneg _)
  have hK : 0 ≤ K := tsum_nonneg hk0
  have hcost : cost = 2 * (ENNReal.ofReal scale * ENNReal.ofReal K) := by
    change ENNReal.ofReal (firstTreePatchExternalBudget S D.cutoff D.profile.toFun rad a 2 x) = _
    rw [firstTreePatchExternalBudget_eq_scale]
    have he : firstTreePatchLegScale rad 2 x = 2 * scale := by
      unfold scale firstTreePatchLegScale
      split <;> ring
    rw [he, ENNReal.ofReal_mul (mul_nonneg (by norm_num) hscale),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    norm_num [K, kernel]
  have hdisp (o : HexVertex) : torusFirstStepModeCoordinates (o.1 - centre) =
      (firstTreePatchLabelPosition S x).1 - selectedPatchFourierCoord (-o.1) := by
    rw [map_sub]
    simp only [centre, AddEquiv.apply_symm_apply]
    have he : torusFirstStepModeCoordinates o.1 = -selectedPatchFourierCoord (-o.1) := by
      ext <;> simp [torusFirstStepModeCoordinates, selectedPatchFourierCoord]
    rw [he]
    abel
  have hleg (o : HexVertex) := torusFirstStep_externalPrincipal_norm_le
    F T hT L M D hprofile y hy0 hy1 hy2 p hi hsmall sites x o
  have hterm (o : HexVertex) : ENNReal.ofReal
      ‖torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt rad)
        (1 * Real.sqrt rad) p hi 0 x o 0‖ ≤
      ENNReal.ofReal scale * ENNReal.ofReal ‖kernel (torusFirstStepModeCoordinates (o.1 - centre))‖ := by
    rw [← ENNReal.ofReal_mul hscale, hdisp]
    exact ENNReal.ofReal_le_ofReal (hleg o)
  have htotal (o : QuotientHexVertex (rgPeriodLattice T.basis)) :
      mass o ≤ ENNReal.ofReal scale * torusFirstStepImageSum T
        (fun z => ENNReal.ofReal (firstIntegrationSpatialWeight a z * ‖kernel z‖)) centre o.1 :=
    torusFirstStep_externalImage_le_profile_of_principal T L M D y _ _ p hi x centre
      (ENNReal.ofReal scale) _ (fun o' => (hterm o').trans (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (norm_nonneg _) (hweight _))) bot_le)) o
  constructor
  · refine (ENNReal.tsum_le_tsum htotal).trans_eq ?_
    rw [ENNReal.tsum_prod']
    have he (v : HexCoord ⧸ rgPeriodLattice T.basis) :
        (∑' _ : Bool, ENNReal.ofReal scale * torusFirstStepImageSum T
          (fun z => ENNReal.ofReal (firstIntegrationSpatialWeight a z * ‖kernel z‖)) centre v) =
        2 * (ENNReal.ofReal scale * torusFirstStepImageSum T
          (fun z => ENNReal.ofReal (firstIntegrationSpatialWeight a z * ‖kernel z‖)) centre v) := by
      rw [tsum_fintype, Fintype.sum_bool, two_mul]
    rw [tsum_congr he, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      torusFirstStep_tsum_imageSum, ← ENNReal.ofReal_tsum_of_nonneg hk0 hk, hcost]
    rfl
  · intro o
    have hp (z : HexCoord) : ‖kernel z‖ ≤ K *
        firstTreeCommonMarkedLeg D.cutoff.weights D.profile.toFun (2 * rad) a 0 z := by
      let u : FieldOccurrence := (0, z)
      let v : FieldOccurrence := (0, 0)
      by_cases ht : x.2 = true
      · simpa [u, v, K, kernel, firstTreePatchLegKernel, ht] using firstIntegrationExternalKernel_marked_bound D.cutoff.weights
          D.profile.toFun (2 * rad) a 0 ha le_rfl ha hs u v
      · simpa [u, v, K, kernel, firstTreePatchLegKernel, ht] using firstBalanceBlackKernel_marked_bound (S x.1.1)
          D.cutoff.weights D.profile.toFun (2 * rad) a 0 ha le_rfl ha hs x.1.2 u v
    apply torusFirstStep_externalImage_le_profile_of_principal T L M D y _ _ p hi x centre
      cost profile _ o
    intro o'
    apply (hterm o').trans
    rw [hcost]
    calc
      _ ≤ ENNReal.ofReal scale * (ENNReal.ofReal K * profile
          (torusFirstStepModeCoordinates (o'.1 - centre))) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (hp _)
      _ = (ENNReal.ofReal scale * ENNReal.ofReal K) *
          profile (torusFirstStepModeCoordinates (o'.1 - centre)) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left' (by norm_num)) bot_le

end TiltedIsing.Impl.RG
