-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCovarianceFourierPower
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedColumnMass
public import TiltedIsing.Impl.RG.ReferencePlanarGramNormalize
import TiltedIsing.Impl.RG.InfraredTorusPeriodization
import Mathlib.Tactic

/-! # `ℓ¹` mass of the rows of the torus section pairing

The periodic-gauge pairing of the unabsorbed integrated diagonal is the image sum of the planar
differentiated line. Its row and column sums over the torus are bounded by the planar `ℓ¹` mass of
the line, uniformly in the volume. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Images of distinct cosets are distinct: the `ℓ¹` mass of the image sums over a family of
coset representatives is at most the planar `ℓ¹` mass. -/
theorem uvPeriodization_rep_l1_le (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖)) (rep : (ℤ × ℤ) ⧸ Γ → ℤ × ℤ)
    (hrep : ∀ q q', ((rep q : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = ((rep q' : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) →
      q = q') :
    ∑ q, ∑' γ : Γ, ‖f (rep q + γ.val)‖ ≤ ∑' z, ‖f z‖ := by
  have hinj : Function.Injective (fun p : ((ℤ × ℤ) ⧸ Γ) × Γ => rep p.1 + p.2.val) := by
    rintro ⟨q, γ⟩ ⟨q', γ'⟩ h
    simp only at h
    have hq : q = q' := by
      apply hrep
      have h1 := congrArg (fun z : ℤ × ℤ => (z : (ℤ × ℤ) ⧸ Γ)) h
      simp only [QuotientAddGroup.mk_add] at h1
      rwa [(QuotientAddGroup.eq_zero_iff _).mpr γ.property,
        (QuotientAddGroup.eq_zero_iff _).mpr γ'.property, add_zero, add_zero] at h1
    subst hq
    exact congrArg (Prod.mk q) (Subtype.ext (add_left_cancel h))
  have hnorm : Summable (fun p : ((ℤ × ℤ) ⧸ Γ) × Γ => ‖f (rep p.1 + p.2.val)‖) :=
    hf.comp_injective hinj
  calc ∑ q, ∑' γ : Γ, ‖f (rep q + γ.val)‖
      = ∑' p : ((ℤ × ℤ) ⧸ Γ) × Γ, ‖f (rep p.1 + p.2.val)‖ := by
        rw [hnorm.tsum_prod, tsum_fintype]
    _ ≤ ∑' z, ‖f z‖ :=
        tsum_comp_le_tsum_of_inj (f := fun z => ‖f z‖) hf (fun _ => norm_nonneg _) hinj

/-- The planar differentiated line of the unabsorbed integrated diagonal. -/
@[expose] noncomputable def uvSectionPlaneLine (O : AdaptedInfraredCutoffData) (w : Fin 2)
    (b c : JetMultiIndex) (z : Pt) : ℂ :=
  (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    ((jetBlackLabel w, b), z) ((jetWhiteLabel w, c), 0)

/-- A torus pairing entry is bounded by the planar image sum of the line. -/
theorem uvSectionPairing_norm_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (w : Fin 2) (b c : JetMultiIndex) (x y : Pt) :
    ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q)
        (w, b, (x : Pt ⧸ Γ[T])) (w, c, (y : Pt ⧸ Γ[T]))‖ ≤
      ∑' γ : Γ[T], ‖uvSectionPlaneLine O w b c (x - y + γ.val)‖ := by
  have h := physicalT3_uvPlaneCovariancePower_hasSum_gridImages G S O hR hC 0 w b c x y
  dsimp only at h
  obtain ⟨hAbs, hs⟩ := h
  simp only [pow_zero, mul_one] at hs
  have hτ : ∀ a z, ‖G.flavorTwist O a z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  rw [← hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm hAbs).trans (le_of_eq (tsum_congr fun γ => ?_))
  simp only [norm_mul, hτ, one_mul, uvSectionPlaneLine, physicalT3PlanePowers]

/-- The planar `ℓ¹` mass of the line is finite and bounded by the weighted line mass of the shell
control. -/
theorem uvSectionPlaneLine_l1_le
    {O : AdaptedInfraredCutoffData} {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (w : Fin 2) (b c : JetMultiIndex) :
    Summable (fun z => ‖uvSectionPlaneLine O w b c z‖) ∧
      ∑' z, ‖uvSectionPlaneLine O w b c z‖ ≤ c₁ * s ^ (b.order + c.order) / s := by
  have hW (z : Pt) : 1 ≤ jetKernelOneStepLineWeight κ s z :=
    Real.one_le_exp (mul_nonneg H.kappa_nonneg (Real.sqrt_nonneg _))
  have hs : Summable (fun z => ‖uvSectionPlaneLine O w b c z‖ *
      jetKernelOneStepLineWeight κ s z) :=
    H.line_summable (jetBlackLabel w, b) (jetWhiteLabel w, c)
  have hb : (∑' z, ‖uvSectionPlaneLine O w b c z‖ * jetKernelOneStepLineWeight κ s z) ≤
      c₁ * s ^ (b.order + c.order) / s :=
    H.line_bound (jetBlackLabel w, b) (jetWhiteLabel w, c)
  have hle (z : Pt) : ‖uvSectionPlaneLine O w b c z‖ ≤ ‖uvSectionPlaneLine O w b c z‖ *
      jetKernelOneStepLineWeight κ s z := le_mul_of_one_le_right (norm_nonneg _) (hW z)
  have hn : Summable (fun z => ‖uvSectionPlaneLine O w b c z‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact ⟨hn, (Summable.tsum_le_tsum hle hn hs).trans hb⟩

/-- Row sums over the torus of the differentiated pairing. -/
theorem uvSectionPairing_rowSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (w : Fin 2) (b c : JetMultiIndex)
    (hf : Summable (fun z => ‖uvSectionPlaneLine O w b c z‖)) (x : Pt ⧸ Γ[T]) :
    ∑ y : Pt ⧸ Γ[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q) (w, b, x) (w, c, y)‖ ≤
      ∑' z, ‖uvSectionPlaneLine O w b c z‖ := by
  calc ∑ y : Pt ⧸ Γ[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q) (w, b, x) (w, c, y)‖
      ≤ ∑ y : Pt ⧸ Γ[T], ∑' γ : Γ[T],
          ‖uvSectionPlaneLine O w b c ((x.out - y.out : ℤ × ℤ) + γ.val)‖ := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h := uvSectionPairing_norm_le G S O hR hC w b c x.out y.out
        rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h
    _ ≤ _ := uvPeriodization_rep_l1_le Γ[T] _ hf (fun y => x.out - y.out) (by
        intro y y' h
        simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq'] at h
        exact sub_right_injective h)

/-- Column sums over the torus of the differentiated pairing. -/
theorem uvSectionPairing_colSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (w : Fin 2) (b c : JetMultiIndex)
    (hf : Summable (fun z => ‖uvSectionPlaneLine O w b c z‖)) (y : Pt ⧸ Γ[T]) :
    ∑ x : Pt ⧸ Γ[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q) (w, b, x) (w, c, y)‖ ≤
      ∑' z, ‖uvSectionPlaneLine O w b c z‖ := by
  calc ∑ x : Pt ⧸ Γ[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q) (w, b, x) (w, c, y)‖
      ≤ ∑ x : Pt ⧸ Γ[T], ∑' γ : Γ[T],
          ‖uvSectionPlaneLine O w b c ((x.out - y.out : ℤ × ℤ) + γ.val)‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := uvSectionPairing_norm_le G S O hR hC w b c x.out y.out
        rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h
    _ ≤ _ := uvPeriodization_rep_l1_le Γ[T] _ hf (fun x => x.out - y.out) (by
        intro x x' h
        simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq'] at h
        exact sub_left_injective h)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped InnerProductSpace

private theorem uvSection_wickResidualMatrix_smul
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (c : ℂ)
    (M : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ) :
    wickResidualMatrix S b w (c • M) t h = c • wickResidualMatrix S b w M t h := by
  ext i j
  simp only [wickResidualMatrix, Matrix.smul_apply]
  ring

private theorem uvSection_residualColumnIntegral_smul
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (c : ℂ)
    (full principal : Matrix (Fin q) (Fin q) ℂ) (j : Fin (q-S.toList.length)) :
    shellResidualColumnIntegral S b w h (c • full) (c • principal) j =
      c ^ (q-S.toList.length) * shellResidualColumnIntegral S b w h full principal j := by
  unfold shellResidualColumnIntegral
  have hwick₁ := uvSection_wickResidualMatrix_smul S b w h c full
  have hwick₂ := uvSection_wickResidualMatrix_smul S b w h c principal
  have hcol (t : S → ℝ) :
      shellFirstResidualColumn (wickResidualMatrix S b w (c • full) t h)
          (wickResidualMatrix S b w (c • principal) t h) j =
        c • shellFirstResidualColumn (wickResidualMatrix S b w full t h)
          (wickResidualMatrix S b w principal t h) j := by
    ext i k
    by_cases hk : k < j
    · simp [shellFirstResidualColumn, hwick₁, hwick₂, Matrix.smul_apply, hk]
    · by_cases he : k = j
      · subst k
        simp [shellFirstResidualColumn, hwick₁, hwick₂, Matrix.smul_apply]
        ring
      · simp [shellFirstResidualColumn, hwick₁, hwick₂, Matrix.smul_apply, hk, he,
          sub_smul, smul_sub, mul_assoc]
  simp_rw [hcol, Matrix.det_smul, Fintype.card_fin]
  rw [integral_const_mul]

/-- A weighted residual-column estimate when the full and principal matrices have Gram
representations with a common vector norm cap. It normalizes both Grams to unit scale, applies the
standard weighted column estimate, then restores the determinant scale. -/
theorem shellResidualColumnIntegrals_weighted_mass_le_of_gram_caps
    {V H J : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    {q n : ℕ} (S : Finset (ForestPair V))
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (full principal : Matrix (Fin q) (Fin q) ℂ)
    (A B : Fin q → H) (U W : Fin q → J)
    (hfull : ∀ i j, full i j = ⟪A i, B j⟫_ℂ)
    (hprincipal : ∀ i j, principal i j = ⟪U i, W j⟫_ℂ)
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hA : ∀ i, ‖A i‖ ≤ r) (hB : ∀ i, ‖B i‖ ≤ r)
    (hU : ∀ i, ‖U i‖ ≤ r) (hW : ∀ i, ‖W i‖ ≤ r)
    (hentry : ∀ i j : Fin (q-S.toList.length),
      ‖full (contractionResidualBlack h i) (contractionResidualWhite h j) -
        principal (contractionResidualBlack h i) (contractionResidualWhite h j)‖ ≤ K) :
    (3/4 : ℝ)^(q+q+n) *
      (∑ j, ‖shellResidualColumnIntegral S b w h full principal j‖) ≤
      250 * K * (r^2)^(q-S.toList.length) / (r^2) := by
  let g : ℝ := r^2
  let c : ℂ := ((g⁻¹ : ℝ) : ℂ)
  have hg : 0 < g := sq_pos_of_pos hr
  have hc : 0 < g⁻¹ := inv_pos.mpr hg
  have hcNorm : ‖c‖ = g⁻¹ := by
    change ‖((g⁻¹ : ℝ) : ℂ)‖ = g⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  obtain ⟨A',B',hA',hB',hab⟩ := referencePlanar_gram_normalize A B r hr hA hB
  obtain ⟨U',W',hU',hW',huw⟩ := referencePlanar_gram_normalize U W r hr hU hW
  let C₁ := c • full
  let P₁ := c • principal
  have hC (i j) : C₁ i j = ⟪A' i,B' j⟫_ℂ := by
    change c * full i j = _
    rw [hfull i j, hab i j]
    dsimp [c, g]
    rw [← Complex.ofReal_pow]
    have hcancel : ((r^2)⁻¹ * r^2 : ℝ) = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
    have hcancelC : (((r^2)⁻¹ : ℝ) : ℂ) * (((r^2) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hcancel
    rw [← mul_assoc, hcancelC, one_mul]
  have hP (i j) : P₁ i j = ⟪U' i,W' j⟫_ℂ := by
    change c * principal i j = _
    rw [hprincipal i j, huw i j]
    dsimp [c, g]
    rw [← Complex.ofReal_pow]
    have hcancel : ((r^2)⁻¹ * r^2 : ℝ) = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
    have hcancelC : (((r^2)⁻¹ : ℝ) : ℂ) * (((r^2) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hcancel
    rw [← mul_assoc, hcancelC, one_mul]
  have hdiff (i j : Fin (q-S.toList.length)) :
      ‖C₁ (contractionResidualBlack h i) (contractionResidualWhite h j) -
        P₁ (contractionResidualBlack h i) (contractionResidualWhite h j)‖ ≤ g⁻¹*K := by
    change ‖c * full (contractionResidualBlack h i) (contractionResidualWhite h j) -
      c * principal (contractionResidualBlack h i) (contractionResidualWhite h j)‖ ≤ _
    rw [← mul_sub, norm_mul]
    rw [hcNorm]
    exact mul_le_mul_of_nonneg_left (hentry i j) (le_of_lt hc)
  have hunit := shellResidualColumnIntegrals_weighted_mass_le
    (n := n) S b w h C₁ P₁ A' B' U' W' hC hP hA' hB' hU' hW' (g⁻¹*K)
      (mul_nonneg (le_of_lt hc) hK) hdiff
  have hscale (j : Fin (q-S.toList.length)) :
      ‖shellResidualColumnIntegral S b w h C₁ P₁ j‖ =
        g⁻¹^(q-S.toList.length) *
          ‖shellResidualColumnIntegral S b w h full principal j‖ := by
    rw [uvSection_residualColumnIntegral_smul S b w h c full principal j]
    rw [norm_mul, norm_pow, hcNorm]
  have hsum :
      (∑ j, ‖shellResidualColumnIntegral S b w h C₁ P₁ j‖) =
        g⁻¹^(q-S.toList.length) *
          (∑ j, ‖shellResidualColumnIntegral S b w h full principal j‖) := by
    simp_rw [hscale, Finset.mul_sum]
  rw [hsum] at hunit
  have hgpow : g^(q-S.toList.length) * g⁻¹^(q-S.toList.length) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hg.ne', one_pow]
  have hrestore := mul_le_mul_of_nonneg_left hunit
    (pow_nonneg hg.le (q-S.toList.length))
  calc
    _ = (g^(q-S.toList.length) * g⁻¹^(q-S.toList.length)) *
        ((3/4 : ℝ)^(q+q+n) *
          (∑ j, ‖shellResidualColumnIntegral S b w h full principal j‖)) := by
      rw [hgpow]
      ring
    _ = g^(q-S.toList.length) *
        ((3/4 : ℝ)^(q+q+n) *
          (g⁻¹^(q-S.toList.length) *
            (∑ j, ‖shellResidualColumnIntegral S b w h full principal j‖))) := by ring
    _ ≤ g^(q-S.toList.length) * (250 * (g⁻¹*K)) := hrestore
    _ = 250*K*g^(q-S.toList.length)/g := by
      dsimp [g]
      field_simp [ne_of_gt hg]

end TiltedIsing.Impl.RG.Packet3
