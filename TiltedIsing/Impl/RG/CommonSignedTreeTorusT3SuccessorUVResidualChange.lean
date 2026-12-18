-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLongRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortBounds
import TiltedIsing.Impl.RG.ReferencePlanarResidualScale
import Mathlib.Tactic

/-! # The short UV residual change in physical Gram units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped InnerProductSpace

/-- Restore the physical Gram scale after marking one entry of the
grouped residual determinant. Each unmarked pair costs one Gram factor. -/
theorem outerResidualIntegral_sub_le_of_gram
    {V H J : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    {q : ℕ} (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → V) (hist : ContractionHistory q tree.toList.length)
    (C P : Matrix (Fin q) (Fin q) ℂ) (A B : Fin q → H) (U W : Fin q → J)
    (hC : ∀ i j, C i j = ⟪A i, B j⟫_ℂ) (hP : ∀ i j, P i j = ⟪U i, W j⟫_ℂ)
    {g : ℝ} (hg : 0 < g)
    (hA : ∀ i, ‖A i‖ ≤ Real.sqrt g) (hB : ∀ i, ‖B i‖ ≤ Real.sqrt g)
    (hU : ∀ i, ‖U i‖ ≤ Real.sqrt g) (hW : ∀ i, ‖W i‖ ≤ Real.sqrt g)
    (K : ℝ)
    (he : ∀ i j : Fin (q - tree.toList.length),
      ‖C (contractionResidualBlack hist i) (contractionResidualWhite hist j) -
        P (contractionResidualBlack hist i) (contractionResidualWhite hist j)‖ ≤ K) :
    let d := q - tree.toList.length
    ‖outerResidualIntegral tree b w hist C - outerResidualIntegral tree b w hist P‖ ≤
      (d : ℝ)^2 * Real.sqrt 2 ^ d * g ^ (d - 1) * K := by
  intro d
  have hs := Real.sqrt_pos.mpr hg
  obtain ⟨A',B',hA',hB',hAB⟩ := referencePlanar_gram_normalize A B (Real.sqrt g) hs hA hB
  obtain ⟨U',W',hU',hW',hUW⟩ := referencePlanar_gram_normalize U W (Real.sqrt g) hs hU hW
  have hscale (z t : ℂ) (h : z = (Real.sqrt g : ℂ)^2 * t) :
      ((g⁻¹ : ℝ) : ℂ) * z = t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hg.le] at h
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hg.ne',
      Complex.ofReal_one, one_mul]
  let C₁ := ((g⁻¹ : ℝ) : ℂ) • C
  let P₁ := ((g⁻¹ : ℝ) : ℂ) • P
  have hu (i j) : C₁ i j = ⟪A' i, B' j⟫_ℂ := by
    change ((g⁻¹ : ℝ) : ℂ) * C i j = _
    exact hscale _ _ ((hC i j).trans (hAB i j))
  have hv (i j) : P₁ i j = ⟪U' i, W' j⟫_ℂ := by
    change ((g⁻¹ : ℝ) : ℂ) * P i j = _
    exact hscale _ _ ((hP i j).trans (hUW i j))
  have hentry (i j : Fin d) :
      ‖C₁ (contractionResidualBlack hist i) (contractionResidualWhite hist j) -
        P₁ (contractionResidualBlack hist i) (contractionResidualWhite hist j)‖ ≤ g⁻¹ * K := by
    simp only [C₁, P₁, Matrix.smul_apply, smul_eq_mul, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg.le)]
    exact mul_le_mul_of_nonneg_left (he i j) (inv_nonneg.mpr hg.le)
  have hunit : ‖outerResidualIntegral tree b w hist C₁ -
      outerResidualIntegral tree b w hist P₁‖ ≤
      (d : ℝ)^2 * Real.sqrt 2 ^ d * (g⁻¹ * K) := by
    unfold outerResidualIntegral
    rw [wickResidualIntegral_sub_eq_sum_columnIntegrals tree htree b w hist C₁ P₁]
    exact (norm_sum_le _ _).trans (shellResidualColumnIntegrals_mass_le tree b w hist C₁ P₁
      A' B' U' W' hu hv hA' hB' hU' hW' _ hentry)
  have hrestore (M : Matrix (Fin q) (Fin q) ℂ) :
      (g : ℂ) • (((g⁻¹ : ℝ) : ℂ) • M) = M := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hg.ne', Complex.ofReal_one, one_smul]
  have hphys := referencePlanar_residualIntegral_smul_sub_le tree b w hist g
    _ hg.le P₁ C₁ hunit
  change ‖outerResidualIntegral tree b w hist ((g : ℂ) • C₁) -
      outerResidualIntegral tree b w hist ((g : ℂ) • P₁)‖ ≤ _ at hphys
  rw [hrestore C, hrestore P] at hphys
  apply hphys.trans_eq
  change g ^ d * ((d : ℝ)^2 * Real.sqrt 2 ^ d * (g⁻¹ * K)) =
    (d : ℝ)^2 * Real.sqrt 2 ^ d * g ^ (d - 1) * K
  cases d with
  | zero => simp
  | succ n =>
      rw [Nat.succ_sub_one, pow_succ g, show g ^ n * g * ((↑(n + 1) : ℝ)^2 *
          Real.sqrt 2 ^ (n + 1) * (g⁻¹ * K)) =
        ((↑(n + 1) : ℝ)^2 * Real.sqrt 2 ^ (n + 1) * g ^ n * K) * (g * g⁻¹) by ring,
        mul_inv_cancel₀ hg.ne', mul_one]

/-- On the short lifted residual entries of the actual absorbed UV
covariance, the only changed factor pays the quarter-systole reserve.
The full Gram cost uses the normalized spectral mass. The principal
Gram cost uses the unweighted part of the same planar line mass. -/
theorem physicalT3_uvResidual_change_le_of_periodization
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees)
    (b v : Fin q → V) (hist : ContractionHistory q tree.toList.length)
    (l m : Fin q → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (x z : Fin q → HexCoord)
    {g η : ℝ} (hg : 0 < g) (hη : 0 ≤ η) :
    let n := q - tree.toList.length
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix l m
    let P : Matrix (Fin q) (Fin q) ℂ := fun a k => physicalVacuumNativeSiteImage S O j (x a) (z k) 0
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let mass (t : HexCoord) := firstIntegrationSpatialWeight η t * ‖f t‖
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
        (∑ χ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
          ‖physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
            (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ g →
    Summable mass → (∑' t, mass t) ≤ g →
    (∀ a k, HasSum (physicalVacuumNativeSiteImage S O j (x a) (z k)) (C a k)) →
    (∀ a k : Fin n,
      let diff := torusFirstStepModeCoordinates (x (contractionResidualBlack hist a)) -
        torusFirstStepModeCoordinates (z (contractionResidualWhite hist k))
      momentumNorm (diff.1, diff.2) ≤ vacuumTreeSystole T / 4) →
    ‖outerResidualIntegral tree b v hist C - outerResidualIntegral tree b v hist P‖ ≤
      Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        ((n : ℝ)^2 * Real.sqrt 2 ^ n * g ^ (n - 1) * ∑' t, mass t) := by
  intro n C P f mass hSpec hm hMass hC hshort
  have hdom (t : HexCoord) : ‖f t‖ ≤ mass t :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hη (Real.sqrt_nonneg _)))
  have hf := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  obtain ⟨A,B,hAB,hA,hB⟩ := physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    G S O w d hd hangle hchart hscale hO hinside cut hcut hsep r hr j g hg.le hSpec
  obtain ⟨U,W,hUW,hU,hW⟩ := physicalVacuumFirstChange_principalGram_of_latticeMass S O j x z hf
    ((hf.tsum_le_tsum hdom hm).trans hMass)
  have hentry a k := physicalVacuumNativeSite_sub_principal_le_of_quarterSystole S O j
    (x (contractionResidualBlack hist a)) (z (contractionResidualWhite hist k)) (_ : ℂ)
    hη (hshort a k) hm (hC _ _)
  refine (outerResidualIntegral_sub_le_of_gram tree htree b v hist C P (A ∘ l) (B ∘ m) U W
    (fun a k => hAB (l a) (m k)) hUW hg (fun a => hA (l a)) (fun k => hB (m k)) hU hW
    _ hentry).trans_eq ?_
  ring

end TiltedIsing.Impl.RG.Packet3
