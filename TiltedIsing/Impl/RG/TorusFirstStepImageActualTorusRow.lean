-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
public import TiltedIsing.Impl.RG.TorusFirstStepSpatialLog
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign
import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import Mathlib.Tactic

/-! # The actual signed torus row in occurrence coordinates -/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped FirstSourceGaussianBanach

/-- The site basis of the signed row is the quotient position and colour
basis used by the physical first-step insertion. -/
@[expose] noncomputable def torusFirstStepImageSiteEquiv (T : RGTorusShape) :
    Fin (2 * torusFirstStepSiteCount T) ≃ QuotientHexVertex (rgPeriodLattice T.basis) where
  toFun := torusFirstStepSupportVertex T
  invFun x := torusFirstStepImageSiteIndex T x.1 x.2
  left_inv i := by
    change torusFirstStepImageSiteIndex T (torusFirstStepSupportVertex T i).1
      (torusFirstStepSupportVertex T i).2 = i
    apply Fin.ext
    by_cases hi : i.val < torusFirstStepSiteCount T
    · simp [torusFirstStepSupportVertex, torusFirstStepImageSiteIndex, hi]
    · simp [torusFirstStepSupportVertex, torusFirstStepImageSiteIndex, hi]
      omega
  right_inv x := by
    obtain ⟨x, b⟩ := x
    let j := (rgBerezinCoordinateIndex T).symm x
    have hj : j.val < torusFirstStepSiteCount T := j.isLt
    change torusFirstStepSupportVertex T (torusFirstStepImageSiteIndex T x b) = (x, b)
    have hx : rgBerezinCoordinateIndex T j = x := (rgBerezinCoordinateIndex T).apply_symm_apply x
    cases b
    · have hlt : ¬ torusFirstStepSiteCount T + j.val < torusFirstStepSiteCount T := by omega
      simp [torusFirstStepImageSiteIndex, torusFirstStepSupportVertex, hlt, hx,
        show (rgBerezinCoordinateIndex T).symm x = j from rfl]
    · simp [torusFirstStepImageSiteIndex, torusFirstStepSupportVertex, hj, hx,
        show (rgBerezinCoordinateIndex T).symm x = j from rfl]

/-- The exact torus row before its BBF expansion. The external order
is represented by the exterior sign, the fast integration uses
the actual site covariance, and the tuple multiplicity carries one
factor 1/r!. Thus its signed summands can be expanded independently
over contraction trees without changing the row convention. -/
theorem torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let out := torusFirstStepImageSiteEquiv T
    let base (p : TorusFirstTreesInput T E) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar F β ξ hT D.cutoff.weights y p
    let X (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput D y
      (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1)
      out (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor 0 p)
    let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let terms := firstSourceOrdinaryLogCoefficient f
    let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
    let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
    let U := Finset.univ.image v
    let B := monomialBasis (torusFirstStepSiteCount T)
    let sign := B.coord U (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1))
    let gauge := ∏ i, torusFirstStepLocalGauge y
      (infraredTorusImageEquiv (rgPeriodLattice T.basis) (x i, 0), q.1 i)
    let term (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T E)) :=
      torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base 0 U /
        ((p.1 + 1).factorial : ℂ)
    Summable (fun p => ‖term p‖) →
    HasSum (fun p => gauge * sign * term p) (torusFirstStepImageTorusRow T y terms n q) := by
  intro E out base X C f terms x v U B sign gauge term hs
  have horder (r : ℕ) : B.coord U (terms (r + 1)) =
      ∑ p : Fin (r + 1) → TorusFirstTreesInput T E, term ⟨r, p⟩ := by
    have he := congrArg (B.coord U) (firstSourceGaussianTupleCumulant_log_coefficient
      (m := r + 1) C X)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [term]
    unfold torusFirstTreesActualSiteTupleCoefficient
    rw [div_eq_mul_inv, mul_comm]
  have hlog : Summable (fun r => ‖B.coord U (terms r)‖) := by
    have h := firstSource_finite_order_norm_summable _ hs
    apply (summable_nat_add_iff 1).mp
    simpa only [horder] using h
  have hrow : (∑' r, B.coord U (terms r)) = ∑' p, term p := by
    have h := hlog.of_norm.sum_add_tsum_nat_add 1
    have hzero : terms 0 = 0 := by simp [terms, firstSourceOrdinaryLogCoefficient]
    simp only [Finset.sum_range_one, hzero, map_zero, zero_add] at h
    rw [← h]
    simp_rw [horder]
    have hg := hs.of_norm.tsum_sigma
    simp only [tsum_fintype] at hg
    exact hg.symm
  change HasSum (fun p => gauge * sign * term p) (gauge * sign * ∑' r, B.coord U (terms r))
  rw [hrow]
  exact hs.of_norm.hasSum.mul_left _

end TiltedIsing.Impl.RG
