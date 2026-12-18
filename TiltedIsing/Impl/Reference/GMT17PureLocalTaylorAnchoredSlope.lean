-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPairAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeMoment
import Mathlib.Tactic

/-! # The actual signed coefficient of the anchored slope

The two coordinate jets of the affine term are inserted at the
anchor before Fourier averaging. The canonical black–white word
order gives the exterior sign in the local quadratic polynomial.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- Read the two slope contributions of a zero-derivative quadratic
word. The lift sign and first displacement moment are retained. -/
theorem taylorGridAverage_readout_slopeField_eq_localQuadratics
    (c0 : ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (a b : TaylorTrimLeg N) (ha : a.plus = false) (hb : b.plus = true)
    (hchir : b.site.1.2 = a.site.1.2) (ho : a.order = 0) :
    let d := nearestTaylorDisplacement L (a.displacement L b)
    let ε := -(a.liftSign L b * Complex.I)
    let χ (w : ℤˣ) : ℂ := if w = a.site.1.2 then 1 else 0
    (L : ℂ)^2 • taylorGridAverage c0 L N
        (taylorJetReadout c0 L N (a.field * taylorTrimSlopeField L a b)) =
      (ε * (d.1 : ℂ)) • localQuadratic c0 L 0 (fun w => (χ w, 0)) +
        (ε * (d.2 : ℂ)) • localQuadratic c0 L 0 (fun w => (0, χ w)) := by
  classical
  intro d ε χ
  let A := (L : ℂ)^2 • (taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap
  let j := a.point
  let w := a.site.1.2
  let M (o : TaylorJetOrder) := taylorJetGenerator N true ((j, w), o)
  let F := taylorJetGenerator N false ((j, w), 0)
  have hF : a.field = F := by
    rw [TaylorTrimLeg.field, ha]
    exact congrArg (taylorJetGenerator N false)
      (Prod.ext (Prod.ext rfl rfl) ho)
  have hanti (o : TaylorJetOrder) : F * M o = -(M o * F) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have h10 : ((1,0) : TaylorJetOrder) ≠ 0 := by decide
  have h01 : ((0,1) : TaylorJetOrder) ≠ 0 := by decide
  have hxy : ((1,0) : TaylorJetOrder) ≠ (0,1) := by decide
  have hX : A (F * M (1,0)) = -localQuadratic c0 L 0 (fun w => (χ w, 0)) := by
    rw [hanti, map_neg]
    apply congrArg Neg.neg
    have h := taylorGridAverage_jetPair_localQuadratic c0 L hL hN hgrid w j (1,0) 0
      (Or.inr (Or.inl ⟨rfl,rfl⟩))
    dsimp only at h
    simpa only [h10, h01.symm, hxy, false_and, and_false, false_or, ite_eq_right,
      eq_self, true_or, and_true, Pi.zero_def, ite_false, A, M, F, χ, w,
      LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply] using h
  have hY : A (F * M (0,1)) = -localQuadratic c0 L 0 (fun w => (0, χ w)) := by
    rw [hanti, map_neg]
    apply congrArg Neg.neg
    have h := taylorGridAverage_jetPair_localQuadratic c0 L hL hN hgrid w j (0,1) 0
      (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    dsimp only at h
    simpa only [h01, h10.symm, hxy.symm, false_and, and_false, false_or, ite_eq_right,
      eq_self, true_or, and_true, Pi.zero_def, ite_false, A, M, F, χ, w,
      LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply] using h
  change A (a.field * taylorTrimSlopeField L a b) = _
  rw [hF]
  simp only [taylorTrimSlopeField, directionalJetOne, hb, hchir, ite_true, mul_smul_comm,
    mul_add, map_smul, map_add]
  change a.liftSign L b • (Complex.I • ((d.1 : ℂ) • A (F * M (1,0)) +
    (d.2 : ℂ) • A (F * M (0,1)))) = _
  rw [hX, hY]
  simp only [ε, smul_add, smul_smul, smul_neg, neg_smul, neg_mul, mul_assoc]

end TiltedIsing.Impl.Reference.GMT20Parameters
