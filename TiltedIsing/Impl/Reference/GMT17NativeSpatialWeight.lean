-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChargedRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatialRows
import TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSegment
import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # First-moment weights for pinned native coefficients

Distances are measured on the metric torus. The diameter of a
connected output costs at most one first-moment factor per input
support and per tree line. The choice of a shortest representative is
used only for distances and absolute sums.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG GMT20Parameters SiteCluster
open scoped ENNReal

/-- The generator position in the quotient metric, independent of its flavor. -/
@[expose] noncomputable def nativeGeneratorPosition (n : ℕ) (g : Fin (2 * (2 * pairCount n))) :
    AddCircle (side n : ℝ) × AddCircle (side n : ℝ) :=
  let x := ((nativeFastSiteEquiv n).symm (genSite g)).1
  (↑((x.1.val : ℕ) : ℝ), ↑((x.2.val : ℕ) : ℝ))

/-- Polynomial order-one diameter weight used for the sine jet. -/
@[expose] noncomputable def nativeSupportMoment (n : ℕ) (S : Finset (Fin (2 * (2 * pairCount n)))) :
    ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (1 + Metric.diam (↑(S.image (nativeGeneratorPosition n)) :
    Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))))

/-- Polynomial order-one weight on a tree line. -/
@[expose] noncomputable def nativeEdgeMoment (n : ℕ) (g h : Fin (2 * (2 * pairCount n))) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + dist (nativeGeneratorPosition n g) (nativeGeneratorPosition n h))

theorem nativeSupportMoment_mono (n : ℕ) {S T : Finset (Fin (2 * (2 * pairCount n)))}
    (h : S ⊆ T) : nativeSupportMoment n S ≤ nativeSupportMoment n T := by
  classical
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add_right
  refine Metric.diam_mono ?_ (T.image (nativeGeneratorPosition n)).finite_toSet.isBounded
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (h hg))

private theorem treeMoment_le {E G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    [DecidableEq E] (p : E → G) {r : ℕ}
    (τ : Fin (r + 1) → Finset E)
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (x y : Fin r → E) (hx : ∀ i, x i ∈ τ (firstTreeLabelledParent T i))
    (hy : ∀ i, y i ∈ τ i.succ) :
    1 + Metric.diam (((Finset.univ.biUnion τ).image p : Finset G) : Set G) ≤
      (∏ i, (1 + Metric.diam (((τ i).image p : Finset G) : Set G))) *
        ∏ i, (1 + dist (p (x i)) (p (y i))) := by
  obtain h := labelledTree_steinerWeight_le 0 le_rfl T (fun i => (τ i).image p)
    (p ∘ x) (p ∘ y)
    (fun i => Finset.mem_image_of_mem p (hx i)) (fun i => Finset.mem_image_of_mem p (hy i))
  simp only [referenceUV_steinerWeight, referenceUV_steinerEdgeWeight, mul_zero, zero_mul,
    Real.exp_zero, mul_one, Function.comp_apply] at h
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow] at h
  rw [Finset.biUnion_image]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp h

theorem nativeSupportMoment_glue (n r : ℕ) (τ : Fin (r + 1) → Finset (Fin (2 * (2 * pairCount n))))
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (x y : Fin r → Fin (2 * (2 * pairCount n)))
    (hx : ∀ i, x i ∈ τ (firstTreeLabelledParent T i)) (hy : ∀ i, y i ∈ τ i.succ) :
    nativeSupportMoment n (Finset.univ.biUnion τ) ≤
      (∏ i, nativeSupportMoment n (τ i)) * ∏ i, nativeEdgeMoment n (x i) (y i) := by
  classical
  let A (i : Fin (r + 1)) := 1 + Metric.diam
    (↑((τ i).image (nativeGeneratorPosition n)) : Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))
  let B (i : Fin r) := 1 + dist (nativeGeneratorPosition n (x i)) (nativeGeneratorPosition n (y i))
  have hA (i) : 0 ≤ A i := by dsimp only [A]; positivity
  have hB (i) : 0 ≤ B i := by dsimp only [B]; positivity
  change ENNReal.ofReal _ ≤ (∏ i, ENNReal.ofReal (A i)) * ∏ i, ENNReal.ofReal (B i)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hA i),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hB i),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hA i)]
  exact ENNReal.ofReal_le_ofReal (treeMoment_le (nativeGeneratorPosition n) τ T x y hx hy)

private theorem quotientRadius_realPosition_period (n : ℕ) (x q : Position) :
    quotientRadius (side n : ℝ) (realPosition (x + periodDisplacement n q)) =
      quotientRadius (side n : ℝ) (realPosition x) := by
  have h : realPosition (x + periodDisplacement n q) =
      realPosition x + ((side n : ℝ) * (q.1 : ℝ), (side n : ℝ) * (q.2 : ℝ)) := by
    apply Prod.ext <;> simp [realPosition, periodDisplacement]
  rw [h, quotientRadius_add_period]

private theorem quotientRadius_realPosition_reduce (n : ℕ) (x : Position) :
    quotientRadius (side n : ℝ) (realPosition x) =
      quotientRadius (side n : ℝ) (realPosition (liftSite (reduceSite n x))) := by
  rw [← quotientRadius_realPosition_period n (liftSite (reduceSite n x))
    (x.1 / (side n : ℤ), x.2 / (side n : ℤ)), liftSite_reduce_add_period]

private theorem quotientRadius_centered (n : ℕ) (x : Position) :
    quotientRadius (side n : ℝ) (realPosition x) =
      ‖realPosition (centeredSiteLift (reduceSite n x))‖ := by
  let a := reduceSite n x
  have he : quotientRadius (side n : ℝ) (realPosition x) =
      quotientRadius (side n : ℝ) (realPosition (centeredSiteLift a)) := by
    rw [quotientRadius_realPosition_reduce n x,
      quotientRadius_realPosition_reduce n (centeredSiteLift a), reduceSite_centeredSiteLift]
  rw [he]
  have hL : (0 : ℝ) < side n := by exact_mod_cast NeZero.pos (side n)
  have hb (t : ZMod (side n)) : |(t.valMinAbs : ℝ)| ≤ (side n : ℝ) / 2 := by
    have h := ZMod.valMinAbs_mem_Ioc t
    have h₁ : -(side n : ℝ) < (t.valMinAbs : ℝ) * 2 := by exact_mod_cast h.1
    have h₂ : (t.valMinAbs : ℝ) * 2 ≤ side n := by exact_mod_cast h.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [quotientRadius, centeredSiteLift, realPosition, Prod.norm_def, Real.norm_eq_abs,
    circDist_eq_abs hL.le (hb _), a]

/-- The geometric moment is exactly the norm of the chosen centered displacement. -/
theorem dist_nativeGeneratorPosition (n : ℕ) (g h : Fin (2 * (2 * pairCount n))) :
    dist (nativeGeneratorPosition n g) (nativeGeneratorPosition n h) =
      ‖realPosition (centeredSiteLift (((nativeFastSiteEquiv n).symm (genSite g)).1 -
        ((nativeFastSiteEquiv n).symm (genSite h)).1))‖ := by
  let x := ((nativeFastSiteEquiv n).symm (genSite g)).1
  let y := ((nativeFastSiteEquiv n).symm (genSite h)).1
  have hL : (0 : ℝ) < side n := by exact_mod_cast NeZero.pos (side n)
  change dist (taylorTorusPoint (side n : ℝ) (realPosition (liftSite x)))
    (taylorTorusPoint (side n : ℝ) (realPosition (liftSite y))) = _
  rw [dist_comm, dist_taylorTorusPoint hL]
  have hs : realPosition (liftSite x) - realPosition (liftSite y) =
      realPosition (liftSite x - liftSite y) := by
    apply Prod.ext <;> simp [realPosition]
  rw [hs, quotientRadius_centered]
  have hr : reduceSite n (liftSite x - liftSite y) = x - y := by
    apply Prod.ext <;> simp [reduceSite, liftSite]
  rw [hr]

/-- The quotient point is independent of the integer lift used to form it. -/
theorem taylorTorusPoint_native_reduce (n : ℕ) (x : Position) :
    taylorTorusPoint (side n : ℝ) (realPosition (liftSite (reduceSite n x))) =
      taylorTorusPoint (side n : ℝ) (realPosition x) := by
  have h (q : ℤ) : ((↑((side n : ℝ) * (q : ℝ))) : AddCircle (side n : ℝ)) = 0 := by
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  conv_rhs => rw [← liftSite_reduce_add_period n x]
  apply Prod.ext <;>
    simp only [taylorTorusPoint, realPosition, periodDisplacement, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, AddCircle.coe_add, h, add_zero]

/-- Uniform first-moment tree-line bound in the torus metric at a fixed shell. -/
theorem nativeChargedCovariance_edgeMoment_bound (j : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ →
      ∀ g, (∑' g', 2 * genKernel (nativeChargedCovariance n (finiteCovariance n j z)) g g' *
        nativeEdgeMoment n g g') ≤ ENNReal.ofReal G := by
  obtain ⟨G, hG, h⟩ := nativeChargedCovariance_genMoment_bound j hρ₀ hρ₁
  refine ⟨G, hG, fun n z hz g => ?_⟩
  simpa only [nativeEdgeMoment, dist_nativeGeneratorPosition, nativeCenteredEdgeMoment] using h n z hz g

end TiltedIsing.Impl.Reference.GMT17Native
