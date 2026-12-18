-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import TiltedIsing.Impl.Reference.WardClosing
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Ultrafilter

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem lipschitzOn_halfDisc_of_analyticBound
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hBound : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) :
    LipschitzOnWith (⟨M / (R/4), div_nonneg hM (by positivity)⟩ : ℝ≥0)
      f (closedBall 0 (R/2)) := by
  have hdisc (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R/2)) :
      closedBall z (R/4) ⊆ ball (0 : ℂ) R := by
    intro y hy
    rw [mem_ball]
    exact (dist_triangle y z 0).trans_lt
      (show dist y z + dist z 0 < R from by
        rw [mem_closedBall] at hy hz
        linarith)
  have hin : closedBall (0 : ℂ) (R/2) ⊆ ball 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (𝕜 := ℂ)
    (fun z hz => (hf z (hin hz)).differentiableAt) ?_ (convex_closedBall _ _)
  intro z hz
  change ‖deriv f z‖ ≤ M / (R/4)
  have hD : DiffContOnCl ℂ f (ball z (R/4)) := by
    refine ⟨hf.differentiableOn.mono (ball_subset_closedBall.trans (hdisc z hz)), ?_⟩
    rw [closure_ball _ (by positivity : (R/4 : ℝ) ≠ 0)]
    exact hf.continuousOn.mono (hdisc z hz)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hD
    (fun y hy => hBound y (hdisc z hz (sphere_subset_closedBall hy)))

/-- A common bound for holomorphic finite-period reads and their real
volume limits determine a holomorphic volume limit on the half disc. -/
theorem complexVolumeLimit_of_realLimits_and_eventually_boundedAnalytic
    {R s M : ℝ} (hR : 0 < R) (hs : 0 < s) (hM : 0 ≤ M)
    (f : ℝ → ℂ → ℂ) (realLimit : ℝ → ℂ)
    (hFinite : ∀ᶠ L in atTop, AnalyticOnNhd ℂ (f L) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, ‖f L z‖ ≤ M)
    (hReal : ∀ t : ℝ, |t| < s → Tendsto (fun L => f L t) atTop (𝓝 (realLimit t))) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 (R/2)) ∧
      ∀ z ∈ ball (0 : ℂ) (R/2), Tendsto (fun L => f L z) atTop (𝓝 (F z)) := by
  classical
  let d := R/2
  let K := closedBall (0 : ℂ) d
  let good (L : ℝ) := AnalyticOnNhd ℂ (f L) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, ‖f L z‖ ≤ M
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK : K ⊆ ball (0 : ℂ) R := closedBall_subset_ball (half_lt_self hR)
  let g (L : ℝ) : BoundedContinuousFunction K ℂ :=
    if h : good L then BoundedContinuousFunction.mkOfCompact
      ⟨fun z : K => f L z, h.1.continuousOn.comp_continuous continuous_subtype_val
        (fun z => hK z.property)⟩
    else 0
  have hg (L : ℝ) (h : good L) : ∀ z : K, g L z = f L z := fun z => by simp [g, h]
  let A := g '' {L | good L}
  have hIn (G : BoundedContinuousFunction K ℂ) (z : K) (hG : G ∈ A) : G z ∈ closedBall (0 : ℂ) M := by
    obtain ⟨L, hL, rfl⟩ := hG
    rw [hg L hL, mem_closedBall_zero_iff]
    exact hL.2 z (hK z.property)
  let C : ℝ≥0 := ⟨M / (R/4), div_nonneg hM (by positivity)⟩
  have hLip (G : A) : LipschitzWith C (G.val : K → ℂ) := by
    obtain ⟨L, hL, hG⟩ := G.property
    have h := lipschitzOn_halfDisc_of_analyticBound hR hM (f L) hL.1 hL.2
    intro x y
    change edist (G.val x) (G.val y) ≤ _
    rw [← hG, hg L hL, hg L hL]
    exact (lipschitzOnWith_iff_restrict.mp h) x y
  have hCompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall 0 M) (isCompact_closedBall _ _) A hIn
      (LipschitzWith.uniformEquicontinuous (fun G : A => (G.val : K → ℂ)) C hLip).equicontinuous
  have hMem : ∀ᶠ L in atTop, g L ∈ closure A :=
    hFinite.mono fun L hL => subset_closure ⟨L, hL, rfl⟩
  obtain ⟨G, hG, hCluster⟩ := hCompact.exists_mapClusterPt (Filter.le_principal_iff.mpr hMem)
  let ext (G : BoundedContinuousFunction K ℂ) (z : ℂ) := if h : z ∈ K then G ⟨z,h⟩ else 0
  have hExt (G : BoundedContinuousFunction K ℂ) (z : ℂ) (hz : z ∈ K) : ext G z = G ⟨z,hz⟩ := by simp [ext, hz]
  have hRestr : ball (0 : ℂ) d ⊆ K := ball_subset_closedBall
  have hUniform {l : Filter ℝ} (hl : l ≤ atTop) {G : BoundedContinuousFunction K ℂ} (hG : Tendsto g l (𝓝 G)) :
      TendstoUniformlyOn f (ext G) l (ball 0 d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hUnif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hG
    filter_upwards [(hFinite.filter_mono hl),
      (Metric.tendstoUniformly_iff.mp hUnif) ε hε] with L hL hV z hz
    simpa only [hExt G z (hRestr hz), hg L hL ⟨z,hRestr hz⟩] using hV ⟨z,hRestr hz⟩
  have hAnalyticAndReal (G : BoundedContinuousFunction K ℂ) (hCluster : MapClusterPt G atTop g) :
      AnalyticOnNhd ℂ (ext G) (ball 0 d) ∧
      ∀ t : ℝ, |t| < min s d → ext G t = realLimit t := by
    obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hCluster
    have hLim := hUniform hU hu
    refine ⟨(hLim.tendstoLocallyUniformlyOn.differentiableOn
      ((hFinite.filter_mono hU).mono fun L hL => hL.1.differentiableOn.mono (ball_subset_ball
        (half_le_self hR.le))) isOpen_ball).analyticOnNhd isOpen_ball, ?_⟩
    intro t ht
    have ht' : (t : ℂ) ∈ ball 0 d := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ht.trans_le (min_le_right ..)
    exact tendsto_nhds_unique (hLim.tendsto_at ht')
      ((hReal t (ht.trans_le (min_le_left ..))).mono_left hU)
  have hUnique (G' : BoundedContinuousFunction K ℂ) (_ : G' ∈ closure A) (hCluster' : MapClusterPt G' atTop g) :
      G' = G := by
    obtain ⟨hH, hRealG⟩ := hAnalyticAndReal G hCluster
    obtain ⟨hH', hRealG'⟩ := hAnalyticAndReal G' hCluster'
    have hEq := eqOn_disc_of_real_overlap (half_pos hR) (lt_min hs (half_pos hR)) hH' hH
      (fun t ht => (hRealG' t ht).trans (hRealG t ht).symm)
    let U : Set K := Subtype.val ⁻¹' ball (0 : ℂ) d
    have hEqU : EqOn (G' : K → ℂ) G U := by
      intro z hz
      exact (hExt G' z z.property).symm.trans ((hEq hz).trans (hExt G z z.property))
    apply BoundedContinuousFunction.ext
    intro z
    apply hEqU.closure G'.continuous G.continuous
    rw [closure_subtype]
    have hImage : (Subtype.val : K → ℂ) '' U = ball 0 d := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hx
        exact ⟨⟨x, hRestr hx⟩, hx, rfl⟩
    rw [hImage, closure_ball _ (half_pos hR).ne']
    exact z.property
  have hTendsto := hCompact.tendsto_nhds_of_unique_mapClusterPt hMem hUnique
  have hLim := hUniform le_rfl hTendsto
  exact ⟨ext G, (hAnalyticAndReal G hCluster).1, fun z hz => hLim.tendsto_at hz⟩

end TiltedIsing.Impl.Reference.Packet7R1
