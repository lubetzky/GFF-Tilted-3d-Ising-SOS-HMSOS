-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedProbes
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta
public import TiltedIsing.External.Defs.GMT17PrintedConservingMomenta
public import TiltedIsing.External.Defs.GMT17PrintedConservingWeight
public import TiltedIsing.External.Defs.GMT17PrintedConservingPairing
public import TiltedIsing.External.Defs.GMT17PrintedHasConservingGerm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! # Local Fourier coefficients on a conserving surface

The origin is on the conserving surface for the two color sequences used
by the jets. The first momentum then compensates the sum of the others.
In these coordinates the periodic delta of (6.17) is an ordinary delta
near the Fermi points.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff

theorem conservingMomenta_zero (n : ℕ) : conservingMomenta (0 : FreeMomenta n) = 0 := by
  ext i <;> cases i using Fin.cases <;> simp [conservingMomenta]

theorem continuous_conservingMomenta {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun p : FreeMomenta n => conservingMomenta p i) := by
  cases i using Fin.cases with
  | zero =>
    change Continuous (fun p : FreeMomenta n => -(∑ i, p i))
    exact (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).neg
  | succ i => exact continuous_apply i

/-- Restricting every packet to a small ball makes the product test
vanish when any free momentum leaves that ball. -/
theorem conservingWeight_eq_zero_of_not_mem_ball {j n : ℕ} (q : Probe j (n + 1))
    {r : ℝ} (hr : 0 < r) (hq : ∀ i, tsupport (q.packet i).density ⊆ ball 0 r)
    {p : FreeMomenta n} (hp : p ∉ ball 0 r) : conservingWeight q p = 0 := by
  have hn : ¬ ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => hn ((pi_norm_lt_iff hr).mpr h))
  have hz : (q.packet i.succ).density (p i) = 0 := by
    by_contra h
    have hm := hq i.succ (subset_closure h)
    exact hi (by simpa [Metric.mem_ball, dist_zero_right] using hm)
  exact Finset.prod_eq_zero (Finset.mem_univ i.succ) hz

/-- The local test identity depends only on the germ. In particular the
auxiliary function's values outside the tested neighborhood do not enter
the readout. -/
theorem HasConservingGerm.congr {j n : ℕ} {V : Probe j (n + 1) → ℂ} {color}
    {F G : FreeMomenta n → ℂ} (hF : HasConservingGerm V color F)
    (hFG : F =ᶠ[𝓝 0] G) : HasConservingGerm V color G := by
  obtain ⟨r, hr, hFc, hV⟩ := hF
  have hU : ball (0 : FreeMomenta n) r ∩ {p | F p = G p} ∈ 𝓝 0 :=
    inter_mem (ball_mem_nhds _ hr) hFG
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hU
  let s := min δ r
  have hs : 0 < s := lt_min hδ hr
  have hsr : s ≤ r := min_le_right _ _
  have hsub := (ball_subset_ball (min_le_left δ r)).trans hδsub
  have his : ball (0 : FreeMomenta n) s ⊆ ball 0 r := hsub.trans inter_subset_left
  refine ⟨s, hs, (hFc.mono his).congr (fun p hp => (hsub hp).2.symm), fun q hq hqs => ?_⟩
  rw [hV q hq (fun i => (hqs i).trans (ball_subset_ball hsr))]
  simp only [conservingPairing]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : p ∈ ball 0 s
  · rw [(hsub hp).2]
  · simp only [conservingWeight_eq_zero_of_not_mem_ball q hs hqs hp, mul_zero]

private theorem exists_testBump {u : Set Momentum} {p : Momentum} (hu : IsOpen u)
    (hp : p ∈ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ContDiffBump p, b.rOut ≤ ε ∧ tsupport b ⊆ u := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hp)
  let ρ := min ε (δ / 2)
  have hρ : 0 < ρ := lt_min hε (by positivity)
  let b : ContDiffBump p := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨b, min_le_left _ _, ?_⟩
  rw [b.tsupport_eq]
  intro x hx
  apply hsub
  rw [mem_ball]
  exact (mem_closedBall.mp hx).trans_lt ((min_le_right _ _).trans_lt (by linarith))

private theorem bump_weight_support {n : ℕ} {p : FreeMomenta n} {ε : ℝ} (hε : 0 < ε)
    (b : ∀ i, ContDiffBump (conservingMomenta p i)) (hb : ∀ i, (b i).rOut ≤ ε) :
    Function.support (fun x : FreeMomenta n => ∏ i, b i (conservingMomenta x i)) ⊆
      closedBall p ε := by
  classical
  intro x hx
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hε.le]
  intro i
  have hne : b i.succ (x i) ≠ 0 := by
    intro hz
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ i.succ) hz
  have hm : x i ∈ ball (conservingMomenta p i.succ) (b i.succ).rOut :=
    (b i.succ).support_eq ▸ hne
  exact ((mem_ball.mp hm).le.trans (hb i.succ))

private theorem separate_at {j n : ℕ} {V : Probe j (n + 1) → ℂ} {color} {F G : FreeMomenta n → ℂ}
    {r s : ℝ}
    (hF : ContinuousOn F (ball 0 r)) (hG : ContinuousOn G (ball 0 s))
    (hV : ∀ q, q.color = color →
      (∀ i, tsupport (q.packet i).density ⊆ ball 0 r ∩ ball 0 s) →
      V q = conservingPairing q F ∧ V q = conservingPairing q G)
    (p : FreeMomenta n) (hp : p ∈ ball 0 r ∩ ball 0 s)
    (hk : ∀ i, conservingMomenta p i ∈ allowedModes j ∩ (ball 0 r ∩ ball 0 s)) :
    F p = G p := by
  classical
  by_contra hne
  let u := ball (0 : FreeMomenta n) r ∩ ball 0 s
  have hu : IsOpen u := isOpen_ball.inter isOpen_ball
  let c := star (F p - G p)
  let A (x : FreeMomenta n) : ℝ := (c * (F x - G x)).re
  have hA : ContinuousOn A u :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul ((hF.mono inter_subset_left).sub (hG.mono inter_subset_right)))
  have hAp : 0 < A p := by
    have hnorm : 0 < ‖F p - G p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have he : A p = ‖F p - G p‖ ^ 2 := by
      change ((star (F p - G p)) * (F p - G p)).re = _
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [he]
    positivity
  have hU : u ∩ {x | 0 < A x} ∈ 𝓝 p :=
    inter_mem (hu.mem_nhds hp) ((hA.continuousAt (hu.mem_nhds hp)).tendsto (eventually_gt_nhds hAp))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hball : closedBall p ε ⊆ u ∩ {x | 0 < A x} := by
    intro x hx
    exact hsub (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [ε]; linarith)))
  let S := allowedModes j ∩ (ball (0 : Momentum) r ∩ ball 0 s)
  have hS : IsOpen S := (isOpen_allowedModes j).inter (isOpen_ball.inter isOpen_ball)
  choose b hb hbs using fun i => exists_testBump hS (hk i) hε
  let w (x : FreeMomenta n) : ℝ := ∏ i, b i (conservingMomenta x i)
  have hw : Continuous w :=
    continuous_finsetProd _ fun i _ => (b i).continuous.comp (continuous_conservingMomenta i)
  have hws : tsupport w ⊆ closedBall p ε :=
    closure_minimal (bump_weight_support hε b hb) isClosed_closedBall
  have hwc : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p ε)
      (subset_closure.trans hws)
  have hwp : w p = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact (b i).one_of_mem_closedBall (mem_closedBall_self (b i).rIn_pos.le)
  let q : Probe j (n + 1) := ⟨color, fun i =>
    ⟨fun x => (b i x : ℂ), Complex.ofRealCLM.contDiff.comp (b i).contDiff,
      (show Function.support (fun x => (b i x : ℂ)) ⊆ S by
        have he : Function.support (fun x => (b i x : ℂ)) = Function.support (b i) := by
          ext x; simp
        rw [he]
        exact subset_closure.trans (hbs i)).trans inter_subset_left⟩⟩
  have hq : ∀ i, tsupport (q.packet i).density ⊆ ball 0 r ∩ ball 0 s := by
    intro i
    have he : Function.support (q.packet i).density = Function.support (b i) := by
      ext x; simp [q]
    rw [tsupport, he, ← tsupport]
    exact (hbs i).trans inter_subset_right
  have hwq (x : FreeMomenta n) : conservingWeight q x = (w x : ℂ) := by
    simp [conservingWeight, w, q]
  obtain ⟨h₁, h₂⟩ := hV q rfl hq
  have hnorm : (((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹ ≠ 0 := by
    exact inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hj : (∫ x, F x * (w x : ℂ)) = ∫ x, G x * (w x : ℂ) := by
    apply mul_left_cancel₀ hnorm
    simpa only [conservingPairing, hwq] using h₁.symm.trans h₂
  have hTs : tsupport (fun x => (w x : ℂ)) = tsupport w := by
    have he : Function.support (fun x => (w x : ℂ)) = Function.support w := by
      ext x; simp
    exact congrArg closure he
  have hI (H : FreeMomenta n → ℂ) (hH : ContinuousOn H u) :
      Integrable (fun x => H x * (w x : ℂ)) := by
    have hC : ContinuousOn (fun x => H x * (w x : ℂ)) u :=
      hH.mul (Complex.continuous_ofReal.comp hw).continuousOn
    have hs : tsupport (fun x => H x * (w x : ℂ)) ⊆ tsupport w :=
      tsupport_mul_subset_right.trans hTs.subset
    exact (hC.continuous_of_tsupport_subset hu
      (hs.trans (hws.trans (hball.trans inter_subset_left)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hwc (subset_closure.trans hs))
  have hD : (∫ x, c * ((F x - G x) * (w x : ℂ))) = 0 := by
    simp only [integral_const_mul, sub_mul, integral_sub (hI F (hF.mono inter_subset_left))
      (hI G (hG.mono inter_subset_right)), hj, sub_self, mul_zero]
  have hCD : Integrable (fun x => c * ((F x - G x) * (w x : ℂ))) :=
    (hI (F - G) ((hF.mono inter_subset_left).sub (hG.mono inter_subset_right))).const_mul c
  have hreal : (∫ x, A x * w x) = 0 := by
    have h := Complex.reCLM.integral_comp_comm hCD
    rw [hD] at h
    simpa [A, ← mul_assoc, Complex.mul_re] using h
  have hAw : Continuous (fun x => A x * w x) :=
    (hA.mul hw.continuousOn).continuous_of_tsupport_subset hu
      (tsupport_mul_subset_right.trans (hws.trans (hball.trans inter_subset_left)))
  have hpos : 0 < ∫ x, A x * w x := by
    apply hAw.integral_pos_of_hasCompactSupport_nonneg_nonzero hwc.mul_left
    · intro x
      by_cases hx : w x = 0
      · simp [hx]
      · have hx' : x ∈ closedBall p ε := hws (subset_closure hx)
        exact mul_nonneg (hball hx').2.le (Finset.prod_nonneg fun i _ => (b i).nonneg)
    · exact (mul_pos hAp (by rw [hwp]; exact one_pos)).ne'
  exact hpos.ne' hreal

/-- Product tests separate continuous coefficient germs on the conserving
surface of (6.17), (6.33). No point values of an almost-everywhere
representative are used to define the germ. -/
theorem HasConservingGerm.eventuallyEq {j n : ℕ} {V : Probe j (n + 1) → ℂ}
    {color} {F G : FreeMomenta n → ℂ}
    (hF : HasConservingGerm V color F) (hG : HasConservingGerm V color G) :
    F =ᶠ[𝓝 0] G := by
  obtain ⟨r, hr, hFc, hFt⟩ := hF
  obtain ⟨s, hs, hGc, hGt⟩ := hG
  have hU : ball (0 : FreeMomenta n) r ∩ ball 0 s ∈ 𝓝 0 :=
    inter_mem (ball_mem_nhds _ hr) (ball_mem_nhds _ hs)
  have hQ (i : Fin (n + 1)) : ∀ᶠ p : FreeMomenta n in 𝓝 0,
      conservingMomenta p i ∈ allowedModes j ∩ (ball 0 r ∩ ball 0 s) := by
    apply (continuous_conservingMomenta i).continuousAt
    change _ ∈ 𝓝 (conservingMomenta (0 : FreeMomenta n) i)
    rw [conservingMomenta_zero n, Pi.zero_apply]
    exact inter_mem ((isOpen_allowedModes j).mem_nhds (zero_mem_allowedModes j))
      (inter_mem (ball_mem_nhds _ hr) (ball_mem_nhds _ hs))
  filter_upwards [hU, Filter.eventually_all.mpr hQ] with p hp hq
  exact separate_at hFc hGc (fun q hc h =>
    ⟨hFt q hc fun i => (h i).trans inter_subset_left,
      hGt q hc fun i => (h i).trans inter_subset_right⟩) p hp hq

end TiltedIsing.Impl.Reference.GMT17Printed
