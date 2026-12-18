-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarScaledShellMass
public import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import TiltedIsing.Impl.RG.ReferencePlanarTreeProductHaar
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import Mathlib.Tactic

/-! # The central shell tree defect with its root pinned -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- After pinning the root, the weighted difference of the selected line
products pays one central image defect. A chirality mismatch makes the
corresponding line zero on both sides. Constants are uniform down to
the stopping scale. -/
theorem referencePlanar_finiteShell_treeDifference_pinnedHaarMass
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C B c κ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (κ t : ℝ),
      h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ (2 : ℝ)^h →
      ∀ {n : ℕ} (root : Fin (n+1)) (a : ReferenceUVSquareTorus L) (rank : Fin (n+1) → ℕ)
        (_hr : ∀ i, i ≠ root → rank root < rank i)
        (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (_hp : ∀ i, rank (p i) < rank i.val)
        (d : {i : Fin (n+1) // i ≠ root} → ReferenceUVSquareTorus L)
        (fwd ω active : {i : Fin (n+1) // i ≠ root} → Bool),
      let I := {i : Fin (n+1) // i ≠ root}
      let G := ReferenceUVSquareTorus L
      let extend (y : I → G) (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else a
      let δ (y : I → G) (i : I) :=
        if fwd i then y i + (d i - extend y (p i)) else extend y (p i) + (d i - y i)
      let weight (x : G) := referenceUV_steinerEdgeWeight κ (t • referenceUV_squareCellLift L x) 0
      let T (i : I) (x : G) := if active i then -(weight x : ℂ) *
        referenceDensityFiniteTorusShellKernel L hL M h (ω i) (referenceUV_squareCellLift L x) else 0
      let P (i : I) (x : G) := if active i then -(weight x : ℂ) *
        shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (ω i))
          (-(referenceUV_squareCellLift L x)) else 0
      (∫⁻ y : I → G, ‖(∏ i, T i (δ y i)) - ∏ i, P i (δ y i)‖ₑ
        ∂Measure.pi (fun _ : I => (volume : Measure G))) ≤
        ∑ k : I, ∏ i : I, if i = k then
          ENNReal.ofReal (C * (2 : ℝ)^(-h) * Real.exp (-c * √((2 : ℝ)^h * L)))
        else ENNReal.ofReal (B * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨C, c, κD, hC, hc, hκD, hmark⟩ :=
    referencePlanar_finiteShell_sub_planar_markedHaarMass cstar hcstar
  obtain ⟨B, κT, hB, hκT, hmass⟩ := referencePlanar_finiteShell_scaledHaarMass cstar hcstar
  refine ⟨C, B+C, c, min κD κT, hC, by positivity, hc, lt_min hκD hκT, ?_⟩
  intro L _ hL M h κ t hh hstop hκ hκ₀ ht hts n root a rank hr p hp d fwd ω active
    I G extend δ weight T P
  let ν := Measure.pi (fun _ : I => (volume : Measure G))
  have : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have : (volume : Measure G).IsNegInvariant := by
    constructor
    have hn := Measure.measurePreserving_neg (volume : Measure (AddCircle L))
    exact (hn.prod hn).map_eq
  have hδ : MeasurePreserving δ ν ν :=
    referencePlanar_measurePreserving_orientedTreeCoordinates (volume : Measure G) root a rank hr p hp d fwd
  let tor (i : I) := referenceDensityFiniteTorusShellKernel L hL M h (ω i)
  let plan (i : I) (x : ℝ × ℝ) :=
    shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (ω i)) (-x)
  let U (i : I) (x : G) := ENNReal.ofReal (weight x) * ‖tor i (referenceUV_squareCellLift L x)‖ₑ
  let D (i : I) (x : G) := ENNReal.ofReal (weight x) *
    ‖tor i (referenceUV_squareCellLift L x) - plan i (referenceUV_squareCellLift L x)‖ₑ
  let A (i : I) (x : G) := U i x + D i x
  have hU (i : I) : Measurable (U i) := by
    have hw : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (t • x) 0) := by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop
    have htor : Continuous (tor i) := by
      unfold tor referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
      fun_prop
    exact (hw.measurable.ennreal_ofReal.mul htor.measurable.enorm).comp
      (referenceUV_squareCellLift_measurable L)
  have hD (i : I) : Measurable (D i) :=
    referencePlanar_finiteShell_weightedDefect_measurable L hL M h (ω i) κ t
  have hT (i : I) (x : G) : ‖T i x‖ₑ ≤ U i x := by
    have hw : 0 ≤ weight x := by unfold weight referenceUV_steinerEdgeWeight; positivity
    cases ha : active i
    · simp [T, ha]
    · simp only [T, ha, ite_true, neg_mul, U, tor]
      rw [enorm_neg, enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw]
  have hdiff (i : I) (x : G) : ‖T i x - P i x‖ₑ ≤ D i x := by
    have hw : 0 ≤ weight x := by unfold weight referenceUV_steinerEdgeWeight; positivity
    cases ha : active i
    · simp [T, P, ha]
    · simp only [T, P, ha, ite_true, ← mul_sub, D, tor, plan]
      rw [neg_mul, enorm_neg, enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw]
  have hP (i : I) (x : G) : ‖P i x‖ₑ ≤ A i x := by
    calc
      _ = ‖T i x + -(T i x - P i x)‖ₑ := by ring_nf
      _ ≤ ‖T i x‖ₑ + ‖-(T i x - P i x)‖ₑ := enorm_add_le _ _
      _ ≤ _ := by rw [enorm_neg]; exact add_le_add (hT i x) (hdiff i x)
  let F (k i : I) (x : G) := if i = k then D i x else A i x
  have hF (k i : I) : Measurable (F k i) := by
    by_cases e : i = k
    · simpa only [F, ite_eq_left e] using hD i
    · simpa only [F, ite_eq_right e, A, Pi.add_def] using (hU i).add (hD i)
  let J (k : I) (x : I → G) := ∏ i, F k i (x i)
  have hJ (k : I) : Measurable (J k) :=
    Finset.measurable_prod _ fun i _ => (hF k i).comp (measurable_pi_apply i)
  calc
    _ ≤ ∫⁻ y, ∑ k : I, (J k ∘ δ) y ∂ν := by
      apply lintegral_mono
      intro y
      exact referencePlanar_treeProduct_enorm_sub_le Finset.univ _ _ _ _
        (fun i => (hT i _).trans le_self_add) (fun i => hP i _) (fun i => hdiff i _)
    _ ≤ _ := by
      rw [lintegral_finsetSum _ fun k _ => (hJ k).comp hδ.measurable]
      apply Finset.sum_le_sum
      intro k _
      simp only [Function.comp_apply]
      rw [hδ.lintegral_comp (hJ k)]
      rw [show (∫⁻ x, J k x ∂ν) = ∏ i, ∫⁻ u, F k i u ∂volume from
        referencePlanar_lintegral_pi_prod _ _ (hF k)]
      apply Finset.prod_le_prod
      intro i _
      have hm := hmark L hL M h (ω i) κ t hh hstop hκ (hκ₀.trans (min_le_left _ _)) ht hts
      by_cases ei : i = k
      · simpa only [F, ite_eq_left ei] using hm
      · simp only [F, ite_eq_right ei, A]
        rw [lintegral_add_left (hU i)]
        have hu := hmass L hL M h (ω i) κ t hh hstop hκ (hκ₀.trans (min_le_right _ _)) ht hts
        have he : Real.exp (-c * √((2 : ℝ)^h * L)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
        calc
          _ ≤ ENNReal.ofReal (B * (2 : ℝ)^(-h)) + ENNReal.ofReal (C * (2 : ℝ)^(-h)) :=
            add_le_add hu (hm.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) he)))
          _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end TiltedIsing.Impl.RG
