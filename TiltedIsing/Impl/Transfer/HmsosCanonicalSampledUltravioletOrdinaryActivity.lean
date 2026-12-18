-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
public import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # Ordinary activities for the sampled ultraviolet integration -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Filter
open scoped Classical ENNReal Topology

/-- The moving sampled slot costs on an ordinary chart, with the spatial
charge used in the source-marked cumulant. Every black slot uses the
ordinary column of the sampled covariance. -/
@[expose] noncomputable def hmsosSampledUVOrdinaryActivity
    (n : ℕ) (J M d u s : ℝ) (coef : ℂ) : ℝ :=
  ‖coef‖ * (J * Real.sqrt d + Real.sqrt (1 + u ^ 2)) ^ n *
    (J / Real.sqrt d + max 1 (3 * M / u)) ^ n * Real.exp (6 * s * (2 * n))

/-- The ordinary chart realizes the untransformed coefficients used by
both thin interactions and the free quadratic source. Its actual patch
matrix is the identity, including at a singular twist of the torus symbol
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVOrdinaryActivity_eq_completedEnvelope
    {T : RGTorusShape} (P : RGTorusPattern T) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (J M d u s : ℝ) (hJ : 0 ≤ J) (coef : ℂ) :
    let Ch := TorusFirstTreesInputChart.ordinary P
    ‖coef / (Ch.patchMatrix w y).det‖ *
      firstNodeCompletedEnvelope
        (fun _ : Fin Ch.n => J * Real.sqrt d) (fun _ => Real.sqrt (1 + u ^ 2))
        (fun i => if Ch.selected.IsWhiteInterior i then J * Real.sqrt d else J / Real.sqrt d)
        (fun i => if Ch.selected.IsWhiteInterior i then 1 else max 1 (3 * M / u)) *
      Real.exp (6 * s * (2 * Ch.n)) =
      hmsosSampledUVOrdinaryActivity (rgTorusPatternSize P) J M d u s coef := by
  intro Ch
  have hnone (i : Fin Ch.n) : ¬ Ch.selected.IsWhiteInterior i := by
    intro h
    exact h.1 rfl
  have hwhite : 1 ≤ J * Real.sqrt d + Real.sqrt (1 + u ^ 2) := by
    have hroot : 1 ≤ Real.sqrt (1 + u ^ 2) :=
      (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg u])
    exact hroot.trans (le_add_of_nonneg_left (mul_nonneg hJ (Real.sqrt_nonneg _)))
  have hblack : 1 ≤ J / Real.sqrt d + max 1 (3 * M / u) :=
    (le_max_left _ _).trans (le_add_of_nonneg_left (div_nonneg hJ (Real.sqrt_nonneg _)))
  simp only [show Ch.patchMatrix w y = 1 from TorusFirstTreesInputChart.ordinary_patchMatrix P w y,
    Matrix.det_one, div_one, firstNodeCompletedEnvelope, hnone, ite_false,
    max_eq_right hwhite, max_eq_right hblack, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hmsosSampledUVOrdinaryActivity, show Ch.n = rgTorusPatternSize P from Ch.size_eq]
  ring

/-- One numerical ordinary slot cost gives the rooted thin activity and
pays both slots of a free-source edge.

Statement (`thm:torus-first-step#torus-node-bounds`,
the proof of Theorem 5.15 [`thm:torus-first-step`], and `lem:finite-size-source-kernels#periodized-difference-and-marks`,
the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The common positive lower radius and numerical upper
bounds are chosen on the compact sampled family. They fix the activity
constants before temperature, weight, torus, twist and support. The thin
bound uses the labelled part of the actual split certificate and keeps
the reserved spatial mass in the rooted sum. The free-source bound uses
the genuine quadratic coefficient, including its source increment. -/
theorem hmsosSampledUVOrdinaryRootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (J₀ M u smax dmin dmax v : ℝ) (hJ₀ : 0 ≤ J₀)
    (hsmax : 0 ≤ smax) (hdmin : 0 < dmin) (hv : 0 ≤ v) :
    ∃ L K : ℝ, 1 ≤ L ∧ 0 < K ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (w : LiquidHoneycombWeights) (d J s : ℝ),
          dmin ≤ d → d ≤ dmax → 0 ≤ J → J ≤ J₀ → 0 ≤ s → s ≤ smax →
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori) (y : Fin 3 → ℂ), (∀ j, ‖y j‖ = 1) →
          ((∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
            (∑' P, if root ∈ rgTorusPatternSupport P then ENNReal.ofReal
              (hmsosSampledUVOrdinaryActivity (rgTorusPatternSize P) J M d u s
                (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P)) *
              TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
                (rgTorusPatternSupport P) else 0) ≤
              ENNReal.ofReal (K * Real.exp (-F.c₀ * Real.rpow β (2 / 5)))) ∧
          (∀ (e : RGTorusEdgeOrbit T) (A : ℂ),
            hmsosSampledUVOrdinaryActivity
              (rgTorusPatternSize (torusFirstTreesFreeSourcePattern e)) J M d u s
              (rgBerezinEdgeCoefficient T w y e * (Complex.exp A - 1)) ≤
              L ^ 2 * ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp A - 1)‖)) := by
  let B := max 1 (max (J₀ * Real.sqrt dmax + Real.sqrt (1 + u ^ 2))
    (J₀ / Real.sqrt dmin + max 1 (3 * M / u)))
  let L := B * Real.exp (6 * smax)
  have hB : 1 ≤ B := le_max_left _ _
  have hL : 1 ≤ L := by
    simpa only [one_mul] using mul_le_mul hB
      (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) hsmax)) zero_le_one (zero_le_one.trans hB)
  have hactivity (n : ℕ) (J d s : ℝ) (hdl : dmin ≤ d) (hdu : d ≤ dmax)
      (hJ : 0 ≤ J) (hJJ : J ≤ J₀) (hs : s ≤ smax) (z : ℂ) :
      hmsosSampledUVOrdinaryActivity n J M d u s z ≤ ‖z‖ * L ^ (2 * n) := by
    have hw : J * Real.sqrt d + Real.sqrt (1 + u ^ 2) ≤ B :=
      (add_le_add (mul_le_mul hJJ (Real.sqrt_le_sqrt hdu)
        (Real.sqrt_nonneg _) hJ₀) le_rfl).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb : J / Real.sqrt d + max 1 (3 * M / u) ≤ B :=
      (add_le_add ((div_le_div_of_nonneg_right hJJ (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left hJ₀ (Real.sqrt_pos.mpr hdmin) (Real.sqrt_le_sqrt hdl))) le_rfl).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have hw₀ : 0 ≤ J * Real.sqrt d + Real.sqrt (1 + u ^ 2) :=
      add_nonneg (mul_nonneg hJ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hb₀ : 0 ≤ J / Real.sqrt d + max 1 (3 * M / u) :=
      add_nonneg (div_nonneg hJ (Real.sqrt_nonneg _)) (zero_le_one.trans (le_max_left _ _))
    have he : Real.exp (6 * s * (2 * n)) ≤ Real.exp (6 * smax) ^ (2 * n) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ ≤ ‖z‖ * (B ^ n) * (B ^ n) * Real.exp (6 * smax) ^ (2 * n) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀ hw _) (norm_nonneg _))
          (pow_le_pow_left₀ hb₀ hb _) (pow_nonneg hb₀ _) (by positivity [zero_le_one.trans hB]))
          he (Real.exp_nonneg _) (by positivity [zero_le_one.trans hB])
      _ = _ := by
        rw [show 2 * n = n + n by omega, mul_pow, pow_add B]
        ac_rfl
  obtain ⟨K, hK, hroot⟩ := torusFirstTrees_thinRootedSum_expBound_indexed F
    L v hL hv
  refine ⟨L, K, hL, hK, ?_⟩
  filter_upwards [hroot] with β hroot
  intro D hβ ξ hξ C w d J s hdl hdu hJ hJJ _hs hss T hT y hy
  constructor
  · apply hroot hβ ξ hξ C T hT
    intro P
    apply ENNReal.ofReal_le_ofReal
    let z := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P
    have hz : ‖z‖ ≤ rgFermionThinRate D β ^ (2 * rgTorusPatternSize P) := by
      have hcoef : ‖((C.torusThinPart T hT P : ℝ) : ℂ)‖ ≤
          Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgTorusPatternSize P : ℝ)) := by
        simpa [Complex.norm_real, Real.norm_eq_abs, rgSplitCutoff] using C.torus_thin_bound T hT P
      calc
        ‖z‖ ≤ Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgTorusPatternSize P : ℝ)) * 1 := by
          dsimp only [z, rgTorusLabelledThinCoefficient]
          rw [norm_mul]
          exact mul_le_mul hcoef (rgBerezinPatternEdgeProduct_norm_le_one w y hy P)
            (norm_nonneg _) (Real.exp_nonneg _)
        _ = _ := by
          rw [mul_one, rgFermionThinRate, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
    exact (hactivity _ J d s hdl hdu hJ hJJ hss z).trans
      ((mul_le_mul_of_nonneg_right hz (pow_nonneg (zero_le_one.trans hL) _)).trans_eq
        (by rw [mul_comm, ← mul_pow]))
  · intro e A
    rw [torusFirstTrees_freeSourcePattern_size]
    exact (hactivity 1 J d s hdl hdu hJ hJJ hss _).trans_eq (by rw [mul_comm]; norm_num)

end TiltedIsing.Impl.Transfer

end
