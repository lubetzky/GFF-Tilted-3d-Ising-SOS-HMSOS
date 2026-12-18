-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawPlaneLimit
public import TiltedIsing.Impl.RG.CriticalFlowCofinalTori
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawCofinal
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity
import TiltedIsing.Impl.RG.CoefficientRgSectorCanonicalResponse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The plane probability from the canonical finite-source estimate -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge MeasureTheory Topology Transfer
open Dimers (translatePlaneMatching)

/-- The actual finite-source estimate constructs a stationary plane
probability on a general bounded-shape slice. One cofinal sequence gives
a convergent subsequence of plane lifts. Its MGF and every cofinal cylinder
limit are fixed by the same error estimate (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem coefficientRgCanonicalPlaneLimit_of_sourceMgfComparison
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (B : HmsosCanonicalAnalyticBulkResponse) (r C : Finset CoefficientRgEdge → ℝ)
    (hr : ∀ E, 0 < r E) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)
    (hshape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H)
    (hcofinal : ∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ F.tori) ∧
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    (hmgf : ∀ (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ F.tori),
      N E ≤ (T.scale : ℕ) → ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r E →
        ‖coefficientRgCanonicalSourceMgf F hb hξ T hT w (rgTorusPerfectEdgeMatching_nonempty T) E A -
          Complex.exp ((B.sourceFunctional E).limit A)‖ ≤ C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)) :
    HmsosCanonicalPlaneLimitAt F hb hξ w B r C N := by
  let hne (T : RGTorusShape) := rgTorusPerfectEdgeMatching_nonempty T
  let P (T : RGTorusShape) (hT : T ∈ F.tori) := coefficientRgCanonicalLaw F hb hξ T hT w (hne T)
  obtain ⟨U, hU, hscaleU, hiU⟩ := coefficientRgCofinalTori_with_injectiveNeighbors hshape hcofinal
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_planeLift_subsequence
    (fun k => hmsosCanonicalPlaneLift (P (U k.succPNat) (hU _)) (hiU _))
  let V (k : ℕ) := U (φ k).succPNat
  let hV (k : ℕ) := hU (φ k).succPNat
  let hiV (k : ℕ) := hiU (φ k).succPNat
  have hsuc : Tendsto (fun k : ℕ => k.succPNat) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b.val, fun k hk => hk.trans (Nat.le_succ k)⟩
  have hsv : Tendsto (fun k => ((V k).scale : ℕ)) atTop atTop :=
    hscaleU.comp (hsuc.comp hφ.tendsto_atTop)
  have hstat (d : HexCoord) : (μ : Measure PlaneHoneycombMatching).map (translatePlaneMatching d) =
      (μ : Measure PlaneHoneycombMatching) :=
    hmsosCanonicalPlaneLimit_map_translate_of_tendsto F hb hξ w V hV
      (fun k => hne (V k)) hiV μ hlim d
  let error (E : Finset CoefficientRgEdge) (T : RGTorusShape) :=
    C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
  have herror (E : Finset CoefficientRgEdge) {ι : Type} {l : Filter ι} {T : ι → RGTorusShape}
      (hs : Tendsto (fun k => ((T k).scale : ℕ)) l atTop) :
      Tendsto (fun k => error E (T k)) l (𝓝 0) := by
    have hs' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs
    simpa only [error, Real.rpow_eq_pow, Function.comp_apply, mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hs').const_mul (C E))
  have hbound (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ F.tori)
      (hN : N E ≤ (T.scale : ℕ)) (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ r E) :
      ‖coefficientRgPMFSourceMgf (P T hT) E A - Complex.exp ((B.sourceFunctional E).limit A)‖ ≤
        error E T := by
    rw [← coefficientRgCanonicalSourceMgf_eq_pmf]
    exact hmgf E T hT hN A hA
  have hmgfLimit (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ r E) :
      hmsosPlaneSourceMgf μ E A = Complex.exp ((B.sourceFunctional E).limit A) := by
    apply hmsosPlaneSourceMgf_eq_exp_of_tendsto (fun k => P (V k) (hV k)) hiV μ hlim E A _ _ (herror E hsv)
    filter_upwards [hsv.eventually_ge_atTop (N E)] with k hk
    exact hbound E (V k) (hV k) hk A hA
  refine ⟨μ, fun T _ => hne T, hstat, hmgfLimit, ?_, hmgf⟩
  intro T hT hscale S η
  have hmass : Tendsto (fun k => coefficientRgCanonicalCylinderMass (P (V k) (hV k)) S η)
      atTop (𝓝 ((μ : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v})) := by
    have h := hmsosPlaneLaw_tendsto_real_of_isClopen hlim (orientationCylinder_isClopen S η)
    change Tendsto (fun k => ((hmsosCanonicalPlaneLift (P (V k) (hV k)) (hiV k)) :
      Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v}) _ _ at h
    simpa only [hmsosCanonicalPlaneLift, ProbabilityMeasure.coe_mk,
      ← coefficientRgCanonicalCylinderMass_eq_liftedMeasure] using h
  obtain ⟨Ngeo, hgeo⟩ := freeSectorQuotientNeighbor_injective_of_shape H
  let E := coefficientRgCylinderSourceEdges S η
  have hdiff : ∀ᶠ k in atTop, |coefficientRgCanonicalCylinderMass (P (T k) (hT k)) S η -
      (μ : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v}| ≤
      (2 : ℝ) ^ E.card * error E (T k) / (Real.exp (r E) - 1) ^ E.card := by
    filter_upwards [hscale.eventually_ge_atTop (N E), hscale.eventually_ge_atTop Ngeo] with k hk hge
    apply coefficientRgCylinder_sub_limit_le_of_commonSourceMgf (P (T k) (hT k)) (fun j => P (V j) (hV j))
      (hgeo (T k) hge (hshape _ (hT k))) hiV S η
      (fun A => Complex.exp ((B.sourceFunctional E).limit A)) (hr E) (herror E hsv)
      (hbound E _ (hT k) hk) ?_ hmass
    filter_upwards [hsv.eventually_ge_atTop (N E)] with j hj
    exact hbound E _ (hV j) hj
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (((herror E hscale).const_mul ((2 : ℝ) ^ E.card)).div_const
    ((Real.exp (r E) - 1) ^ E.card))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hdiff) (by simpa only [mul_zero, zero_div] using ht)

end TiltedIsing.Impl.RG
