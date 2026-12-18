-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumTaylorEvaluation
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSourceCertificate
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumWeightedArity
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningCurrentMerger
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumMass
import Mathlib.Tactic

/-! # Absolute Taylor mass of the native planar vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal NNReal Topology

private theorem vacuumTaylor_scale_mul_growth_le (D : InfraredShellData)
    (A : HmsosSampledFixedMarkReserve) (hD : D.dStar.val ≤ A.dmax.val) (j : ℕ) :
    infraredScale D j * A.growth.val ^ j ≤ A.dmax.val * dyadicWeight (3 / 4) j := by
  have hRate : A.growth.val / 2 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    refine (div_le_div_of_nonneg_right A.growth_le zero_le_two).trans_eq ?_
    rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [dyadicWeight_eq_rpow,
    show -((3 / 4 : ℝ) * (j : ℝ)) = -(3 : ℝ) * j / 4 by ring,
    two_rpow_neg_three_mul_div_four_eq]
  calc
    _ = D.dStar.val * (A.growth.val / 2) ^ j := by unfold infraredScale; rw [div_pow]; ring
    _ ≤ _ := mul_le_mul hD (pow_le_pow_left₀ (by positivity [A.growth.property]) hRate j)
      (by positivity [A.growth.property]) A.dmax.property.le

private theorem vacuumTaylor_boostedDegreeCap
    {s ρ G M : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hG : 0 ≤ G)
    (hDegree : 20 * Real.sqrt G ≤ ρ) (hM : 0 ≤ M) :
    let row (n : ℕ) := ((8 * (5 / 4 : ℝ)) * Real.sqrt (G * s)) ^ (n + 2) *
      (s * M / (ρ * Real.sqrt s) ^ (n + 2))
    Summable row ∧ ∑' n, row n ≤ s * M := by
  intro row
  let C := (5 / 4 : ℝ) ^ 2 * G
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hG
  have hCSqrt : Real.sqrt C = (5 / 4 : ℝ) * Real.sqrt G := by
    unfold C
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hCSqrt' : Real.sqrt (C * s) = (5 / 4 : ℝ) * Real.sqrt (G * s) := by
    unfold C
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have h := sourceRGFixedMarkVacuum_degreeCap_sum hs hρ hC
    (show 16 * Real.sqrt C ≤ ρ by rw [hCSqrt, ← mul_assoc]; norm_num; exact hDegree) hM
  simpa only [row, hCSqrt', mul_assoc] using h

/-- The native absolute vacuum Taylor mass on a joint source ball strictly
larger than the certified closed disc. The coefficient majorant is
summed before restricting to any complete degree and colour
(§5.5.1 [`sec:bulk-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.planarVacuumTaylorMassAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    ∃ βTail : ℝ, ∀ E : Finset CoefficientRgEdge,
      ∀ β (hlarge : B.β₀ ≤ β), βTail ≤ β →
      ∀ hβ ξ hξ w hw j,
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      letI := Q.ord
      ∃ R : ℝ≥0, B.r E < (R : ℝ) ∧
      let f (u : SourceRGRunningVacuumIndex) (a : CoefficientRgFiniteSource E) :=
        sourceRGRunningVacuumTerm Q.cutoff Q.matched.normalizedShells Q.matched.prescribedHistory
          Q.matched.initialInteraction (coefficientRgFirstStepSourceField Q.kernel Q.cutoff.shell.p) j a u
      (∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 (R : ℝ))) ∧
      (∀ u, f u 0 = 0) ∧
      Summable (fun z : SourceRGRunningVacuumIndex × ℕ =>
        (∑ e : Fin z.2 → E, ‖coefficientRgSourceTaylorReadout (f z.1) e‖) * (R : ℝ) ^ z.2) := by
  let C := h.data
  let A := C.reserve
  let Λ := C.wideCalc.c₁ / C.wideCalc.cΓ
  obtain ⟨Kord, hKord, hOrd⟩ := C.ordinary
  have hΛ : 0 < Λ := div_pos C.wideCalc.c₁_pos C.wideCalc.cΓ_pos
  have hRate : Tendsto (coefficientRgMovingScale B.MP.Cd B.MP.cd) atTop (nhds 0) := by
    unfold coefficientRgMovingScale
    exact firstBulkRate_tendsto_zero B.MP.Cd B.MP.cd B.MP.cd_pos
  have hSmall := hRate.eventually_le_const (div_pos (by norm_num : (0 : ℝ) < 1 / 4)
    (mul_pos hΛ hKord))
  obtain ⟨βTail, hTail⟩ := eventually_atTop.mp (hOrd.and hSmall)
  refine ⟨βTail, ?_⟩
  intro E
  let R := (B.r E + (A.radius E : ℝ)) / 2
  let L := 2 * A.R.val⁻¹
  intro β hlarge hβTail hβ ξ hξ w hw j Q
  let : LinearOrder FieldOccurrence := Q.ord
  let Rn : ℝ≥0 := ⟨R, (half_pos (add_pos (B.r_pos E) (C.reserve.radius_pos E))).le⟩
  have hRadius : B.r E < (A.radius E : ℝ) := (C.point β hlarge hβ ξ hξ w hw).2.2.2.2.1 E
  have hMid : B.r E < R := by dsimp only [R]; linarith only [hRadius]
  refine ⟨Rn, hMid, ?_⟩
  intro f
  let D := Q.cutoff
  let g := Q.matched.normalizedShells
  let H := Q.matched.prescribedHistory
  let V := Q.matched.initialInteraction
  let s := infraredScale D.shell j
  let Cmark := s * A.growth.val ^ j * A.B.val
  let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
  have hFrame : HmsosCanonicalSampledBulkFrameAt C.frame v Q :=
    (C.atFrame β hlarge hβ ξ hξ w hw).2
  obtain ⟨M, split, L₀, packing, _, _, _, _, hKernel⟩ := hFrame
  let kernel := movingFirstStepBulkKernel split (C.frame.family v) L₀ packing C.frame.sites M.param
  obtain ⟨_, _, _, _, hRadius, ⟨hScale, hSeries, hGrowth⟩, _⟩ :=
    C.point β hlarge hβ ξ hξ w hw
  have hShell := C.widePairing β hlarge hβ ξ hξ w hw j
  rw [C.wideKappa_eq] at hShell
  let G := Classical.choice hShell.1.1.2
  have hs : 0 < s := G.scale_pos
  obtain ⟨hFinite, hOrdNorm⟩ := (hTail β hβTail).1 hlarge hβ ξ hξ w hw j
  have hOrdSmall : Λ * ((sourceRGSourceFreeInput D g H V j).normAt A.κ.val A.ρ.val s).toReal ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left hOrdNorm hΛ.le).trans ?_
    rw [← mul_assoc, mul_comm (Λ * Kord)]
    exact (le_div_iff₀ (mul_pos hΛ hKord)).mp ((hTail β hβTail).2)
  have hDamp := vacuumTaylor_scale_mul_growth_le D.shell A hScale j
  have hCM : Cmark ≤ (A.dmax.val * A.B.val) * dyadicWeight (3 / 4) j := by
    unfold Cmark
    exact (mul_le_mul_of_nonneg_right hDamp A.B.property.le).trans_eq (mul_right_comm _ _ _)
  have hDamp₁ : dyadicWeight (3 / 4) j ≤ 1 := by
    rw [dyadicWeight_eq_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hMarkSmall : 2 * (C.widePoint.val / C.wideCalc.cΓ) * Cmark ≤ 1 / 4 := by
    have hp := div_nonneg C.widePoint.property.le C.wideCalc.cΓ_pos.le
    have hB : 0 ≤ A.dmax.val * A.B.val := mul_nonneg A.dmax.property.le A.B.property.le
    have hc := hCM.trans (mul_le_of_le_one_right hB hDamp₁)
    have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg zero_le_two hp)
    linarith only [hc', C.wideMarkedCap,
      show 2 * (C.widePoint.val / C.wideCalc.cΓ) * (A.dmax.val * A.B.val) =
        2 * ((C.widePoint.val / C.wideCalc.cΓ) * A.dmax.val * A.B.val) by ring]
  have hρ : 0 < A.ρ.val := A.ρ.property
  have hDegree : 20 * Real.sqrt C.wideCalc.cΓ ≤ A.ρ.val := by
    have hg := C.wideCalc.gram_reserve
    rw [C.wideRho_eq, ← mul_div_assoc] at hg
    have ht := (div_le_iff₀ hρ).mp hg
    linarith only [ht, hρ]
  have hOrdDegree : (4 * (5 / 4 : ℝ)) * Real.sqrt C.wideCalc.cΓ ≤ A.ρ.val := by
    linarith only [hDegree, Real.sqrt_nonneg C.wideCalc.cΓ]
  have hk : Q.kernel = kernel := hKernel
  have hAnalytic (F : Finset CoefficientRgEdge) n α x :
      AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
        sourceRGSourceFieldDifference D g H V
          (coefficientRgFirstStepSourceField kernel D.shell.p) j t n α x) 0 := by
    obtain ⟨p, hp⟩ := hSeries j F n α x
    rw [← hk]
    exact hp.analyticAt
  let b (l : ℕ) := A.growth.val ^ j * A.B.val * A.R.val⁻¹ ^ l
  have hb (l : ℕ) : 0 ≤ b l := by dsimp only [b]; positivity [A.growth.property, A.B.property, A.R.property]
  let cap (n l : ℕ) := s * b l / (A.ρ.val * Real.sqrt s) ^ n
  have hcap (n l : ℕ) : 0 ≤ cap n l :=
    div_nonneg (mul_nonneg hs.le (hb l)) (pow_nonneg (mul_nonneg hρ.le (Real.sqrt_nonneg _)) _)
  have hWord {l : ℕ} (hl : l ≠ 0) (e : Fin l → CoefficientRgEdge) :
      let F := coefficientRgSourceTupleSupport e
      let eF (i : Fin l) : F := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      let row := sourceRGFixedMarkWordRow D g H V kernel j A.κ.val A.ρ.val eF
      Summable row ∧ (∑' z, row z) ≤ b l := by
    intro F eF row
    have hw := hGrowth j hl F eF
    rw [hKernel] at hw
    refine ⟨hw.1, ((le_div_iff₀ (pow_pos A.R.property l)).mpr hw.2).trans_eq ?_⟩
    unfold b
    rw [div_eq_mul_inv, inv_pow]
  obtain ⟨hBudget, hCaps⟩ := sourceRGFixedMarkVacuum_degreeCap_of_wordBound
    D g H V kernel j A.κ.val hρ (fun l _ => b l) (fun hl e => hWord hl e)
  let Bfix (n l : ℕ) (e : Fin l → CoefficientRgEdge) :=
    if l = 0 then 0 else
      (∑' z, sourceRGMixedRunningFixedMarkRow D g H V kernel j A.κ.val
        (f := n) (fun _ => True) e z) / (n.factorial : ℝ)
  have hBudget' : SourceRGRunningFixedMarkBudget D g H V kernel j A.κ.val Bfix := by
    intro n l e hn hl
    simpa only [Bfix, hl, ite_false] using hBudget n l e hn hl
  have hCaps' (n l : ℕ) (e : Fin l → CoefficientRgEdge) (hn : 2 ≤ n) :
      Bfix n l e ≤ cap n l := by
    by_cases hl : l = 0
    · simpa only [Bfix, hl, ite_true] using hcap n 0
    · simpa only [Bfix, hl, ite_false] using hCaps n l e hn hl
  have hDeg (l : ℕ) (_ : l ≠ 0) :
      let row (n : ℕ) := ((8 * (5 / 4 : ℝ)) * Real.sqrt (C.wideCalc.cΓ * s)) ^ (n + 2) * cap (n + 2) l
      Summable row ∧ ∑' n, row n ≤ Cmark * A.R.val⁻¹ ^ l := by
    have h := vacuumTaylor_boostedDegreeCap hs hρ C.wideCalc.cΓ_pos.le hDegree (hb l)
    exact ⟨h.1, h.2.trans_eq (by dsimp only [b, Cmark]; ring)⟩
  have hCmark : 0 ≤ Cmark := by
    unfold Cmark
    exact mul_nonneg (mul_nonneg hs.le (pow_nonneg A.growth.property.le _)) A.B.property.le
  have hRad : B.r E < (A.radius E : ℝ) := hRadius E
  have hR₀ : 0 < R := half_pos (add_pos (B.r_pos E) ((B.r_pos E).trans hRad))
  have hR₁ : R < (A.radius E : ℝ) := by dsimp only [R]; linarith only [hRad]
  have hPacked : L * (E.card : ℝ) * R < 1 := by
    have hPack := A.packed E
    by_cases hE : E.card = 0
    · simp [hE]
    have hE' : 0 < (E.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
    have h := (mul_lt_mul_of_pos_left hR₁ hE').trans_le hPack
    have hi := mul_lt_mul_of_pos_left h (mul_pos zero_lt_two (inv_pos.mpr A.R.property))
    calc
      L * (E.card : ℝ) * R = L * ((E.card : ℝ) * R) := mul_assoc _ _ _
      _ < (2 * A.R.val⁻¹) * (A.R.val / 2) := hi
      _ = 1 := by field_simp [A.R.property.ne']
  let base (u : SourceRGRunningVacuumIndex) (t : CoefficientRgFiniteSource E) :=
    sourceRGRunningVacuumTerm D g H V (coefficientRgFirstStepSourceField kernel D.shell.p) j t u
  have hDisc (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      AnalyticOnNhd ℂ (fun t : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference D g H V
          (coefficientRgFirstStepSourceField kernel D.shell.p) j t n α x) (Metric.ball 0 R) := by
    obtain ⟨p, hp⟩ := hSeries j E n α x
    intro t ht'
    rw [← hk]
    apply hp.analyticAt_of_mem
    rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal]
    exact (Metric.mem_ball.mp ht').trans hR₁
  have hAnalyticBase (u : SourceRGRunningVacuumIndex) :
      AnalyticOnNhd ℂ (base u) (Metric.ball 0 R) := by
    intro t ht'
    rcases u with ⟨r, e, pins, z⟩
    simp only [base, sourceRGRunningVacuumTerm, sourceRGVacuumForestRow,
      jetKernelOneStepInputProduct]
    refine analyticAt_const.fun_mul (analyticAt_const.fun_mul (AnalyticAt.fun_mul ?_ analyticAt_const))
    apply Finset.analyticAt_fun_prod
    intro i _
    simp only [sourceRGRawMaskedInput]
    split_ifs
    · exact hDisc _ _ _ t ht'
    · exact analyticAt_const
    · exact analyticAt_const
  have hZero (e : Fin 0 → E) (u : SourceRGRunningVacuumIndex) :
      coefficientRgSourceTaylorReadout (base u) e = 0 :=
    sourceRGRunningVacuumTerm_taylorReadout_eq_zero_of_markedCard D g H V kernel j e
      (hAnalytic E) u (Finset.card_pos.mpr (Finset.mem_filter.mp u.2.2.1.property).2)
  let weight (m : ℕ) (e : Fin (m + 1) → E) :=
    sourceRGFixedMarkOutgoingWeight A.κ.val s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)
  have hWeight (m : ℕ) (e : Fin (m + 1) → E) : 1 ≤ weight m e := by
    unfold weight sourceRGFixedMarkOutgoingWeight
    exact Real.one_le_exp (mul_nonneg A.κ.property.le (Real.sqrt_nonneg _))
  have hWeighted (m : ℕ) (e : Fin (m + 1) → E) :
      let major (u : SourceRGRunningVacuumIndex) :=
        (∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2)) *
          (weight m e * ‖coefficientRgSourceTaylorReadout (base u) e‖)
      Summable major ∧ (∑' u, major u) ≤ (4 * Cmark) * L ^ (m + 1) :=
    sourceRGRunningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets
      split (C.frame.family v) L₀ packing C.frame.sites M.param D g H V j hρ
      C.widePoint.property.le G hShell.2 hFinite cap hcap Bfix (by norm_num) hOrdDegree
      hCmark (inv_nonneg.mpr A.R.property.le) hOrdSmall hMarkSmall ⟨0, Nat.succ_pos m⟩ e hDeg
      (fun n l i hn => hCaps' n l _ hn) hAnalytic hBudget'
  have he : f = base := by
    dsimp only [f, base, D]
    rw [hk]
  rw [he]
  refine ⟨hAnalyticBase, fun u => ?_, ?_⟩
  · simpa only [coefficientRgSourceTaylorReadout_zero_order] using hZero (Fin.elim0 : Fin 0 → E) u
  let mass (m : ℕ) (u : SourceRGRunningVacuumIndex) :=
    ∑ e : Fin m → E, ‖coefficientRgSourceTaylorReadout (base u) e‖
  let k := L * (E.card : ℝ)
  have hL : 0 ≤ L := mul_nonneg zero_le_two (inv_nonneg.mpr A.R.property.le)
  have hk₀ : 0 ≤ k := mul_nonneg hL (Nat.cast_nonneg _)
  have hMass (m : ℕ) : Summable (mass m) ∧ (∑' u, mass m u) ≤ (4 * Cmark) * k ^ m := by
    have hEach (e : Fin m → E) :
        let row (u : SourceRGRunningVacuumIndex) := ‖coefficientRgSourceTaylorReadout (base u) e‖
        Summable row ∧ (∑' u, row u) ≤ (4 * Cmark) * L ^ m := by
      intro row
      cases m with
      | zero =>
        simp only [row, hZero e, norm_zero, tsum_zero]
        exact ⟨summable_zero, mul_nonneg (mul_nonneg (by norm_num) hCmark) (pow_nonneg hL _)⟩
      | succ m =>
        obtain ⟨hS, hLe⟩ := hWeighted m e
        have hDom (u : SourceRGRunningVacuumIndex) :
            row u ≤ (∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2)) * (weight m e * row u) := by
          rw [← mul_assoc]
          refine le_mul_of_one_le_left (norm_nonneg _) ?_
          exact one_le_mul_of_one_le_of_one_le
            (by
              rw [← Finset.prod_const_one]
              exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
                (fun _ _ => one_le_pow₀ (by norm_num))) (hWeight m e)
        have hs := hS.of_nonneg_of_le (fun _ => norm_nonneg _) hDom
        exact ⟨hs, (hs.tsum_le_tsum hDom hS).trans hLe⟩
    refine ⟨summable_sum fun e _ => (hEach e).1, ?_⟩
    unfold mass
    rw [Summable.tsum_finsetSum (fun e _ => (hEach e).1)]
    refine (Finset.sum_le_sum fun e _ => (hEach e).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, k, mul_pow]
    ring
  let cost (z : ℕ × SourceRGRunningVacuumIndex) := mass z.1 z.2 * R ^ z.1
  have hNonneg (z : ℕ × SourceRGRunningVacuumIndex) : 0 ≤ cost z :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hR₀.le _)
  have hCost : Summable cost := by
    apply (summable_prod_of_nonneg hNonneg).mpr
    refine ⟨fun m => (hMass m).1.mul_right (R ^ m), ?_⟩
    have hGeom : Summable (fun m : ℕ => (4 * Cmark) * (k * R) ^ m) :=
      (summable_geometric_of_lt_one (mul_nonneg hk₀ hR₀.le) hPacked).mul_left _
    refine hGeom.of_nonneg_of_le (fun m => tsum_nonneg fun u => hNonneg (m, u)) (fun m => ?_)
    show (∑' u, mass m u * R ^ m) ≤ _
    rw [tsum_mul_right, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hMass m).2 (pow_nonneg hR₀.le _)
  exact hCost.prod_symm

end TiltedIsing.Impl.Transfer

end
