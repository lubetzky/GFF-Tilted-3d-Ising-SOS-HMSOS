-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingCutoffScaledJets
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalBareScaledClearance
public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastSymbolJets

import Mathlib.Tactic

/-! # Fast multiplier jets tracking the bare-symbol clearance -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ContDiff Topology

private theorem movingFastCovariance_eventuallyZero_of_plateau
    {ι : Type*} {W : CoefficientRgCompactLiquidWeightSet} {w : ι → LiquidHoneycombWeights}
    {F : ι → DressedDispersionSourceFastFamily} {r : ℝ}
    (h : CoefficientRgFastPlateauUniformInputs W w F r)
    (i : ι) (y : DressedSourceParameter (F i).s₀.val (F i).bStar) (k : ℝ × ℝ)
    (hk : momentumNorm (k - liquidRootPlus (w i)) < r ∨
      momentumNorm (k - liquidRootMinus (w i)) < r) :
    movingFastCovarianceSymbol (sourceFastSetup (F i) y) =ᶠ[𝓝 k] fun _ => (0 : ℂ) := by
  let P := sourceFastSetup (F i) y
  have hzero (q : ℝ × ℝ) (hc : physicalDispersionCutoff P q = 1) :
      movingFastCovarianceSymbol P q = 0 := by
    by_cases hz : P.mu q = 0
    · simp [movingFastCovarianceSymbol, hz]
    · rw [movingFastCovariance_sourceFormula P q hz, hc]
      simp
  have hopen (p : ℝ × ℝ) : IsOpen {q | momentumNorm (q - p) < r} :=
    isOpen_lt (by fun_prop [momentumNorm]) continuous_const
  rcases hk with hk | hk
  · filter_upwards [(hopen _).mem_nhds hk] with q hq
    have hχ := (F i).physicalCutoff_eq_one_near_barePlus y (q - liquidRootPlus (w i))
      (lt_of_lt_of_le hq (h.radius i))
    rw [h.plus i, show liquidRootPlus (w i) + (q - liquidRootPlus (w i)) = q by abel] at hχ
    exact hzero q hχ
  · filter_upwards [(hopen _).mem_nhds hk] with q hq
    have hχ := (F i).physicalCutoff_eq_one_near_bareMinus y (q - liquidRootMinus (w i))
      (lt_of_lt_of_le hq (h.radius i))
    rw [h.minus i, show liquidRootMinus (w i) + (q - liquidRootMinus (w i)) = q by abel] at hχ
    exact hzero q hχ

private theorem shellMultiPartial_congr_nhds {f g : ℝ × ℝ → ℂ} {k : ℝ × ℝ}
    (h : f =ᶠ[𝓝 k] g) (a b : ℕ) :
    shellMultiPartial f (a, b) k = shellMultiPartial g (a, b) k := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  exact (infraredDirectionalJet_congr (1, 0) a
    (infraredDirectionalJet_congr (0, 1) b h)).eq_of_nhds

/-- Derivative bounds on the physical fast multiplier with explicit
dependence on the bare-symbol gap and cutoff radius. The constants for
the bare Kasteleyn symbol are fixed before either quantity
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgMovingFastCovariance_jets_of_clearance :
    ∃ M G : ℝ, 0 < M ∧ 0 < G ∧
      ∀ {ι : Type*} {W : CoefficientRgCompactLiquidWeightSet} {w : ι → LiquidHoneycombWeights}
        {F : ι → DressedDispersionSourceFastFamily} {r : ℝ},
        CoefficientRgFastPlateauUniformInputs W w F r →
        ∀ {δ C B : ℝ}, 0 < δ → 0 < C → 0 < B →
        (∀ i k, k ∈ physicalMomentumFundamentalSquare →
          r ≤ momentumNorm (k - liquidRootPlus (w i)) →
          r ≤ momentumNorm (k - liquidRootMinus (w i)) → δ ≤ ‖kasteleynSymbol (w i) k‖) →
        (∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
          ContDiff ℝ ∞ (fun q => (physicalDispersionCutoff (sourceFastSetup (F i) y) q : ℂ))) →
        (∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar) n q,
          ‖iteratedFDeriv ℝ n
            (fun k => (physicalDispersionCutoff (sourceFastSetup (F i) y) k : ℂ)) q‖ ≤
            C * B ^ n * (Nat.factorial n : ℝ) ^ 2) →
        ∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
        ∀ k ∈ physicalMomentumFundamentalSquare, ∀ a b,
          ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (F i) y)) (a, b) k‖ ≤
            ((1 + C) * δ⁻¹) * (2 * max B (4 * G * (1 + δ⁻¹ * M))) ^ (a + b) *
              (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨Aμ, Bμ, hAμ, hBμ, hμjet⟩ := kasteleynSymbol_gevrey_uniform
  refine ⟨Aμ, Bμ, hAμ, hBμ, ?_⟩
  intro ι W w F r h δ C Bn hδ hC hBn hlower hsm hbound
  let An := 1 + C
  let S := max Bn (4 * Bμ * (1 + δ⁻¹ * Aμ))
  have hAn : 0 < An := by dsimp [An]; positivity
  have hS : 0 < S := hBn.trans_le (le_max_left _ _)
  intro i y k hk a b
  let P := sourceFastSetup (F i) y
  by_cases hnear : momentumNorm (k - liquidRootPlus (w i)) < r ∨
      momentumNorm (k - liquidRootMinus (w i)) < r
  · rw [shellMultiPartial_congr_nhds (movingFastCovariance_eventuallyZero_of_plateau h i y k hnear)]
    simp [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
      ← infraredDirectionalJet_eq_partialY, infraredDirectionalJet_const]
    positivity
  · have hfar := not_or.mp hnear
    let μ := kasteleynSymbol (w i)
    have hμsm : ContDiff ℝ ∞ μ := (kasteleynSymbol_isGevreyTwo (w i)).1
    have hlow : δ ≤ ‖μ k‖ := hlower i k hk (le_of_not_gt hfar.1) (le_of_not_gt hfar.2)
    let U := {q : ℝ × ℝ | μ q ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hμsm.continuous continuous_const
    have hmem : k ∈ U := norm_pos_iff.mp (hδ.trans_le hlow)
    have hrec := shellMultiPartial_inverse_gevreyTwo hU
      hμsm.contDiffOn (fun _ hx => hx) k hmem δ Aμ Bμ hδ hAμ hBμ hlow
      (fun m n => (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        hμsm.contDiffOn k (Set.mem_univ k) m n).trans (hμjet (w i) (m + n) k))
    let χ : ℝ × ℝ → ℂ := fun q => (physicalDispersionCutoff P q : ℂ)
    let top : ℝ × ℝ → ℂ := fun q => 1 - χ q
    have hχsm : ContDiff ℝ ∞ χ := hsm i y
    have htop : ContDiff ℝ ∞ top := contDiff_const.sub hχsm
    have hquot : movingFastCovarianceSymbol P =ᶠ[𝓝 k] fun q => top q * (μ q)⁻¹ := by
      filter_upwards [hU.mem_nhds hmem] with q hq
      have hs : P.mu q = μ q := h.symbol i y q
      rw [movingFastCovariance_sourceFormula P q (hs.symm ▸ hq), hs]
      rfl
    rw [shellMultiPartial_congr_nhds hquot]
    apply shellMultiPartial_mul_gevreyTwo_bound hU htop.contDiffOn
      (hμsm.contDiffOn.inv (fun _ hx => hx)) k hmem An δ⁻¹ S hAn.le (by positivity) hS.le
    · intro m n
      apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ htop.contDiffOn
        k (Set.mem_univ k) m n).trans
      generalize m + n = j
      have hbnd (j : ℕ) : ‖iteratedFDeriv ℝ j χ k‖ ≤
          C * S ^ j * (Nat.factorial j : ℝ) ^ 2 :=
        (hbound i y j k).trans (by gcongr; exact le_max_left _ _)
      cases j with
      | zero =>
        have h₀ : ‖χ k‖ ≤ C := by simpa [norm_iteratedFDeriv_zero] using hbnd 0
        simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
          one_pow, mul_one]
        exact (norm_sub_le 1 (χ k)).trans (by simpa [An] using add_le_add_left h₀ 1)
      | succ j =>
        change ‖iteratedFDeriv ℝ (j + 1) ((fun _ => (1 : ℂ)) - χ) k‖ ≤ _
        have horder : ((j + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by
          exact_mod_cast (le_top : ((j + 1 : ℕ) : ℕ∞) ≤ ⊤)
        rw [iteratedFDeriv_sub_apply (i := j + 1) (x := k)
          (contDiff_const.contDiffAt.of_le horder) (hχsm.contDiffAt.of_le horder)]
        simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub, norm_neg]
        exact (hbnd (j + 1)).trans (by gcongr; dsimp [An]; linarith)
    · intro m n
      exact (hrec m n).trans (by gcongr; exact le_max_right _ _)


/-- The physical Kasteleyn fast multipliers from a fixed witness have
coordinate jet growth of order (s^{-1}) at outer scale (s).
The constants are chosen before (s), the chart point and the jet
order (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgKasteleynMovingFast_scaledJets
    (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (s : {u : ℝ // 0 < u}), s.val ≤ 1 →
      ∀ b : ℝ, ∀ hb : 0 < b,
      ∀ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∀ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
        let F := kasteleynMovingFastFamilyOf w W s b hb hs hbs
        ∀ y : DressedSourceParameter s.val b, ∀ k ∈ physicalMomentumFundamentalSquare,
        ∀ a d,
          ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, d) k‖ ≤
            (A / s.val) * (B / s.val) ^ (a + d) * (Nat.factorial (a + d) : ℝ) ^ 2 := by
  let X : CoefficientRgCompactLiquidWeightSet :=
    ⟨{w}, by rw [Set.image_singleton]; exact isCompact_singleton⟩
  let S := kasteleynDressedDispersionSourceWith w W
  let P := dressedSourceChartControl S
  have hrad : 0 < P.fixedChartRadius := by
    let u : {t : ℝ // 0 < t} := ⟨P.scaleBound, P.scaleBound_pos⟩
    have hcut : dressedDispersionFamilyAdaptedCutoff S.chart u 0 (0, 0) = 1 := by
      have hmatrix : dressedChartMatrixApply
          (dressedDispersionFamilyCoordinateMatrix S.chart u 0) (0, 0) = (0, 0) := by
        ext <;> simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
      simpa [dressedDispersionFamilyAdaptedCutoff, hmatrix] using
        S.chart.chi_one (0, 0) (by simp [momentumNorm])
    have hzero : physicalChartParameterNorm 0 ≤ u.val * u.val := by
      simpa [physicalChartParameterNorm] using mul_nonneg u.property.le u.property.le
    obtain ⟨_, _, h⟩ := P.plusSupportInFixedChart u.val u.property le_rfl
      u.val u.property le_rfl 0 hzero (0, 0) (by rw [hcut]; norm_num)
    exact (momentumNorm_nonneg _).trans_lt h
  let t := min (16 * P.matrixBound)⁻¹ (P.fixedChartRadius / 2)
  have ht : 0 < t :=
    lt_min (inv_pos.mpr (by positivity [P.matrixBound_pos]))
      (half_pos hrad)
  obtain ⟨m, hm, hgap⟩ := coefficientRgKasteleynSymbol_scaledClearance w ht
  obtain ⟨C, R, hC, hR, hcut⟩ := coefficientRgMovingCutoff_GevreyTwo_with_chartBounds
  obtain ⟨M, G, hM, hG, hfast⟩ := coefficientRgMovingFastCovariance_jets_of_clearance
  let A := (1 + C) / m
  let B := 2 * max (R * (2 * P.matrixBound + 1)) (4 * G * (1 + M / m))
  refine ⟨A, B, by dsimp [A]; positivity,
    by dsimp [B]; positivity [P.matrixBound_pos], ?_⟩
  intro s hs₁ b hb hs hbsmall F y k hk a d
  let F' (_ : Unit) := F
  have hnear : CoefficientRgFastPlateauUniformInputs X (fun _ : Unit => w) F' (t * s.val) := by
    refine ⟨mul_pos ht s.property, fun _ => Set.mem_singleton _, ?_, ?_, ?_, ?_⟩
    · intro i u q
      exact congrFun (kasteleynMovingFastFamilyOf_mu w W s b hb hs hbsmall u) q
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint w 0) = liquidRootPlus w
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint w 1) = liquidRootMinus w
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change t * s.val ≤ min (s.val / (16 * P.matrixBound)) (P.fixedChartRadius / 2)
      refine le_min ?_ ?_
      · rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) s.property.le
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) s.property.le).trans
          (mul_le_of_le_one_right (by positivity [hrad]) hs₁)
  let T := 2 * P.matrixBound / s.val
  have hT : 0 < T := div_pos (mul_pos (by norm_num) P.matrixBound_pos) s.property
  obtain ⟨hsmooth, hjets⟩ := hcut F' hT.le (fun _ => rfl) (fun _ => le_rfl)
  have hbound := hfast hnear (mul_pos hm s.property) hC (mul_pos hR (by positivity : 0 < T + 1))
    (fun i q hq hplus hminus => hgap s.val s.property hs₁ q
      (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hq) hplus hminus)
    hsmooth hjets () y k hk a d
  have hA : (1 + C) * (m * s.val)⁻¹ = A / s.val := by
    dsimp [A]
    field_simp
  have hone : (1 : ℝ) ≤ 1 / s.val :=
    (le_div_iff₀ s.property).mpr (by simpa only [one_mul] using hs₁)
  have hcutB : R * (T + 1) ≤ R * (2 * P.matrixBound + 1) / s.val := calc
    _ ≤ R * ((2 * P.matrixBound) / s.val + 1 / s.val) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hone) hR.le
    _ = _ := by rw [← add_div, mul_div_assoc]
  have hrecB : 4 * G * (1 + (m * s.val)⁻¹ * M) ≤ 4 * G * (1 + M / m) / s.val := calc
    _ = 4 * G * (1 + (M / m) / s.val) := by
      rw [show (m * s.val)⁻¹ * M = (M / m) / s.val by field_simp]
    _ ≤ 4 * G * (1 / s.val + (M / m) / s.val) :=
      mul_le_mul_of_nonneg_left (add_le_add hone le_rfl) (by positivity)
    _ = _ := by rw [← add_div, mul_div_assoc]
  have hB : 2 * max (R * (T + 1)) (4 * G * (1 + (m * s.val)⁻¹ * M)) ≤ B / s.val := by
    dsimp [B]
    rw [mul_div_assoc, ← max_div_div_right s.property.le]
    exact mul_le_mul_of_nonneg_left (max_le_max hcutB hrecB) (by norm_num)
  rw [hA] at hbound
  refine hbound.trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (div_nonneg (by positivity) hm.le) s.property.le)
  apply pow_le_pow_left₀ _ hB
  positivity

end TiltedIsing.Impl.RG
