-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineMass
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import all TiltedIsing.Impl.Reference.GMT17NativeChartShellGram
import all TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShell
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
import Mathlib.Tactic

/-! # Line and Gram control of the signed folded defect -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace TensorProduct

/-- Use the same jet pairing constructor as the native cell, with a
supplied shell multiplier. -/
@[expose] noncomputable def printedFoldedPairing (G : Fin 2 → (ℝ × ℝ) → ℂ) :
    JetKernelOneStepPairingData chartCellFermi :=
  jetKernelOneStepShellPairingData chartCellFermi
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (G w)))

private theorem foldedJet_integrable (G : ℝ × ℝ → ℂ)
    (hG : Continuous G) (hGc : HasCompactSupport G)
    (l m : JetMultiIndex) (w : Fin 2) (x : Position) :
    Integrable (fun q : ℂ => jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
      (jetLegMultiplier (jetBlackLabel w) l (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel w) m (q.re, q.im) * jetShellInverseDensity 1 G q)) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hContinuous : Continuous (fun q : ℂ => G (e q)) := hG.comp e.continuous
  apply Continuous.integrable_of_hasCompactSupport
  · change Continuous (fun q : ℂ => jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
      (jetLegMultiplier (jetBlackLabel w) l (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel w) m (q.re, q.im) *
          ((1 : ℂ) * (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * G (e q))))
    simp only [jetShellPhase, jetLegMultiplier, jetMomentumCoordinate, Fin.prod_univ_two,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    fun_prop
  · refine (hGc.comp_homeomorph e).mono ?_
    intro q hq
    contrapose! hq
    have he : G (q.re, q.im) = 0 := Function.notMem_support.mp hq
    simp [jetShellInverseDensity, he]

/-- The derivative-labelled Fourier pairing uses the signed change of
the line at every original pair of occurrence sites. -/
theorem printedFoldedTaylorPair_eq_perturb
    (D : InfraredShellData) {k : ℕ} (hk : 1 ≤ k) (H : Hist k) (hz : ‖KernelChart.z H‖ ≤ 1 / 2) :
    let z := KernelChart.z H
    let E := printedFoldedPairing (printedFoldedLineDefect k z)
    let T (w : Fin 2) (q : ℝ × ℝ) :=
      let p := -chartCellMomentum q
      Complex.exp ((p.1 : ℂ) * Complex.I) / 2 * taylorLine k z (w == 0) p
    ((chartTwoStartUnitCandidate D).pair H).perturb E 1 = printedFoldedPairing T := by
  intro z E T
  let G := chartCellMultiplier k z
  have hG (w : Fin 2) : G w = fun q => chartOldUnitMultiplier k z w q * (1 + z) := by
    funext q
    change chartCellMultiplier k z w q = chartCellMultiplier k z w q * (1 + z)⁻¹ * (1 + z)
    rw [mul_assoc, inv_mul_cancel₀ (one_add_ne_zero_of_small hz), mul_one]
  have hE (w : Fin 2) : printedFoldedLineDefect k z w =
      fun q => ((radius k : ℂ) ^ 2) * (((radius k : ℂ) ^ 2)⁻¹ * printedFoldedLineDefect k z w q) := by
    funext q
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (innerDefect_radius_pos k).ne'))]
  have hGc (w : Fin 2) : Continuous (G w) ∧ HasCompactSupport (G w) := by
    rw [hG w]
    exact ⟨(chartOldUnitMultiplier_contDiff k (hz.trans_lt (by norm_num)) w).continuous.mul continuous_const,
      (chartOldUnitMultiplier_hasCompactSupport D hk z w).mul_right⟩
  obtain ⟨A, B, _, _, HE⟩ := printedFoldedLineDefect_rescaled_jets D
  have hEc (w : Fin 2) : Continuous (printedFoldedLineDefect k z w) ∧
      HasCompactSupport (printedFoldedLineDefect k z w) := by
    rw [hE w]
    exact ⟨continuous_const.mul (HE k hk z hz w).1.continuous,
      (printedFoldedLineDefect_normalized_hasCompactSupport D k z w).mul_left⟩
  change (printedFoldedPairing G).perturb E 1 = _
  apply pairing_ext
  funext l m
  simp only [E, JetKernelOneStepPairingData.perturb, printedFoldedPairing,
    jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
  split_ifs
  · rw [one_mul]
    unfold jetShellMultiplierJets
    rw [← integral_add (foldedJet_integrable _ (hGc _).1 (hGc _).2 _ _ _ _)
      (foldedJet_integrable _ (hEc _).1 (hEc _).2 _ _ _ _)]
    congr 1
    funext q
    simp only [jetShellInverseDensity]
    dsimp only [T, G]
    rw [← printedFoldedLineDefect_add k hk z _ (q.re, q.im)]
    ring
  · simp

/-- The Gram vectors come from the Fourier density of the given
folded line, with its own integral budget. -/
private theorem printedFoldedPairing_shellControl_of_integral
    (G : Fin 2 → (ℝ × ℝ) → ℂ) {M s κ c₁ b : ℝ}
    (hM : 1 ≤ M) (hs : 0 < s) (hκ : 0 ≤ κ) (hc₁ : 0 < c₁) (hb : 0 < b)
    (hG : ∀ w, Continuous (G w)) (hGc : ∀ w, HasCompactSupport (G w))
    (hSupport : ∀ w q, G w q ≠ 0 → momentumNorm q ≤ M * s)
    (hMass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ * (∫ q, ‖G w q‖) ≤ b * s)
    (hline : ∀ l m : JetLeg,
      let F (x : Position) := ‖(printedFoldedPairing G).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x
      Summable F ∧ (∑' x, F x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s) :
    Nonempty (JetKernelTreeShellControl (printedFoldedPairing G) κ s c₁ (b * M ^ 4)) := by
  let cΓ := b * M ^ 4
  let V := Function.support (G 0) ∪ Function.support (G 1)
  let μ := volume.restrict V
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hΓ : 0 < cΓ := mul_pos hb (pow_pos (zero_lt_one.trans_le hM) _)
  have hV : MeasurableSet V :=
    (isOpen_ne_fun (hG 0) continuous_const).measurableSet.union
      (isOpen_ne_fun (hG 1) continuous_const).measurableSet
  have hspec : ∀ᵐ u ∂μ, momentumNorm u ≤ M * s := by
    filter_upwards [ae_restrict_mem hV] with u hu
    rcases hu with h | h
    · exact hSupport 0 u h
    · exact hSupport 1 u h
  have hzero (w : Fin 2) (u : ℝ × ℝ) (hu : u ∉ V) : G w u = 0 := by
    by_contra hn
    fin_cases w
    · exact hu (Or.inl hn)
    · exact hu (Or.inr hn)
  have hint (w : Fin 2) : Integrable (adaptedShellGramSymbol G w) μ := by
    apply Integrable.restrict
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul (hG w)
    · exact (hGc w).mul_left
  have hmass (w : Fin 2) : (∫ q, ‖adaptedShellGramSymbol G w q‖ ∂μ) ≤ b * s := by
    rw [show (fun q => ‖adaptedShellGramSymbol G w q‖) = fun q => N * ‖G w q‖ by
      funext q
      simp [adaptedShellGramSymbol, N, Real.norm_eq_abs]]
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => by simp [hzero w q hq])]
    exact hMass w
  let hL (l : JetLeg) (x : Position) :=
    (chartFolded_density_memLp G l x μ (M * s) (hint _) hspec).1
  let hR (l : JetLeg) (x : Position) :=
    (chartFolded_density_memLp G l x μ (M * s) (hint _) hspec).2
  let L (t : JetLeg × Position) :=
    adaptedShellJetLeftColor t.1 ⊗ₜ[ℂ] (hL t.1 t.2).toLp _
  let R (t : JetLeg × Position) :=
    adaptedShellJetRightColor t.1 ⊗ₜ[ℂ] (hR t.1 t.2).toLp _
  have hcoeff (l : JetLeg) (x : Position) :
      ∀ᵐ q ∂μ, ‖adaptedShellJetLeftCoefficient l x q‖ ≤ (M * s) ^ l.2.order ∧
        ‖adaptedShellJetRightCoefficient l x q‖ ≤ (M * s) ^ l.2.order := by
    filter_upwards [hspec] with q hq
    simp only [adaptedShellJetLeftCoefficient, adaptedShellJetRightCoefficient,
      norm_mul, Complex.norm_conj, jetShellPhase_norm, one_mul]
    exact ⟨chartJetLegMultiplier_norm_le _ _ _ _ hq, chartJetLegMultiplier_norm_le _ _ _ _ hq⟩
  have hscalar (v : MeasureTheory.Lp ℂ 2 μ) (l : JetLeg)
      (hv : ‖v‖ ^ 2 ≤ ((M * s) ^ l.2.order) ^ 2 * (b * s)) :
      ‖v‖ ≤ Real.sqrt (cΓ * s) * s ^ l.2.order := by
    have horder : l.2.order ≤ 2 := l.2.property
    have hMpow : M ^ (2 * l.2.order) ≤ M ^ 4 := pow_le_pow_right₀ hM (by omega)
    have hpow : ‖v‖ ^ 2 ≤ (Real.sqrt (cΓ * s) * s ^ l.2.order) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine hv.trans ?_
      rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm l.2.order]
      change _ ≤ (b * M ^ 4 * s) * (s ^ l.2.order) ^ 2
      calc
        _ ≤ (M ^ 4 * (s ^ l.2.order) ^ 2) * (b * s) := by gcongr
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hpow
  let S : JetKernelTreeShellControl (printedFoldedPairing G) κ s c₁ cΓ := by
    refine {
      gramSpace := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] MeasureTheory.Lp ℂ 2 μ
      normedGroup := inferInstance
      innerSpace := inferInstance
      left := L
      right := R
      kappa_nonneg := hκ
      scale_pos := hs
      line_pos := hc₁
      gram_pos := hΓ
      gram := ?_
      left_bound := ?_
      right_bound := ?_
      line_summable := fun l m => (hline l m).1
      line_bound := fun l m => (hline l m).2 }
    · intro l m
      dsimp only [L, R]
      rw [TensorProduct.inner_tmul ℂ, adaptedShellJetColor_inner]
      by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
      · have he := jetLabel_even_eq_black l.1.1 h.1
        have ho := jetLabel_odd_eq_white m.1.1 h.2.1
        let w := infraredLabelFlavor l.1.1
        have hl : l.1 = (jetBlackLabel w, l.1.2) := Prod.ext he rfl
        have hm : m.1 = (jetWhiteLabel w, m.1.2) := Prod.ext (ho.trans (congrArg _ h.2.2.symm)) rfl
        change (if l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
          infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1 then
            jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (G v))
              l.1.2 m.1.2 w (l.2 - m.2) else 0) = _
        rw [ite_eq_left h, ite_eq_left h, one_mul]
        have hp := (chartFolded_density_inner G V w (hzero w) l.1.2 m.1.2 l.2 m.2
          (hL (jetBlackLabel w, l.1.2) l.2) (hR (jetWhiteLabel w, m.1.2) m.2)).symm
        rw [← hl, ← hm] at hp
        exact hp
      · simp [printedFoldedPairing, jetKernelOneStepShellPairingData,
          jetKernelOneStepShellPairing, h]
    · intro l
      dsimp only [L]
      rw [TensorProduct.norm_tmul]
      have hc : ‖adaptedShellJetLeftColor l.1‖ ≤ 1 := by
        unfold adaptedShellJetLeftColor
        split_ifs <;> simp [PiLp.norm_single]
      have h := adaptedShellJetLp_norm_sq_le (hint _) (hL l.1 l.2)
        ((hcoeff l.1 l.2).mono fun _ => And.left) (by positivity)
        (fun u => by rw [(infraredGramFactor_norms u).1, Real.sq_sqrt (norm_nonneg _)]) (hmass _) (by positivity)
      exact (mul_le_mul hc (hscalar _ _ h) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · intro l
      dsimp only [R]
      rw [TensorProduct.norm_tmul]
      have hc : ‖adaptedShellJetRightColor l.1‖ ≤ 1 := by
        unfold adaptedShellJetRightColor
        split_ifs <;> simp [PiLp.norm_single]
      have h := adaptedShellJetLp_norm_sq_le (hint _) (hR l.1 l.2)
        ((hcoeff l.1 l.2).mono fun _ => And.right) (by positivity)
        (fun u => by rw [(infraredGramFactor_norms u).2, Real.sq_sqrt (norm_nonneg _)]) (hmass _) (by positivity)
      exact (mul_le_mul hc (hscalar _ _ h) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  exact ⟨S⟩

/-- Both primitive constants of the positive-shell defect retain the
relative squared radius in cell coordinates. The residual determinant
can therefore retain the unchanged Gram vectors at a marked cofactor. -/
theorem printedFoldedLineDefect_shellControl (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap → ∀ k : ℕ, 1 ≤ k →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
        Nonempty (JetKernelTreeShellControl (printedFoldedPairing (printedFoldedLineDefect k z))
          κ (infraredScale D k) (radius k ^ 2 * c₁) (radius k ^ 2 * cΓ)) := by
  obtain ⟨cap, c₁, hcap, hc₁, Hline⟩ := printedFoldedLineDefect_weighted_rows D
  obtain ⟨A, B, hA, _, Hjets⟩ := printedFoldedLineDefect_rescaled_jets D
  let R := chartInnerLineRadius D
  let M := Real.sqrt 2 * R
  let C := 1 + ((2 * Real.pi) ^ 2)⁻¹ * (A * (volume (Metric.closedBall (0 : (ℝ × ℝ)) R)).toReal)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (by norm_num : (1 : ℝ) ≤ Real.sqrt 2) (le_max_left _ _)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨cap, c₁, C * M ^ 4, hcap, hc₁, by positivity, ?_⟩
  intro κ hκ hκcap k hk z hz
  let r := radius k
  let s := infraredScale D k
  let G := printedFoldedLineDefect k z
  let F (w : Fin 2) (q : (ℝ × ℝ)) := ((r : ℂ) ^ 2)⁻¹ * G w q
  have hr : 0 < r := innerDefect_radius_pos k
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he (w : Fin 2) : G w = fun q => (r : ℂ)^2 * F w q := by
    funext q
    dsimp only [F]
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))]
  have hF (w : Fin 2) : ContDiff ℝ ∞ (F w) := (Hjets k hk z hz w).1
  have hG (w : Fin 2) : Continuous (G w) := by
    rw [he w]
    exact continuous_const.mul (hF w).continuous
  have hGc (w : Fin 2) : HasCompactSupport (G w) := by
    rw [he w]
    exact (printedFoldedLineDefect_normalized_hasCompactSupport D k z w).mul_left
  have hSupport (w : Fin 2) (q : (ℝ × ℝ)) (hq : G w q ≠ 0) :
      momentumNorm q ≤ M * s := by
    have hqF : F w q ≠ 0 := by
      rw [he w] at hq
      exact right_ne_zero_of_mul hq
    have h := printedFoldedLineDefect_rescaled_support D k z w
      (show s⁻¹ • q ∈ Function.support (shellRescaledMultiplier (F w) s) from by
        change (s : ℂ) * F w (s • (s⁻¹ • q)) ≠ 0
        rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
        exact mul_ne_zero hs' hqF)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul, div_le_iff₀ hs] at h
    exact (momentumNorm_le_sqrt_two_mul_productNorm q).trans
      ((mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by unfold M; ring))
  have hMass (w : Fin 2) : (∫ q, ‖F w q‖) ≤
      (A * (volume (Metric.closedBall (0 : (ℝ × ℝ)) R)).toReal) * s := by
    rw [shellRescaledMultiplier_integral_norm (F w) s hs]
    have h := infraredDirectionalJet_integral_le (shellRescaledMultiplier_contDiff (hF w) s)
      (1, 0) 0 (isCompact_closedBall (0 : (ℝ × ℝ)) R)
      (printedFoldedLineDefect_rescaled_support D k z w) A hA.le
      (fun q => by simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
        shellPartialYIterate] using (Hjets k hk z hz w).2 q 0 0)
    rw [mul_comm _ s]
    exact mul_le_mul_of_nonneg_left h hs.le
  have hCoeff (w : Fin 2) : ((2 * Real.pi) ^ 2)⁻¹ * (∫ q, ‖G w q‖) ≤ (r ^ 2 * C) * s := by
    rw [he w]
    simp_rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, integral_const_mul]
    calc
      _ ≤ ((2 * Real.pi) ^ 2)⁻¹ *
          (r ^ 2 * ((A * (volume (Metric.closedBall (0 : (ℝ × ℝ)) R)).toReal) * s)) := by
        gcongr
        exact hMass w
      _ ≤ _ := by
        unfold C
        nlinarith only [show 0 ≤ r ^ 2 * s by positivity]
  have hline (l m : JetLeg) :
      let U (x : Position) := ‖(printedFoldedPairing G).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x
      Summable U ∧ (∑' x, U x) ≤ (r ^ 2 * c₁) * s ^ (l.2.order + m.2.order) / s := by
    intro U
    let w := infraredLabelFlavor l.1
    by_cases h : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧ w = infraredLabelFlavor m.1
    · simpa only [U, G, printedFoldedPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, w, h, true_and, ite_true, sub_zero] using
        Hline κ hκ hκcap k hk z hz w l.2 m.2
    · have hzero : U = 0 := by
        funext x
        simp [U, printedFoldedPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, w, h]
      rw [hzero]
      simp only [Pi.zero_apply, tsum_zero]
      exact ⟨summable_zero, by positivity⟩
  have H := printedFoldedPairing_shellControl_of_integral G hM hs hκ
    (mul_pos (sq_pos_of_pos hr) hc₁) (mul_pos (sq_pos_of_pos hr) hC) hG hGc hSupport hCoeff hline
  rw [mul_assoc] at H
  exact H

end TiltedIsing.Impl.Reference.GMT17Printed
