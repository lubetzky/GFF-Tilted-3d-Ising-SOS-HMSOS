-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledExteriorBudget
public import TiltedIsing.Impl.RG.CoefficientRgSampledFiniteReadoutContinuity
public import TiltedIsing.Impl.RG.CoefficientRgSampledPrefixReadout
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedShellContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledShellPairingContinuity
import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterCausalShell
import Mathlib.Tactic

/-! # Joint causal readouts on the outer chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

/-- At a small common outer cutoff the quadratic Taylor remainder cannot
cancel the kinetic denominator on a causal shell's closed annulus. The
cumulative normalization is controlled in the same outer-chart units
(Lemma 5.20 [`lem:running-curvature`]). -/
theorem hmsosI103SampledCausalDenominator_ne_of_quadraticBound
    (D : AdaptedInfraredCutoffData) (z Z : ℕ → ℝ)
    (hZ₀ : Z 0 = 1) (hStep : ∀ k, Z (k + 1) = Z k * (1 + z (k + 1)))
    {G : ℝ} (hG : 0 ≤ G) (hCap : G * D.shell.dStar.val ≤ 1 / 8)
    (hTaylor : ∀ k w q, q ∈ adaptedInfraredMomentumAnnulus D k →
      ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
        G * infraredScale D.shell k ^ 2)
    (k : ℕ) (hz : ∀ l ≤ k, |z l| ≤ 1 / 4) (w : Fin 2) (q : ℝ × ℝ)
    (hq : q ∈ adaptedInfraredMomentumAnnulus D k) :
    (1 + (z k : ℂ) * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q +
      (localDispersion D.shell w q - linearDispersion D.shell w q) / (Z (k - 1) : ℂ) ≠ 0 := by
  let s := infraredScale D.shell k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨hμ, hUpper⟩ := coefficientRgCausalShell_curvatureFactor_le_geometric D.shell z Z hZ₀ hStep k hz
  have hZpos : 0 < Z (k - 1) := by
    rcases div_pos_iff.mp hμ with h | h
    · exact h.2
    · exact (hs.not_gt h.1).elim
  have hμCap : s / Z (k - 1) ≤ D.shell.dStar.val := hUpper.trans
    (mul_le_of_le_one_right D.shell.dStar.property.le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hCurv : ‖(localDispersion D.shell w q - linearDispersion D.shell w q) / (Z (k - 1) : ℂ)‖ ≤ s / 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
    calc
      _ ≤ (G * s ^ 2) / Z (k - 1) := div_le_div_of_nonneg_right (hTaylor k w q hq) hZpos.le
      _ = (G * (s / Z (k - 1))) * s := by ring
      _ ≤ (1 / 8) * s := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hμCap hG).trans hCap) hs.le
      _ = s / 8 := by ring
  let v := (z k : ℂ) * (adaptedInfraredCutoff D k q : ℂ)
  have hχ : 0 ≤ adaptedInfraredCutoff D k q ∧ adaptedInfraredCutoff D k q ≤ 1 :=
    infraredCutoff_value_bounds D.shell _
  have hv : ‖v‖ ≤ 1 / 4 := by
    dsimp only [v]
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hχ.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχ.2).trans (hz k le_rfl)
  have hKinetic : (3 / 4) * (s / 2) ≤ ‖(1 + v) * linearDispersion D.shell w q‖ := by
    rw [norm_mul, adaptedLinearDispersion_norm]
    exact mul_le_mul ((by linarith : (3 / 4 : ℝ) ≤ 1 - ‖v‖).trans norm_one_add_ge) hq.1
      (by positivity) (norm_nonneg _)
  intro hZero
  change (1 + v) * linearDispersion D.shell w q +
    (localDispersion D.shell w q - linearDispersion D.shell w q) / (Z (k - 1) : ℂ) = 0 at hZero
  rw [eq_neg_of_add_eq_zero_left hZero, norm_neg] at hKinetic
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- The physical shell, the signed initial input and the common calculus
supply continuity of the actual causal forcing (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). The degree reserve is spent at half the calculus's
field-degree weight. The input bound at its full weight comes from the
sampled recursion and its initial trim on this same chart. -/
theorem hmsosI103SampledCausalReadouts_continuous_of_chart
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (D : X → AdaptedInfraredCutoffData) (U : ∀ x, JetKernel (D x).shell.p)
    (H : X → SourceCriticalHistory) (s : {x : ℝ // 0 < x})
    (C : JetFlowConstants) (hCalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    {ε δ B I : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀) (hI : 0 ≤ I)
    (hScale : ∀ x, (D x).shell.dStar = s)
    (hInv : Continuous fun x => jetAdaptedMomentumInverse (D x))
    (hInvBound : ∀ x, ‖jetAdaptedMomentumInverse (D x)‖ ≤ I)
    (hp : ∀ w, Continuous fun x => (D x).shell.p w)
    (hA : Continuous fun p : X × (ℝ × ℝ) => (D p.1).A p.2)
    (hχ : Continuous fun p : X × (ℝ × ℝ) => (D p.1).shell.chi p.2)
    (hL : ∀ w, Continuous fun p : X × (ℝ × ℝ) => linearDispersion (D p.1).shell w p.2)
    (hD : ∀ w, Continuous fun p : X × (ℝ × ℝ) => localDispersion (D p.1).shell w p.2)
    (hCoeff : ∀ n a q, Continuous fun x => (U x).value n a q)
    (hNorm : ∀ x, (U x).normAt C.κ C.ρ s.val ≤ ENNReal.ofReal B)
    (hTrim : ∀ x, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U x) (D x).shell 0).normAt
      C.κ C.ρ (infraredScale (D x).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ))
    (hq : ∀ k, Continuous fun x => (H x).q k)
    (hl : ∀ k, Continuous fun x => (H x).lambda k) :
    let R x := criticalCausalNormalization (criticalCanonicalNormalizationJet (D x) (H x).lambda)
    let ζ x k := 1 + ((R x).z (k + 1) : ℂ)
    let P x := criticalOuterHistory (sourceCriticalPrescribedHistory (H x) (ζ x))
    let g x := criticalCausalShells (criticalHalfCutoff (D x))
      (criticalMatchingShell (criticalHalfCutoff (D x)) (adaptedInfraredCutoff (D x) 0) false)
      (R x).z (R x).Z false
    (∀ k, Continuous fun x => (R x).z k) → (∀ k, Continuous fun x => (R x).Z k) →
    (∀ x k, ‖ζ x k - 1‖ ≤ ε) → (∀ x k, ((P x).localCoefficients k).magnitude ≤ ε) →
    (∀ x k, SourceRGShellBounds (D x) k C.κ C.c₁ C.cΓ (g x k)) →
    (∀ x k w q, q ∈ adaptedInfraredMomentumAnnulus (D x) k →
      (1 + ((R x).z k : ℂ) * (adaptedInfraredCutoff (D x) k q : ℂ)) *
        linearDispersion (D x).shell w q +
        (localDispersion (D x).shell w q - linearDispersion (D x).shell w q) /
          ((R x).Z (k - 1) : ℂ) ≠ 0) →
    ∀ j, Continuous fun x => sourceCriticalForcingCoordinate
      (jetFlowLocalEncode (sourceSampledCausalCriticalBeta (D x) (U x) (H x) j)) := by
  intro R ζ P g hz hZ hRatio hLocal hShell hDen j
  let _ : JetSamplingKernel := lastMode_commonF54SamplingKernel
  have hε96 := hε.trans (C.epsilon_le.trans (min_le_left _ _))
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hScale' : Continuous (fun x => (D x).shell.dStar.val) := by
    simp only [hScale]; exact continuous_const
  have hZpos (x : X) (k : ℕ) : 0 < (R x).Z k := by
    induction k with
    | zero => rw [(R x).Z_zero]; exact one_pos
    | succ k ih =>
      rw [(R x).step k |>.2]
      have h := hRatio x k
      change ‖1 + ((R x).z (k + 1) : ℂ) - 1‖ ≤ ε at h
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at h
      exact mul_pos ih (by linarith [(abs_le.mp h).1])
  have hζ (x : X) (k : ℕ) : ζ x k ≠ 0 := by
    intro h
    have he := (hRatio x k).trans hε96
    norm_num [h] at he
  have hPair (k : ℕ) (l m : JetLeg × (ℤ × ℤ)) :
      Continuous fun x => (sourceRGShellPairing (D x) (g x k)).value l m := by
    apply coefficientRgSampledShellPairing_continuous_of_compactSupport D (fun x => g x k)
      (fun w => coefficientRgSampledCausalShell_continuous_of_chart D
        (fun x => (R x).z) (fun x => (R x).Z) k w (fun x => (R x).z_zero)
        (fun x => (R x).Z_zero) (hz k) (hZ (k - 1)) (fun x => (hZpos x _).ne')
        hScale' hA hχ (hL w) (hD w) (fun x q hq => hDen x k w q hq)) (I * (2 * s.val)) _ l m
    intro x w q hOut
    by_contra hn
    apply hOut
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (jetShell_adaptedAnnulus_le_lowRadius (D x) (h := k) le_rfl q ((hShell x k).1.1 w hn)).trans
    have hs₀ : 0 ≤ infraredScale (D x).shell k :=
      div_nonneg (D x).shell.dStar.property.le (by positivity)
    exact mul_le_mul (hInvBound x) (mul_le_mul_of_nonneg_left
      ((infraredScale_le_dStar _ _).trans_eq (congrArg Subtype.val (hScale x))) (by norm_num))
      (mul_nonneg (by norm_num) hs₀) hI
  let ρ := C.ρ / 2
  have hρ' : 0 < ρ := half_pos hρ
  have hWeight (x : X) : (U x).normAt C.κ ρ s.val ≤ (U x).normAt C.κ C.ρ s.val := by
    unfold JetKernel.normAt
    apply ENNReal.tsum_le_tsum
    intro n
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ'.le (by dsimp [ρ]; linarith) _)
      (Real.rpow_nonneg s.property.le _)
  have hInput (k : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ (C.c₁ / C.cΓ) * b ≤ 1 ∧ ∀ x,
      (sourceRGSampledSourceFreeInput (D x) (g x) (P x) (U x) k).normAt
        C.κ (2 * ρ) (s.val / (2 : ℝ) ^ k) ≤ ENNReal.ofReal b := by
    by_cases he : Nonempty X
    · obtain ⟨x₀⟩ := he
      have hBudget (x : X) := hmsosI103SampledExteriorBudget_of_initialTrim C hCalc
        (D x) (g x) (P x) (U x) hδ hδε hε (hShell x) (hRatio x) (hLocal x)
        (by simpa only [JetKernel.FiniteAt, infraredScale, hScale x, pow_zero, div_one] using
          (hNorm x).trans_lt ENNReal.ofReal_lt_top) (hTrim x)
      refine ⟨C.inputRadius, (hBudget x₀).1, (hBudget x₀).2.1, fun x => ?_⟩
      have h2ρ : 2 * ρ = C.ρ := by dsimp [ρ]; ring
      simpa only [infraredScale, hScale x, h2ρ] using (hBudget x).2.2.2 k
    · exact ⟨0, le_rfl, by simp, fun x => (he ⟨x⟩).elim⟩
  have hν (k : ℕ) (w : Fin 2) : Continuous fun x => ((P x).localCoefficients k).nu w :=
    ((continuous_apply w).comp (hq k).fst).div_const 2
  have hv (k : ℕ) (w i : Fin 2) : Continuous fun x => ((P x).localCoefficients k).slope w i :=
    (continuous_apply (w, i)).comp (hq k).snd
  have hQuartic (k : ℕ) : Continuous fun x => ((P x).localCoefficients k).quartic :=
    Complex.continuous_ofReal.comp (hl k)
  have hRatioCont (k : ℕ) : Continuous fun x => (P x).normalization k :=
    continuous_const.add (Complex.continuous_ofReal.comp (hz (k + 1)))
  have hGram : 4 * Real.sqrt C.cΓ / ρ ≤ 0.18 := by
    calc
      _ = 2 * (4 * (Real.sqrt C.cΓ / C.ρ)) := by dsimp [ρ]; ring
      _ ≤ 0.18 := by linarith [C.gram_reserve]
  have hRead := (coefficientRgSampledIntegratedKernel_continuous_of_prefixBounds D g P U s
    hScale hInv hp hν hv hQuartic hRatioCont hCoeff C.κ_pos hρ' C.c₁_pos.le C.cΓ_pos hε96 hGram
    hRatio hPair (fun k x => (hShell x k).1.2) ⟨B, fun x => (hWeight x).trans (hNorm x)⟩
    hInput (j + 1)).2
  have hHalf (x : X) (k : ℕ) : infraredScale (criticalHalfCutoff (D x)).shell k =
      s.val / (2 : ℝ) ^ (k + 1) := by
    rw [criticalHalfCutoff_scale, infraredScale, hScale x]
  exact coefficientRgSampledForcing_continuous_of_integratedReadout D U H j (hq j) (hl j)
    (fun w e => (hL w).comp (continuous_id.prodMk continuous_const)) (hz (j + 1)) (fun x => hζ x j)
    (hRead _ (by simp only [hHalf]; exact continuous_const) (fun x => by rw [hHalf]; positivity [s.property]))

end TiltedIsing.Impl.Transfer
