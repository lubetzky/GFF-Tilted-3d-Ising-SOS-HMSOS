-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledJets
public import TiltedIsing.Impl.RG.MovingCutoffFirstStepEnvelope

import Mathlib.Tactic

/-! # Fast row reserves tracking the cutoff scale -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff BigOperators

private theorem movingFastCovariance_periodic (P : PhysicalDispersionSetup) (m n : ℤ)
    (k : ℝ × ℝ) :
    movingFastCovarianceSymbol P (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) =
      movingFastCovarianceSymbol P k := by
  unfold movingFastCovarianceSymbol
  rw [P.mu_periodic, physicalDispersionCutoff_periodic]

/-- Optimize the two coordinate moments with the displayed Gevrey radius. -/
theorem movingFastCovariance_decay_of_coordinateJets
    (F : DressedDispersionSourceFastFamily) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hjet : ∀ y k, k ∈ physicalMomentumFundamentalSquare → ∀ a b,
      ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k‖ ≤
        A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :
    ∀ y x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤
      4 * A * Real.exp (-((Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * B)) *
        Real.sqrt (momentumNorm (x.1, x.2))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsm, _⟩ := F.movingFastCovariance_initialScaleConclusion
  intro y
  let f := movingFastCovarianceSymbol (sourceFastSetup F y)
  have hcont : ContDiff ℝ ∞ f := hsm y
  have hx (x : ℤ × ℤ) (r : ℕ) : |(x.1 : ℝ)| ^ r *
      ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤ A * B ^ r * (Nat.factorial r : ℝ) ^ 2 := by
    rw [firstStepFamilyMoving_normalizedInverse]
    apply firstIntegrationNormalizedInverse_moment_of_tower f hcont.continuous.continuousOn
      (fun n t z => infraredDirectionalJet (1, 0) n f (t, z)) (fun _ _ => rfl) _ _ A B _ x r
    · intro n z _ t _
      have hF := (infraredDirectionalJet_contDiffAt (1, 0) n
        (hcont.contDiffAt (x := (t, z)))).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    · intro n z _
      have hper : ∀ q, f (q + (2 * Real.pi, 0)) = f q := by
        simpa [f] using movingFastCovariance_periodic (sourceFastSetup F y) 1 0
      have ht := firstIntegrationDirectionalJet_periodic _ hper (1, 0) n (-Real.pi, z)
      rw [show (-Real.pi, z) + (2 * Real.pi, 0) = (Real.pi, z) by ext <;> (simp <;> ring)] at ht
      exact ht
    · intro n z hz t ht
      simpa only [f, infraredDirectionalJet_eq_partialX, shellMultiPartial,
        shellPartialYIterate, Nat.add_zero] using hjet y (t, z) ⟨ht, hz⟩ n 0
  have hy (x : ℤ × ℤ) (r : ℕ) : |(x.2 : ℝ)| ^ r *
      ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤ A * B ^ r * (Nat.factorial r : ℝ) ^ 2 := by
    rw [firstStepFamilyMoving_normalizedInverse, ← firstIntegration_normalizedInverse_swap f x]
    apply firstIntegrationNormalizedInverse_moment_of_tower (fun q => f q.swap)
      (hcont.continuous.comp continuous_swap).continuousOn
      (fun n t z => infraredDirectionalJet (0, 1) n f (z, t))
      (fun _ _ => rfl) _ _ A B _ (x.2, x.1) r
    · intro n z _ t _
      have hF := (infraredDirectionalJet_contDiffAt (0, 1) n
        (hcont.contDiffAt (x := (z, t)))).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    · intro n z _
      have hper : ∀ q, f (q + (0, 2 * Real.pi)) = f q := by
        simpa [f] using movingFastCovariance_periodic (sourceFastSetup F y) 0 1
      have ht := firstIntegrationDirectionalJet_periodic _ hper (0, 1) n (z, -Real.pi)
      rw [show (z, -Real.pi) + (0, 2 * Real.pi) = (z, Real.pi) by ext <;> (simp <;> ring)] at ht
      exact ht
    · intro n z hz t ht
      simpa only [f, infraredDirectionalJet_eq_partialY, shellMultiPartial,
        shellPartialXIterate, Nat.zero_add] using hjet y (z, t) ⟨hz, ht⟩ 0 n
  have hlog : 0 < Real.log 4/4 := by positivity
  intro x
  let t := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hm (n : ℕ) : |t|^n*‖dressedSourceFastSpatialMatrixElement F y x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2 := by
    rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
    · simpa only [t,max_eq_right h,abs_abs] using hy x n
    · simpa only [t,max_eq_left h,abs_abs] using hx x n
  have hb := firstIntegration_gevrey_decay_at (dressedSourceFastSpatialMatrixElement F y x) t A B hA hB hm
  rw [abs_of_nonneg ht] at hb
  have hn : momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) ≤ Real.sqrt 2*t := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using
      momentumNorm_le_sqrt_two_mul_productNorm ((x.1 : ℝ),(x.2 : ℝ))
  have hs : Real.sqrt (momentumNorm ((x.1 : ℝ),(x.2 : ℝ))/(Real.sqrt 2*B)) ≤ Real.sqrt (t/B) := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt 2*B) hB).mpr
    nlinarith [mul_le_mul_of_nonneg_right hn hB.le]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*A)
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_div (momentumNorm_nonneg _)] at hs
  convert neg_le_neg (mul_le_mul_of_nonneg_left hs hlog.le) using 1 <;> ring

/-- From a given stretched-exponential decay rate, retain half of that
rate in a common summable row for the fast covariance and the three
restricted neighboring entries (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem coefficientRgMovingFastRows_of_decay
    {ι : Type*} (F : ι → DressedDispersionSourceFastFamily)
    {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hdecay : ∀ i y (x : ℤ × ℤ), ‖dressedSourceFastSpatialMatrixElement (F i) y x‖ ≤
      4 * A * Real.exp (-b * Real.sqrt (momentumNorm (x.1, x.2)))) :
    ∃ (G : ℝ) (k : ℤ × ℤ → ℝ), 0 < G ∧
      (∀ x, 0 ≤ k x) ∧
      Summable (fun x => firstIntegrationTreeSpatialWeight (b / 2) x * k x) ∧
      (∑' x, firstIntegrationTreeSpatialWeight (b / 2) x * k x) ≤ G ∧
      ∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, ‖dressedSourceFastSpatialMatrixElement (F i) y x‖ ≤ k x) ∧
        (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
          ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement (F i) y
            (fatPatternSymbolNeighbor x r)‖ ≤ k x) := by
  let C := 4 * A
  have hC : 0 < C := by dsimp [C]; positivity
  let f : ℤ × ℤ → ℂ := fun x =>
    (C * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2))) : ℝ)
  have hf (x : ℤ × ℤ) : ‖f x‖ =
      C * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2))) := by
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨K,hK,hbound⟩ := firstIntegrationExternalWeightedL1_le_of_decay b hb
  have hs : Summable (fun x => firstIntegrationSpatialWeight (b/2) x * ‖f x‖) := by
    apply (hbound 1 C (b/2) 0 (by norm_num) (by norm_num) hC.le
      (by simp) f ?_).1
    intro x
    simp [hf]
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have ho (r : Fin 3) (x : ℤ × ℤ) : fatPatternSymbolNeighbor x r = x + o r := by
    fin_cases r <;> simp [o, fatPatternSymbolNeighbor]
  let k : ℤ × ℤ → ℝ := fun x => ∑ r : Fin 3, ‖f (fatPatternSymbolNeighbor x r)‖
  have hk (x) : 0 ≤ k x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hshift (r : Fin 3) : Summable (fun x =>
      firstIntegrationSpatialWeight (b/2) x * ‖f (fatPatternSymbolNeighbor x r)‖) := by
    simp_rw [ho]
    exact firstIntegration_weightedSummable_shift (by positivity) hs (o r)
  have hsum : Summable (fun x => firstIntegrationSpatialWeight (b/2) x * k x) := by
    simpa only [k, Fin.sum_univ_three, mul_add] using
      ((hshift 0).add (hshift 1)).add (hshift 2)
  have htree : Summable (fun x => firstIntegrationTreeSpatialWeight (b/2) x * k x) := by
    apply (hsum.mul_left (Real.exp (b/2))).of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (hk x))
    intro x
    exact (mul_le_mul_of_nonneg_right
      (firstIntegrationTreeSpatialWeight_le (b/2) (by positivity) x) (hk x)).trans_eq
        (mul_assoc _ _ _)
  let G := (∑' x, firstIntegrationTreeSpatialWeight (b/2) x * k x) + 1
  have hmass : 0 ≤ ∑' x, firstIntegrationTreeSpatialWeight (b/2) x * k x :=
    tsum_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hk x)
  refine ⟨G,k,by dsimp [G]; linarith,hk,htree,
    by dsimp [G]; linarith,?_⟩
  intro i y
  have hdom (x) : ‖dressedSourceFastSpatialMatrixElement (F i) y x‖ ≤ ‖f x‖ := by
    rw [hf]
    exact hdecay i y x
  refine ⟨?_,?_⟩
  · intro x
    apply (hdom x).trans
    have hh := Finset.single_le_sum (fun (r : Fin 3) _ =>
      norm_nonneg (f (fatPatternSymbolNeighbor x r))) (Finset.mem_univ (0 : Fin 3))
    simpa [k,fatPatternSymbolNeighbor] using hh
  · intro J c hc x
    calc
      _ ≤ ∑ r ∈ J, ‖c r * dressedSourceFastSpatialMatrixElement (F i) y
          (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ J, ‖f (fatPatternSymbolNeighbor x r)‖ := by
        apply Finset.sum_le_sum
        intro r hr
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc r hr)).trans (hdom _)
      _ ≤ k x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun _ _ _ => norm_nonneg _)


/-- The row exponent is proportional to the square root of the physical
outer cutoff. The proportionality constant precedes the cutoff and
chart point, and the row budget can depend on the fixed cutoff
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem coefficientRgKasteleynMovingFast_scaledRows
    (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w)) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (s : {u : ℝ // 0 < u}), s.val ≤ 1 →
      ∀ b : ℝ, ∀ hb : 0 < b,
      ∀ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∀ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
        let F := kasteleynMovingFastFamilyOf w W s b hb hs hbs
        ∃ (G : ℝ) (k : ℤ × ℤ → ℝ), 0 < G ∧
          (∀ x, 0 ≤ k x) ∧
          Summable (fun x => firstIntegrationTreeSpatialWeight (a * Real.sqrt s.val) x * k x) ∧
          (∑' x, firstIntegrationTreeSpatialWeight (a * Real.sqrt s.val) x * k x) ≤ G ∧
          ∀ y : DressedSourceParameter s.val b,
            (∀ x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤ k x) ∧
            (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
              ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement F y
                (fatPatternSymbolNeighbor x r)‖ ≤ k x) := by
  obtain ⟨A, B, hA, hB, hjets⟩ := coefficientRgKasteleynMovingFast_scaledJets w W
  let a := ((Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * B)) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, ha, ?_⟩
  intro s hs₁ b hb hs hbs F
  let v := 2 * (a * Real.sqrt s.val)
  have hv : 0 < v := mul_pos (by norm_num) (mul_pos ha (Real.sqrt_pos.mpr s.property))
  have hv_eq : (Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * (B / s.val)) = v := by
    rw [← mul_div_assoc, Real.sqrt_div (by positivity)]
    dsimp [v, a]
    have hsqrt : Real.sqrt s.val ≠ 0 := (Real.sqrt_pos.mpr s.property).ne'
    have hB' : Real.sqrt (Real.sqrt 2 * B) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  have h := movingFastCovariance_decay_of_coordinateJets F
    (div_pos hA s.property) (div_pos hB s.property) (hjets s hs₁ b hb hs hbs)
  rw [hv_eq] at h
  obtain ⟨G, k, hG, hnn, hsum, hmass, hrow⟩ :=
    coefficientRgMovingFastRows_of_decay (fun _ : Unit => F) (div_pos hA s.property) hv
      (fun _ => h)
  have he : v / 2 = a * Real.sqrt s.val := by dsimp [v]; ring
  rw [he] at hsum hmass
  exact ⟨G, k, hG, hnn, hsum, hmass, hrow ()⟩

end TiltedIsing.Impl.RG
