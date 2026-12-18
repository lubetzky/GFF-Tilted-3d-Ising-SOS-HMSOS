-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyMoving
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import TiltedIsing.Impl.RG.FirstIntegrationFastFourierMoments
import TiltedIsing.Impl.RG.FirstIntegrationExternalSummation
import Mathlib.Tactic

/-! # Weighted mass for a moving family with common fast-symbol jets -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped ContDiff

private theorem movingFast_coordinateMoments (f : ℝ × ℝ → ℂ)
    (hs : ContDiff ℝ ∞ f)
    (hp : ∀ k (m n : ℤ), f (k + (2 * Real.pi * m, 2 * Real.pi * n)) = f k)
    (A B : ℝ) (hj : ∀ k ∈ momentumSquare, ∀ i j,
      ‖shellMultiPartial f (i,j) k‖ ≤ A * B ^ (i+j) * (Nat.factorial (i+j) : ℝ)^2)
    (x : HexCoord) (n : ℕ) :
    |(x.1 : ℝ)| ^ n * ‖normalizedFourierInverse f x‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2 ∧
    |(x.2 : ℝ)| ^ n * ‖normalizedFourierInverse f x‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2 := by
  have hx : ∀ k, f (k + (2 * Real.pi, 0)) = f k := by
    intro k
    simpa using hp k 1 0
  have hy : ∀ k, f (k + (0, 2 * Real.pi)) = f k := by
    intro k
    simpa using hp k 0 1
  constructor
  · apply firstIntegrationNormalizedInverse_moment_of_tower _ hs.continuous.continuousOn
      (fun r t z => infraredDirectionalJet (1,0) r f (t,z)) (fun _ _ => rfl) _ _ A B _ x n
    · intro r z _ t _
      have h := (infraredDirectionalJet_contDiffAt (1,0) r
        (hs.contDiffAt (x := (t,z)))).differentiableAt (by simp)
      exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    · intro r z _
      convert firstIntegrationDirectionalJet_periodic (2 * Real.pi, 0) hx
        (1,0) r (-Real.pi,z) using 2 <;> simp <;> ring
    · intro r z hz t ht
      simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
        shellPartialYIterate, Nat.add_zero] using hj (t,z) ⟨ht,hz⟩ r 0
  · have hswap : Continuous (fun q : ℝ × ℝ => f q.swap) :=
      hs.continuous.comp continuous_swap
    rw [← firstIntegration_normalizedInverse_swap f x]
    apply firstIntegrationNormalizedInverse_moment_of_tower _ hswap.continuousOn
      (fun r t z => infraredDirectionalJet (0,1) r f (z,t)) (fun _ _ => rfl) _ _ A B _
      (x.2,x.1) n
    · intro r z _ t _
      have h := (infraredDirectionalJet_contDiffAt (0,1) r
        (hs.contDiffAt (x := (z,t)))).differentiableAt (by simp)
      exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    · intro r z _
      convert firstIntegrationDirectionalJet_periodic (0, 2 * Real.pi) hy
        (0,1) r (z,-Real.pi) using 2 <;> simp <;> ring
    · intro r z hz t ht
      simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
        shellPartialXIterate, Nat.zero_add] using hj (z,t) ⟨hz,ht⟩ 0 r

private theorem movingFast_decay_of_coordinateMoments {g : HexCoord → ℂ}
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x : HexCoord)
    (hm : ∀ n : ℕ,
      |(x.1 : ℝ)| ^ n * ‖g x‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2 ∧
      |(x.2 : ℝ)| ^ n * ‖g x‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2) :
    ‖g x‖ ≤ 4 * A * Real.exp (-((Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * B)) *
      Real.sqrt (momentumNorm (x.1,x.2))) := by
  let t := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hmoment (n : ℕ) : |t| ^ n * ‖g x‖ ≤ A * B ^ n * (Nat.factorial n : ℝ)^2 := by
    rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
    · simpa only [t, max_eq_right h, abs_abs] using (hm n).2
    · simpa only [t, max_eq_left h, abs_abs] using (hm n).1
  have hdecay := firstIntegration_gevrey_decay_at (g x) t A B hA hB hmoment
  rw [abs_of_nonneg ht] at hdecay
  have hn : momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) ≤ Real.sqrt 2 * t := by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using
      momentumNorm_le_sqrt_two_mul_productNorm ((x.1 : ℝ),(x.2 : ℝ))
  have hs : Real.sqrt (momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) / (Real.sqrt 2 * B)) ≤
      Real.sqrt (t / B) := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * B) hB).mpr
    nlinarith [mul_le_mul_of_nonneg_right hn hB.le]
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * A)
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_div (momentumNorm_nonneg _)] at hs
  convert neg_le_neg (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.log 4 / 4))
    using 1 <;> ring

/-- Common Gevrey bounds on the actual moving fast symbols give the weighted
planar input used at the marked first integration (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingFastWeightedMass_of_coordinateJets {ι : Type*}
    (family : ι → DressedDispersionSourceFastFamily)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs : ∀ i z, ContDiff ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup (family i) z)))
    (hj : ∀ i z k, k ∈ momentumSquare → ∀ m n,
      ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup (family i) z)) (m,n) k‖ ≤
        A * B ^ (m+n) * (Nat.factorial (m+n) : ℝ)^2) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ i z,
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖dressedSourceFastSpatialMatrixElement (family i) z x‖) ∧
      firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family i) z) ≤ M := by
  let c := (Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * B)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C,hC,hbound⟩ := firstIntegrationExternalWeightedL1_le_of_decay c hc
  refine ⟨c/2, C*(4*A), by positivity, by positivity, ?_⟩
  intro i z
  let P := sourceFastSetup (family i) z
  let f := movingFastCovarianceSymbol P
  have hp (k : ℝ × ℝ) (m n : ℤ) : f (k + (2 * Real.pi * m, 2 * Real.pi * n)) = f k := by
    unfold f movingFastCovarianceSymbol
    rw [P.mu_periodic, physicalDispersionCutoff_periodic]
  have hdec (x : HexCoord) : ‖dressedSourceFastSpatialMatrixElement (family i) z x‖ ≤
      4 * A * Real.exp (-c * Real.sqrt (momentumNorm (x.1,x.2))) := by
    apply movingFast_decay_of_coordinateMoments hA hB x
    intro n
    rw [firstStepFamilyMoving_normalizedInverse]
    exact movingFast_coordinateMoments f (hs i z) hp A B (hj i z) x n
  have h := hbound 1 (4*A) (c/2) 0 (by norm_num) (by norm_num) (by positivity)
    (by simp) (dressedSourceFastSpatialMatrixElement (family i) z) (by simpa using hdec)
  simpa only [firstStepPlanarWeightedNorm, firstIntegrationExternalWeightedL1, pow_zero, mul_one] using h

end TiltedIsing.Impl.Transfer
