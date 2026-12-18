-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformBareSymbolClearance
public import TiltedIsing.Impl.RG.FirstParametersCutoff
public import TiltedIsing.Impl.RG.FirstIntegrationFastFourierMoments
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
import Mathlib.Tactic

/-! # Common Fourier decay of the static first-integration covariance

Theorem 5.13 [`thm:bulk-first-step`]. The translated cutoff bumps and the reciprocal Kasteleyn
symbol admit the same derivative bounds over the entire compact weight class.
-/

public section

open Filter
open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG.Weak51

private theorem staticBump_jets (d : ℝ) (hd : 0 < d) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ r n k,
      ‖iteratedFDeriv ℝ n (firstParametersBump d r) k‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A, R, hA, hR, hjet⟩ := firstParametersBump_gevrey d hd 0
  refine ⟨A, R * d⁻¹, hA, by positivity, fun r n k => ?_⟩
  have htranslate : firstParametersBump d r =
      fun q => firstParametersBump d 0 (q + -r) := by
    funext q
    simp [firstParametersBump, sub_eq_add_neg]
  rw [htranslate, iteratedFDeriv_comp_add_right]
  exact (hjet n (k + -r)).trans_eq (by rw [mul_pow]; ring)

private theorem staticNumerator_jets (d : ℝ) (hd : 0 < d) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ w (hsmall : d ≤ liquidRootAngle₁ w / 4), ∀ n k,
        ‖iteratedFDeriv ℝ n
          (fun q => ((1 - (firstParametersCutoff w d hd hsmall).chi q : ℝ) : ℂ)) k‖ ≤
            A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A,B,hA,hB,hjet⟩ := staticBump_jets d hd
  refine ⟨1 + 2*A, B, by positivity, hB, ?_⟩
  intro w hsmall n k
  let D := firstParametersCutoff w d hd hsmall
  have hχ : ‖iteratedFDeriv ℝ n D.chi k‖ ≤
      (2*A) * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
    change ‖iteratedFDeriv ℝ n (firstParametersBump d (liquidRootPlus w) +
      firstParametersBump d (liquidRootMinus w)) k‖ ≤ _
    rw [iteratedFDeriv_add_apply ((firstParametersBump_contDiff _ _).of_le hn).contDiffAt
      ((firstParametersBump_contDiff _ _).of_le hn).contDiffAt]
    exact (norm_add_le _ _).trans ((add_le_add (hjet _ n k) (hjet _ n k)).trans_eq (by ring))
  have hreal : ‖iteratedFDeriv ℝ n (fun q => 1 - D.chi q) k‖ ≤
      (1 + 2*A) * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    cases n with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        one_pow, mul_one] at hχ ⊢
      exact (norm_sub_le _ _).trans (by simpa using add_le_add_left hχ 1)
    | succ n =>
      have hn : ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by
        exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)
      rw [show (fun q => 1 - D.chi q) = (fun _ => (1 : ℝ)) - D.chi from rfl,
        iteratedFDeriv_sub_apply (contDiff_const.contDiffAt.of_le hn)
          (D.chi_smooth.contDiffAt.of_le hn)]
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub, norm_neg]
      exact hχ.trans (by gcongr; linarith)
  change ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ fun q => 1 - D.chi q) k‖ ≤ _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
    ((contDiff_const.sub D.chi_smooth).contDiffAt.of_le (by simp)) le_rfl]
  apply (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
  simpa only [Complex.ofRealCLM_norm, one_mul] using hreal

/-- One pair of Gevrey constants bounds the fixed fast multipliers
for all liquid weights in the compact set at the common radius. -/
theorem staticFirstStepFastMultiplier_uniformJets
    (W : CoefficientRgCompactLiquidWeightSet) (d : ℝ) (hd : 0 < d) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ w ∈ W.weights,
      ∀ (hsmall : d ≤ liquidRootAngle₁ w / 4) k, k ∈ momentumSquare → ∀ a b,
        ‖shellMultiPartial (firstIntegrationFastMultiplier (firstParametersCutoff w d hd hsmall))
          (a,b) k‖ ≤ A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ) ^ 2 := by
  obtain ⟨A,B,hA,hB,hnb⟩ := staticNumerator_jets d hd
  obtain ⟨C,R,hC,hR,hμb⟩ := kasteleynSymbol_gevrey_uniform
  obtain ⟨δ,hδ,hlower⟩ := coefficientRgKasteleynSymbol_boundedBelow_uniform W hd
  let T := 4*R*(1+δ⁻¹*C)
  have hT : 0 < T := by dsimp [T]; positivity
  let S := max B T
  have hS : 0 < S := hB.trans_le (le_max_left _ _)
  refine ⟨A*δ⁻¹,2*S,by positivity,by positivity,?_⟩
  intro w hw hsmall k hk a b
  let D := firstParametersCutoff w d hd hsmall
  have hμ := (kasteleynSymbol_isGevreyTwo w).1
  have hn := (firstIntegrationFastNumerator_isGevreyTwo D).1
  by_cases hp : momentumNorm (k-liquidRootPlus D.weights) < D.d.1 ∨
      momentumNorm (k-liquidRootMinus D.weights) < D.d.1
  · have hz := firstIntegrationFastMultiplier_eventually_zero_of_plateau D k hp
    have hzero : shellMultiPartial (firstIntegrationFastMultiplier D) (a,b) k = 0 := by
      simp only [shellMultiPartial,← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero,norm_zero]
    positivity
  · push_neg at hp
    have hlow : δ ≤ ‖kasteleynSymbol D.weights k‖ := hlower w hw k hk hp.1 hp.2
    let U := {q | kasteleynSymbol D.weights q ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hμ.continuous continuous_const
    have hmem : k ∈ U := norm_pos_iff.mp (hδ.trans_le hlow)
    have hinv := shellMultiPartial_inverse_gevreyTwo hU hμ.contDiffOn (fun _ hx => hx)
      k hmem δ C R hδ hC hR hlow (fun i j =>
        (shellMultiPartial_norm_le_iteratedFDeriv hU hμ.contDiffOn k hmem i j).trans (hμb w (i+j) k))
    change ‖shellMultiPartial (fun q => ((1-D.chi q : ℝ) : ℂ)/kasteleynSymbol D.weights q) (a,b) k‖ ≤ _
    simp only [div_eq_mul_inv]
    apply shellMultiPartial_mul_gevreyTwo_bound hU hn.contDiffOn
      (hμ.contDiffOn.inv (fun _ hx => hx)) k hmem A δ⁻¹ S hA.le (by positivity) hS.le
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv hU hn.contDiffOn k hmem i j).trans
        ((hnb w hsmall (i+j) k).trans (by gcongr; exact le_max_left B T))
    · intro i j
      exact (hinv i j).trans (by gcongr; exact le_max_right B T)

private theorem staticFastKernel_moments_of_jets (D : FirstIntegrationCutoff)
    (hd : D.d.val < firstIntegrationBoundaryScale D.weights) (A B : ℝ)
    (hjet : ∀ k ∈ momentumSquare, ∀ a b,
        ‖shellMultiPartial (firstIntegrationFastMultiplier D) (a,b) k‖ ≤
          A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ) ^ 2) :
    (∀ x : ℤ × ℤ, ∀ r : ℕ, |(x.1 : ℝ)|^r * ‖firstIntegrationFastKernel D x‖ ≤
      A * B^r * (Nat.factorial r : ℝ)^2) ∧
    (∀ x : ℤ × ℤ, ∀ r : ℕ, |(x.2 : ℝ)|^r * ‖firstIntegrationFastKernel D x‖ ≤
      A * B^r * (Nat.factorial r : ℝ)^2) := by
  have hcont : ContinuousOn (firstIntegrationFastMultiplier D) momentumSquare :=
    fun k hk => (firstIntegrationFastMultiplier_contDiffAt D k hk).continuousAt.continuousWithinAt
  constructor
  · intro x r
    apply firstIntegrationNormalizedInverse_moment_of_tower _ hcont
      (fun n t z => infraredDirectionalJet (1,0) n (firstIntegrationFastMultiplier D) (t,z))
      (fun _ _ => rfl) _ (fun n z _ => firstIntegrationFast_boundary_jetX D hd z n) A B _ x r
    · intro n z hz t ht
      have hF := (infraredDirectionalJet_contDiffAt (1,0) n
        (firstIntegrationFastMultiplier_contDiffAt D (t,z) ⟨ht,hz⟩)).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    · intro n z hz t ht
      simpa only [infraredDirectionalJet_eq_partialX,shellMultiPartial,
        shellPartialYIterate,Nat.add_zero] using hjet (t,z) ⟨ht,hz⟩ n 0
  · intro x r
    have hswap : ContinuousOn (fun q => firstIntegrationFastMultiplier D q.swap) momentumSquare := by
      intro q hq
      exact ((firstIntegrationFastMultiplier_contDiffAt D q.swap ⟨hq.2,hq.1⟩).continuousAt.comp
        continuous_swap.continuousAt).continuousWithinAt
    rw [show firstIntegrationFastKernel D x =
      normalizedFourierInverse (fun q => firstIntegrationFastMultiplier D q.swap) (x.2,x.1) from
        (firstIntegration_normalizedInverse_swap _ x).symm]
    apply firstIntegrationNormalizedInverse_moment_of_tower _ hswap
      (fun n t z => infraredDirectionalJet (0,1) n (firstIntegrationFastMultiplier D) (z,t))
      (fun _ _ => rfl) _ (fun n z _ => firstIntegrationFast_boundary_jetY D hd z n) A B _ (x.2,x.1) r
    · intro n z hz t ht
      have hF := (infraredDirectionalJet_contDiffAt (0,1) n
        (firstIntegrationFastMultiplier_contDiffAt D (z,t) ⟨hz,ht⟩)).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    · intro n z hz t ht
      simpa only [infraredDirectionalJet_eq_partialY,shellMultiPartial,
        shellPartialXIterate,Nat.zero_add] using hjet (z,t) ⟨hz,ht⟩ 0 n

/-- Compact geometry and the fixed outer profile supply one common
static scale and stretched-exponential envelope for the fast lines. -/
theorem staticFirstStepFastKernel_uniformDecay
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ cap > 0, ∀ d : ℝ, ∀ hd : 0 < d, d ≤ cap →
      ∃ hangle : ∀ w ∈ W.weights, d ≤ liquidRootAngle₁ w / 4,
      ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ d ≤ 1/2 ∧
        ∀ w, ∀ hw : w ∈ W.weights,
          4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧
          6*d < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
          ∀ x : ℤ × ℤ,
            ‖firstIntegrationFastKernel (firstParametersCutoff w d hd (hangle w hw)) x‖ ≤
              A * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2))) := by
  obtain ⟨b₀,hb₀,hboundary⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  obtain ⟨s₀,hs₀,hsep⟩ := liquidRoot_distance_uniform_lowerBound W
  obtain ⟨a₀,ha₀,haW⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact
    (kasteleynCoordinateAngle₁_continuousOn W) (by
      rintro _ ⟨w,_,rfl⟩
      rw [kasteleynCoordinateAngle₁_coordinates]
      exact (liquidRootAngles_mem_Ioo w).1.1)
  let cap := min (1/2) (min (b₀/4) (min (s₀/8) (a₀/4)))
  refine ⟨cap, lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))), fun d hd hcap => ?_⟩
  have hd₁ := hcap.trans (min_le_left _ _)
  have hb := (hcap.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hs := ((hcap.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha := ((hcap.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hangle (w) (hw : w ∈ W.weights) : d ≤ liquidRootAngle₁ w / 4 := by
    have ang := haW (coefficientRgLiquidWeightCoordinates w) ⟨w,hw,rfl⟩
    rw [kasteleynCoordinateAngle₁_coordinates] at ang
    linarith
  obtain ⟨A,B,hA,hB,hjet⟩ := staticFirstStepFastMultiplier_uniformJets W d hd
  let b := (Real.log 4/4)/Real.sqrt (Real.sqrt 2*B)
  refine ⟨hangle,4*A,b,by positivity,by dsimp [b]; positivity,hd₁,?_⟩
  intro w hw
  have hbw := hb.trans (div_le_div_of_nonneg_right (hboundary w hw) (by norm_num))
  have hdw : d < firstIntegrationBoundaryScale w :=
    hbw.trans_lt (by linarith [firstIntegrationBoundaryScale_pos w])
  refine ⟨?_, by linarith [hsep w hw], ?_⟩
  · obtain ⟨hp,hm⟩ := firstIntegration_liquidRoot_norm w
    rw [hp,hm,max_self]
    unfold firstIntegrationBoundaryScale at hbw
    have hpos := firstIntegrationBoundaryScale_pos w
    unfold firstIntegrationBoundaryScale at hpos
    linarith
  let f := firstIntegrationFastKernel (firstParametersCutoff w d hd (hangle w hw))
  obtain ⟨hx,hy⟩ := staticFastKernel_moments_of_jets
    (firstParametersCutoff w d hd (hangle w hw)) hdw A B (hjet w hw (hangle w hw))
  intro x
  change ‖f x‖ ≤ _
  let t := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hm (n : ℕ) : |t|^n*‖f x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2 := by
    rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
    · simpa only [t,max_eq_right h,abs_abs] using hy x n
    · simpa only [t,max_eq_left h,abs_abs] using hx x n
  have hb := firstIntegration_gevrey_decay_at (f x) t A B hA hB hm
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
  dsimp [b]
  convert neg_le_neg (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.log 4/4)) using 1 <;> ring

end TiltedIsing.Impl.RG.Weak51

