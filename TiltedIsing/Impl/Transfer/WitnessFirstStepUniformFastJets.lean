-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastSymbolJets
public import TiltedIsing.Impl.RG.FirstParametersCutoff
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import Mathlib.Tactic

/-! # Common Gevrey estimates for the bare fast symbol

The cutoff uses the first-step profile and stays above a fixed positive
radius. Compactness in the liquid region supplies the reciprocal bound
outside the plateaux (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ContDiff

private theorem compactSymbolLower (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ δ > 0, ∀ w ∈ K, ∀ k ∈ momentumSquare,
      d₀ ≤ momentumNorm (k - liquidRootPlus w.toLiquidHoneycombWeights) →
      d₀ ≤ momentumNorm (k - liquidRootMinus w.toLiquidHoneycombWeights) →
      δ ≤ ‖kasteleynSymbol w.toLiquidHoneycombWeights k‖ := by
  obtain ⟨_, _, r, c, e, _, _, _, hc, he, _, _, hlocal, haway⟩ :=
    fatPattern_uniformSimpleZeroBounds K hK
  refine ⟨min (c * d₀) e, lt_min (mul_pos hc hd₀) he, ?_⟩
  intro w hw k hk hp hm
  have hp' : d₀ ≤ momentumNorm (k - normalizedLiquidRoot w true) := hp
  have hm' : d₀ ≤ momentumNorm (k - normalizedLiquidRoot w false) := hm
  change _ ≤ ‖normalizedLiquidSymbol w k‖
  by_cases h : r ≤ normalizedLiquidRootDistance w k
  · exact (min_le_right _ _).trans (haway w hw k hk h)
  · have hmin : min (momentumNorm (k - normalizedLiquidRoot w true))
        (momentumNorm (k - normalizedLiquidRoot w false)) < r := lt_of_not_ge h
    rcases min_lt_iff.mp hmin with h | h
    · have hloc := hlocal w hw true (k - normalizedLiquidRoot w true) h
      rw [add_sub_cancel] at hloc
      exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hp' hc.le).trans hloc)
    · have hloc := hlocal w hw false (k - normalizedLiquidRoot w false) h
      rw [add_sub_cancel] at hloc
      exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hm' hc.le).trans hloc)

private theorem jetNorm_add_le {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (f + g) q‖ ≤
      ‖iteratedFDeriv ℝ n f q‖ + ‖iteratedFDeriv ℝ n g q‖ := by
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact norm_add_le _ _

private theorem increaseJetRadius {A R S : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hRS : R ≤ S)
    (n : ℕ) :
    A*R^n*(Nat.factorial n : ℝ)^2 ≤ A*S^n*(Nat.factorial n : ℝ)^2 :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRS n) hA)
    (sq_nonneg _)

private theorem uniformSymbolGevrey :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ w : LiquidHoneycombWeights,
      ∀ n k, ‖iteratedFDeriv ℝ n (kasteleynSymbol w) k‖ ≤
        C * R^n * (Nat.factorial n : ℝ)^2 := by
  let L₁ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let L₂ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  obtain ⟨h₁, A₁, R₁, hA₁, hR₁, hb₁⟩ := firstIntegration_phase_isGevreyTwo L₁ (by intro q; simp [L₁])
  obtain ⟨h₂, A₂, R₂, hA₂, hR₂, hb₂⟩ := firstIntegration_phase_isGevreyTwo L₂ (by intro q; simp [L₂])
  refine ⟨2 + 2*A₁ + 2*A₂, max (max 1 R₁) R₂, by positivity, hR₂.trans_le (le_max_right _ _), ?_⟩
  intro w n k
  have hbc : max w.b w.c ≤ 1 := (le_max_right w.a _).trans_eq w.max_eq_one
  have ha : w.a ≤ 1 := (le_max_left w.a _).trans_eq w.max_eq_one
  have hb : w.b ≤ 1 := (le_max_left _ _).trans hbc
  have hc : w.c ≤ 1 := (le_max_right _ _).trans hbc
  have haG : IsGevreyTwo (fun _ : ℝ × ℝ => (w.a : ℂ)) := by
    refine ⟨contDiff_const, 2, 1, by norm_num, by norm_num, ?_⟩
    intro m q
    cases m with
    | zero =>
      simpa [norm_iteratedFDeriv_zero, abs_of_pos w.a_pos] using ha.trans (by norm_num : (1:ℝ) ≤ 2)
    | succ m =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity
  have scale (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (A R : ℝ)
      (hA : 0 < A) (hR : 0 < R)
      (hj : ∀ m q, ‖iteratedFDeriv ℝ m f q‖ ≤ A * R^m * (Nat.factorial m : ℝ)^2)
      (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ∀ m q, ‖iteratedFDeriv ℝ m (fun x => z*f x) q‖ ≤ 2*A*R^m*(Nat.factorial m : ℝ)^2 := by
    intro m q
    change ‖iteratedFDeriv ℝ m (fun x => z • f x) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul]
    calc
      _ ≤ 1 * (A * R^m * (Nat.factorial m : ℝ)^2) := mul_le_mul hz (hj m q) (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ A * R^m * (Nat.factorial m : ℝ)^2 by positivity]
  have hbG : IsGevreyTwo (fun q => (w.b : ℂ)*Complex.exp (L₁ q)) :=
    ⟨contDiff_const.mul h₁, 2*A₁, R₁, by positivity, hR₁,
      scale _ h₁ A₁ R₁ hA₁ hR₁ hb₁ _ (by simpa [abs_of_pos w.b_pos] using hb)⟩
  have hcG : IsGevreyTwo (fun q => (w.c : ℂ)*Complex.exp (L₂ q)) :=
    ⟨contDiff_const.mul h₂, 2*A₂, R₂, by positivity, hR₂,
      scale _ h₂ A₂ R₂ hA₂ hR₂ hb₂ _ (by simpa [abs_of_pos w.c_pos] using hc)⟩
  let R := max (max 1 R₁) R₂
  let f₀ : ℝ × ℝ → ℂ := fun _ => w.a
  let f₁ : ℝ × ℝ → ℂ := fun q => (w.b : ℂ)*Complex.exp (L₁ q)
  let f₂ : ℝ × ℝ → ℂ := fun q => (w.c : ℂ)*Complex.exp (L₂ q)
  have ha0 : ‖iteratedFDeriv ℝ n f₀ k‖ ≤ 2 * 1^n * (Nat.factorial n : ℝ)^2 := by
    cases n with
    | zero =>
      simpa [f₀, norm_iteratedFDeriv_zero, abs_of_pos w.a_pos] using
        ha.trans (by norm_num : (1:ℝ) ≤ 2)
    | succ m =>
      simp only [f₀, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity
  have h0 := ha0.trans (increaseJetRadius (by norm_num) zero_le_one
    ((le_max_left (1:ℝ) R₁).trans (le_max_left _ R₂)) n)
  have h1 := (scale _ h₁ A₁ R₁ hA₁ hR₁ hb₁ (w.b : ℂ)
    (by simpa [abs_of_pos w.b_pos] using hb) n k).trans
      (increaseJetRadius (by positivity) hR₁.le ((le_max_right (1:ℝ) R₁).trans (le_max_left _ R₂)) n)
  have h2 := (scale _ h₂ A₂ R₂ hA₂ hR₂ hb₂ (w.c : ℂ)
    (by simpa [abs_of_pos w.c_pos] using hc) n k).trans
      (increaseJetRadius (by positivity) hR₂.le (le_max_right (max 1 R₁) R₂) n)
  change ‖iteratedFDeriv ℝ n ((f₀ + f₁) + f₂) k‖ ≤ (2 + 2*A₁ + 2*A₂)*R^n*_
  calc
    _ ≤ (‖iteratedFDeriv ℝ n f₀ k‖ + ‖iteratedFDeriv ℝ n f₁ k‖) +
        ‖iteratedFDeriv ℝ n f₂ k‖ :=
      (jetNorm_add_le (haG.1.add hbG.1) hcG.1 n k).trans
        (add_le_add (jetNorm_add_le haG.1 hbG.1 n k) le_rfl)
    _ ≤ 2*R^n*(Nat.factorial n : ℝ)^2 + 2*A₁*R^n*(Nat.factorial n : ℝ)^2 +
        2*A₂*R^n*(Nat.factorial n : ℝ)^2 := add_le_add (add_le_add h0 h1) h2
    _ = _ := by ring

private theorem uniformProfileNumerator (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ D : FirstIntegrationCutoff,
      d₀ ≤ D.d.1 → FirstParametersUsesProfile D firstParametersProfile →
      ∀ n k, ‖iteratedFDeriv ℝ n (fun q => ((1 - D.chi q : ℝ) : ℂ)) k‖ ≤
        A*B^n*(Nat.factorial n : ℝ)^2 := by
  obtain ⟨hs, A, R, hA, hR, hjet⟩ := firstParametersProfile.gevrey
  let B := R * d₀⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2 + (A + A), max 1 B, by positivity, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro D hd hprof n k
  let f (p : ℝ × ℝ) := firstIntegrationRescaledSymbol firstParametersProfile.toFun D.d.1 0 p
  have hf (p : ℝ × ℝ) : ContDiff ℝ ∞ (f p) := by
    unfold f firstIntegrationRescaledSymbol
    exact contDiff_const.mul (hs.comp (by fun_prop))
  have hbound (p : ℝ × ℝ) (m : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (f p) q‖ ≤ A*B^m*(Nat.factorial m : ℝ)^2 := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := D.d.1⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hL : ‖L‖ ≤ d₀⁻¹ := by
      calc
        _ ≤ ‖D.d.1⁻¹‖ * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ D.d.1⁻¹ := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr D.d.2.le)]
          simp
        _ ≤ _ := inv_anti₀ hd₀ hd
    have he : f p = fun x => (firstParametersProfile.toFun ∘ L) (x + (-p)) := by
      funext x
      simp [f, firstIntegrationRescaledSymbol, L, sub_eq_add_neg]
    rw [he, iteratedFDeriv_comp_add_right,
      ContinuousLinearMap.iteratedFDeriv_comp_right L hs _ (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ (A * R^m * (Nat.factorial m : ℝ)^2) * (d₀⁻¹)^m :=
        mul_le_mul (hjet _ _) (pow_le_pow_left₀ (norm_nonneg _) hL m) (by positivity) (by positivity)
      _ = _ := by simp [B, mul_pow]; ring
  let fPlus := f (liquidRootPlus D.weights)
  let fMinus := f (liquidRootMinus D.weights)
  let one : ℝ × ℝ → ℂ := fun _ => 1
  let S := max 1 B
  have hOne : ‖iteratedFDeriv ℝ n one k‖ ≤ 2 * 1^n * (Nat.factorial n : ℝ)^2 := by
    cases n with
    | zero => norm_num [one, norm_iteratedFDeriv_zero]
    | succ m =>
      simp only [one, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity
  have he : (fun q => ((1 - D.chi q : ℝ) : ℂ)) =
      (fun _ : ℝ × ℝ => (1 : ℂ)) - (f (liquidRootPlus D.weights) + f (liquidRootMinus D.weights)) := by
    funext q
    rw [Complex.ofReal_sub, Complex.ofReal_one, hprof q]
    rfl
  rw [he]
  change ‖iteratedFDeriv ℝ n (one - (fPlus + fMinus)) k‖ ≤ (2 + (A+A))*S^n*_
  have hP := (hbound (liquidRootPlus D.weights) n k).trans
    (increaseJetRadius hA.le hB.le (le_max_right 1 B) n)
  have hM := (hbound (liquidRootMinus D.weights) n k).trans
    (increaseJetRadius hA.le hB.le (le_max_right 1 B) n)
  have hsmooth : ContDiff ℝ ∞ (fPlus + fMinus) := (hf _).add (hf _)
  rw [sub_eq_add_neg]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n one k‖ +
        (‖iteratedFDeriv ℝ n fPlus k‖ + ‖iteratedFDeriv ℝ n fMinus k‖) := by
      apply (jetNorm_add_le contDiff_const hsmooth.neg n k).trans
      change ‖iteratedFDeriv ℝ n one k‖ + ‖iteratedFDeriv ℝ n (-(fPlus+fMinus)) k‖ ≤ _
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact add_le_add le_rfl (jetNorm_add_le (hf _) (hf _) n k)
    _ ≤ 2*S^n*(Nat.factorial n : ℝ)^2 +
        (A*S^n*(Nat.factorial n : ℝ)^2 + A*S^n*(Nat.factorial n : ℝ)^2) :=
      add_le_add (hOne.trans (increaseJetRadius (by norm_num) zero_le_one (le_max_left 1 B) n))
        (add_le_add hP hM)
    _ = _ := by ring

/-- The actual first-step fast multipliers have common Gevrey-2 mixed
jet constants on a compact liquid weight set whenever their cutoff
radii stay above a fixed positive number. -/
theorem witnessFirstStep_fastMultiplier_jets_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ w ∈ K, ∀ D : FirstIntegrationCutoff,
      D.weights = w.toLiquidHoneycombWeights → d₀ ≤ D.d.1 →
      FirstParametersUsesProfile D firstParametersProfile →
      ∀ k ∈ momentumSquare, ∀ a b,
        ‖shellMultiPartial (firstIntegrationFastMultiplier D) (a,b) k‖ ≤
          A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨A,B,hA,hB,hnb⟩ := uniformProfileNumerator d₀ hd₀
  obtain ⟨C,R,hC,hR,hμb⟩ := uniformSymbolGevrey
  obtain ⟨δ,hδ,hlower⟩ := compactSymbolLower K hK d₀ hd₀
  let T := 4*R*(1+δ⁻¹*C)
  let S := max B T
  have hS : 0 < S := hB.trans_le (le_max_left _ _)
  refine ⟨A*δ⁻¹,2*S,by positivity,by positivity,?_⟩
  intro w hw D hDw hd hprof k hk a b
  have hn := (firstIntegrationFastNumerator_isGevreyTwo D).1
  have hμ := (kasteleynSymbol_isGevreyTwo D.weights).1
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
  · push Not at hp
    have hlow : δ ≤ ‖kasteleynSymbol D.weights k‖ := by
      rw [hDw] at hp ⊢
      exact hlower w hw k hk (hd.trans hp.1) (hd.trans hp.2)
    let U := {q | kasteleynSymbol D.weights q ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hμ.continuous continuous_const
    have hmem : k ∈ U := norm_pos_iff.mp (hδ.trans_le hlow)
    have hinv := shellMultiPartial_inverse_gevreyTwo hU hμ.contDiffOn (fun _ hx => hx)
      k hmem δ C R hδ hC hR hlow (fun i j =>
        (shellMultiPartial_norm_le_iteratedFDeriv hU hμ.contDiffOn k hmem i j).trans
          (hμb D.weights (i+j) k))
    change ‖shellMultiPartial (fun q => ((1-D.chi q : ℝ) : ℂ)/kasteleynSymbol D.weights q) (a,b) k‖ ≤ _
    simp only [div_eq_mul_inv]
    apply shellMultiPartial_mul_gevreyTwo_bound hU hn.contDiffOn
      (hμ.contDiffOn.inv (fun _ hx => hx)) k hmem A δ⁻¹ S hA.le (by positivity) hS.le
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv hU hn.contDiffOn k hmem i j).trans
        ((hnb D hd hprof (i+j) k).trans (by gcongr; exact le_max_left B T))
    · intro i j
      exact (hinv i j).trans (by gcongr; exact le_max_right B T)

end TiltedIsing.Impl.Transfer
