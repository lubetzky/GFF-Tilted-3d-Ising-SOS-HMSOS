-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonDenominatorLower
import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Common Gevrey jets of the absorbed shells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set
open scoped ContDiff Topology

private theorem lastMode_runningDenominator_ballJets_of_commonJets
    (D : AdaptedInfraredCutoffData) (r Cc Rc AE BE KL Mμ : ℝ)
    (hCc : 0 < Cc) (hRc : 0 < Rc) (hAE : 0 < AE) (hBE : 0 < BE)
    (hKL : 0 < KL) (hMμ : 0 ≤ Mμ)
    (hc : ∀ n q,
      ‖iteratedFDeriv ℝ n (fun u => (D.shell.chi (D.A u) : ℂ)) q‖ ≤
        Cc * Rc ^ n * (Nat.factorial n : ℝ) ^ 2)
    (hLjets : ∀ w, AdaptedRemainderBallJets (linearDispersion D.shell w) KL 1 r)
    (hEjets : ∀ j w, AdaptedRemainderBallJets
      (normalizedRescaledDispersionRemainder D.shell j w) AE BE r)
    (j : ℕ) (w : Fin 2) (z μ : ℝ) (hz : |z| ≤ 1) (hμ : |μ| ≤ Mμ) :
    AdaptedRemainderBallJets (criticalRescaledRunningDenominator D j w z μ)
      ((1 + Cc) * KL + Mμ * AE) (max (2 * (max Rc 1 + 1)) BE) r := by
  have hχs := criticalChiProfile_contDiff D
  let Rc' := max Rc 1
  have hRc' : 1 ≤ Rc' := le_max_right _ _
  -- the cutoff factor `1 + z χ(Au)`
  have hajets (z : ℝ) (hz : |z| ≤ 1) :
      AdaptedRemainderBallJets (fun u => 1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ))
        (1 + Cc) Rc' r := by
    intro q _ a b
    rw [shellMultiPartial_add_const_mul contDiff_const hχs (z : ℂ) a b q]
    have hder : ‖shellMultiPartial (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ)) (a, b) q‖ ≤
        Cc * Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 :=
      (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hχs.contDiffOn q
        (Set.mem_univ q) a b).trans ((hc (a + b) q).trans (by
          gcongr; exact le_max_left _ _))
    have hzder : ‖(z : ℂ) * shellMultiPartial (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ))
        (a, b) q‖ ≤ Cc * Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 1 * (Cc * Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :=
          mul_le_mul hz hder (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hpow : 1 ≤ Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
      have h1 : 1 ≤ Rc' ^ (a + b) := one_le_pow₀ hRc'
      have h2 : (1 : ℝ) ≤ (Nat.factorial (a + b) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (Nat.factorial (a + b) : ℝ) := by exact_mod_cast Nat.factorial_pos _
        nlinarith
      nlinarith
    by_cases hab : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      have h0 : shellMultiPartial (fun _ : ℝ × ℝ => (1 : ℂ)) (0, 0) q = 1 := by
        simp [shellMultiPartial, shellPartialXIterate, shellPartialYIterate]
      rw [h0]
      calc
        ‖1 + (z : ℂ) * shellMultiPartial (fun u : ℝ × ℝ => (D.shell.chi (D.A u) : ℂ)) (0, 0) q‖
            ≤ 1 + Cc * Rc' ^ (0 + 0) * (Nat.factorial (0 + 0) : ℝ) ^ 2 :=
          (norm_add_le _ _).trans (by rw [norm_one]; linarith)
        _ = (1 + Cc) * Rc' ^ (0 + 0) * (Nat.factorial (0 + 0) : ℝ) ^ 2 := by simp
    · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) q, zero_add]
      refine hzder.trans ?_
      have : Cc * (Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ≤
          (1 + Cc) * (Rc' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  let KP := (1 + Cc) * KL
  let BP := 2 * (Rc' + 1)
  let B := max BP BE

  have hLs : ContDiff ℝ ∞ (linearDispersion D.shell w) := (D.shell.differential w).contDiff
  have has : ContDiff ℝ ∞ (fun u => 1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) :=
    contDiff_const.add (contDiff_const.mul hχs)
  have hP := adaptedRemainderBallJets_mul has hLs (by positivity) (by positivity)
    (by positivity) zero_lt_one (hajets z hz) (hLjets w)
  have hPs : ContDiff ℝ ∞ (fun u => (1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) *
      linearDispersion D.shell w u) := has.mul hLs
  intro q hq a b
  have hEs := normalizedRescaledDispersionRemainder_contDiff D.shell j w
  change ‖shellMultiPartial (fun u => (1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) *
      linearDispersion D.shell w u + (μ : ℂ) * normalizedRescaledDispersionRemainder D.shell j w u)
      (a, b) q‖ ≤ _
  rw [shellMultiPartial_add_const_mul hPs hEs (μ : ℂ) a b q]
  have h1 := hP q hq a b
  have h2 := hEjets j w q hq a b
  have hBP : BP ^ (a + b) ≤ B ^ (a + b) :=
    pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  have hBE' : BE ^ (a + b) ≤ B ^ (a + b) :=
    pow_le_pow_left₀ hBE.le (le_max_right _ _) _
  have hfac : (0 : ℝ) ≤ (Nat.factorial (a + b) : ℝ) ^ 2 := by positivity
  calc
    _ ≤ ‖shellMultiPartial (fun u => (1 + (z : ℂ) * (D.shell.chi (D.A u) : ℂ)) *
          linearDispersion D.shell w u) (a, b) q‖ +
        ‖(μ : ℂ)‖ * ‖shellMultiPartial (normalizedRescaledDispersionRemainder D.shell j w)
          (a, b) q‖ := by
      rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ KP * BP ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 +
        Mμ * (AE * BE ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add h1 (mul_le_mul hμ h2 (norm_nonneg _) hMμ)
    _ ≤ KP * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 +
        Mμ * (AE * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
      gcongr
    _ = (KP + Mμ * AE) * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by ring

/-- Uniform jets of the shell cutoff on charts with the same profile
and a common forward coordinate bound. -/
theorem lastMode_cutoffJets_of_commonProfile
    (χ : (ℝ × ℝ) → ℝ) (hprof : IsGevreyTwo χ) (V : ℝ) (hV : 0 ≤ V) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      D.shell.chi = χ → ‖D.A.toContinuousLinearMap‖ ≤ V / 2 →
      (∀ n q, ‖iteratedFDeriv ℝ n (fun u => (D.shell.chi (D.A u) : ℂ)) q‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2) ∧
      ∀ q a b, ‖shellMultiPartial (fun u => (adaptedRescaledShellCutoff D 0 u : ℂ)) (a, b) q‖ ≤
        2 * C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let ι := {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) // ‖L‖ ≤ V}
  obtain ⟨C, R, hC, hR, hsm, hjet⟩ := uniformGevreyTwo_comp_linearMap
    (fun q => (χ q : ℂ)) (isGevreyTwo_ofReal hprof)
    (fun i : ι => i.val) V hV (fun i => i.property)
  refine ⟨C, R, hC, hR, ?_⟩
  intro D hχeq hA
  let L : ι := ⟨D.A.toContinuousLinearMap, by linarith⟩
  let L₂ : ι := ⟨(2 : ℝ) • D.A.toContinuousLinearMap, by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith⟩
  refine ⟨?_, ?_⟩
  · rw [hχeq]
    exact hjet L
  intro q m n
  let f := fun u => (χ (L.val u) : ℂ)
  let g := fun u => (χ (L₂.val u) : ℂ)
  have hf : ContDiff ℝ ∞ f := hsm L
  have hg : ContDiff ℝ ∞ g := hsm L₂
  have hfjet := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn q
    (Set.mem_univ q) m n).trans (hjet L (m + n) q)
  have hgjet := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hg.contDiffOn q
    (Set.mem_univ q) m n).trans (hjet L₂ (m + n) q)
  have heq : (fun u => (adaptedRescaledShellCutoff D 0 u : ℂ)) =
      fun u => f u + (-1 : ℂ) * g u := by
    funext u
    simp [f, g, L, L₂, adaptedRescaledShellCutoff, hχeq, sub_eq_add_neg]
  rw [heq, shellMultiPartial_add_const_mul hf hg, neg_one_mul]
  calc
    _ ≤ ‖shellMultiPartial f (m, n) q‖ + ‖shellMultiPartial g (m, n) q‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [hfjet, hgjet]

private theorem lastMode_commonCutoffJets
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      let D := M.infrared
      (∀ n q, ‖iteratedFDeriv ℝ n (fun u => (D.shell.chi (D.A u) : ℂ)) q‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2) ∧
      ∀ q a b, ‖shellMultiPartial (fun u => (adaptedRescaledShellCutoff D 0 u : ℂ)) (a, b) q‖ ≤
        2 * C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let V := 4 * (dressedSourceChartControl F.source).matrixBound
  have hV : 0 < V := mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos
  obtain ⟨C, R, hC, hR, hjet⟩ :=
    lastMode_cutoffJets_of_commonProfile F.source.chart.chi F.source.cutoffGevreyTwo V hV.le
  refine ⟨C, R, hC, hR, ?_⟩
  intro a β δ w Dk M hP hχ D
  have hA : ‖D.A.toContinuousLinearMap‖ ≤ V / 2 := by
    change ‖M.infrared.A.toContinuousLinearMap‖ ≤ _
    rw [lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP]
    have h := F.toSmall.adaptedCoordinateEquiv_norm_le a
    change ‖(dressedSourceAdaptedCoordinateEquiv F.toSmall a).toContinuousLinearMap‖ ≤
      2 * (dressedSourceChartControl F.source).matrixBound at h
    dsimp only [V]
    linarith only [h]
  have hχeq : D.shell.chi = F.source.chart.chi := by
    change M.infrared.shell.chi = _
    rw [hχ, hP]
    rfl
  exact hjet D hχeq hA

/-- Gevrey estimates for the running multiplier from common chart jets
and a common annular denominator bound. -/
theorem lastMode_runningShell_jets_of_chartBounds
    (ε₀ t₀ δ Smax r Cc Rc AE BE KL : ℝ)
    (hε₀h : ε₀ ≤ 1 / 2) (ht₀ : 0 < t₀) (hδ : 0 < δ) (hSmax : 0 ≤ Smax)
    (hCc : 0 < Cc) (hRc : 0 < Rc) (hAE : 0 < AE) (hBE : 0 < BE) (hKL : 0 < KL) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (D : AdaptedInfraredCutoffData),
      D.shell.dStar.val ≤ Smax → adaptedRescaledSupportRadius D ≤ r →
      (∀ n q, ‖iteratedFDeriv ℝ n (fun u => (D.shell.chi (D.A u) : ℂ)) q‖ ≤
        Cc * Rc ^ n * (Nat.factorial n : ℝ) ^ 2) →
      (∀ q a b, ‖shellMultiPartial (fun u => (adaptedRescaledShellCutoff D 0 u : ℂ)) (a, b) q‖ ≤
        2 * Cc * Rc ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) →
      (∀ ν, AdaptedRemainderBallJets (linearDispersion D.shell ν) KL 1 r) →
      (∀ j ν, AdaptedRemainderBallJets (normalizedRescaledDispersionRemainder D.shell j ν) AE BE r) →
      (∀ j ν z μ, |z| ≤ ε₀ → CriticalRunningRegime D j ε₀ t₀ μ →
        ∀ u ∈ criticalRescaledAnnulus D, δ ≤ ‖criticalRescaledRunningDenominator D j ν z μ u‖) →
      ∀ j ν z μ, |z| ≤ ε₀ → CriticalRunningRegime D j ε₀ t₀ μ →
      ContDiff ℝ ∞ (criticalRescaledRunningShell D j ν z μ) ∧
      ∀ u a b, ‖shellMultiPartial (criticalRescaledRunningShell D j ν z μ) (a, b) u‖ ≤
        A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let Mμ := t₀ + 2 * Smax
  have hMμ : 0 ≤ Mμ := by positivity
  let K := (1 + Cc) * KL + Mμ * AE
  have hK : 0 < K := by dsimp [K]; positivity
  let Bd := max (2 * (max Rc 1 + 1)) BE
  have hBd : 0 < Bd := hBE.trans_le (le_max_right _ _)
  let Ccut := 2 * Cc
  let Rcut := Rc
  have hRcut : 0 < Rcut := hRc
  let Rinv := 4 * Bd * (1 + δ⁻¹ * K)
  let S := max Rcut Rinv
  have hS : 0 < S := lt_of_lt_of_le hRcut (le_max_left _ _)
  refine ⟨(3 / 2 * Ccut) * δ⁻¹, 2 * S, by positivity, by positivity, ?_⟩
  intro D hDstar hR hχjets hcutjet hLjets hEjets hlow j w z μ hz hreg
  have hcutSmooth := (adaptedRescaledShellCutoff_isGevreyTwo D 0).1
  have hz1 : |z| ≤ 1 := hz.trans (hε₀h.trans (by norm_num))
  have hμ : |μ| ≤ Mμ := by
    rcases hreg with ⟨h0, ht⟩ | ⟨Z, hZ, hμZ⟩
    · rw [abs_of_nonneg h0]; dsimp [Mμ]; linarith only [ht, hSmax]
    · have hZlo : 1 / 2 ≤ Z := by linarith [(abs_le.mp hZ).1]
      have hZpos : 0 < Z := by linarith
      have hs0 : 0 ≤ infraredScale D.shell j :=
        (div_pos D.shell.dStar.property (by positivity)).le
      rw [hμZ, abs_of_nonneg (div_nonneg hs0 hZpos.le), div_le_iff₀ hZpos]
      have hsle := infraredScale_le_dStar D.shell j
      have hsle' := hsle.trans hDstar
      dsimp [Mμ]
      nlinarith only [hZlo, hsle', hSmax, ht₀, mul_nonneg hSmax (sub_nonneg.mpr hZlo),
        mul_nonneg ht₀.le (show 0 ≤ Z by linarith)]
  let d := criticalRescaledRunningDenominator D j w z μ
  have hd : ContDiff ℝ ∞ d := criticalRescaledRunningDenominator_contDiff D j w z μ
  let f : ℝ × ℝ → ℂ := fun u => (1 + (z : ℂ)) * (adaptedRescaledShellCutoff D j u : ℂ)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hcutSmooth
  have hF : criticalRescaledRunningShell D j w z μ = fun u => f u * (d u)⁻¹ := by
    funext u
    simp only [criticalRescaledRunningShell, f, d]
    ring
  let U := {x | d x ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hd.continuous continuous_const
  let V := (criticalRescaledAnnulus D)ᶜ
  have hV : IsOpen V := (criticalRescaledAnnulus_isClosed D).isOpen_compl
  have hmemU (u : ℝ × ℝ) (hu : u ∈ criticalRescaledAnnulus D) : u ∈ U := by
    change d u ≠ 0
    exact norm_pos_iff.mp (hδ.trans_le (hlow j w z μ hz hreg u hu))
  have hcut0 (u : ℝ × ℝ) (hu : u ∈ V) : adaptedRescaledShellCutoff D j u = 0 := by
    by_contra hne
    exact hu (adaptedRescaledShellCutoff_window D j u hne)
  have hzero : ∀ u ∈ V, criticalRescaledRunningShell D j w z μ u = 0 := by
    intro u hu
    simp [criticalRescaledRunningShell, hcut0 u hu]
  have h3 : ‖(1 + (z : ℂ))‖ ≤ 3 / 2 := by
    calc
      ‖(1 + (z : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by
        rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
        linarith
      _ = 3 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · have hOnU : ContDiffOn ℝ ∞ (criticalRescaledRunningShell D j w z μ) U := by
      rw [hF]
      exact hf.contDiffOn.mul (hd.contDiffOn.inv (fun _ hx => hx))
    have hOnV : ContDiffOn ℝ ∞ (criticalRescaledRunningShell D j w z μ) V :=
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr hzero
    have hcover : U ∪ V = Set.univ := by
      ext u
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hu : u ∈ criticalRescaledAnnulus D
      · exact Or.inl (hmemU u hu)
      · exact Or.inr hu
    exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hU hV
  intro u a b
  by_cases hu : u ∈ criticalRescaledAnnulus D
  · have huU := hmemU u hu
    have hur := (criticalRescaledAnnulus_norm_le D hu).trans hR
    have hinv := shellMultiPartial_inverse_gevreyTwo hU hd.contDiffOn (fun _ hx => hx) u huU
      δ K Bd hδ hK hBd (hlow j w z μ hz hreg u hu) (lastMode_runningDenominator_ballJets_of_commonJets D r Cc Rc AE BE KL Mμ
        hCc hRc hAE hBE hKL hMμ hχjets hLjets hEjets j w z μ hz1 hμ u hur)
    rw [hF]
    apply shellMultiPartial_mul_gevreyTwo_bound hU hf.contDiffOn
      (hd.contDiffOn.inv (fun _ hx => hx)) u huU (3 / 2 * Ccut) δ⁻¹ S (by positivity)
      (by positivity) hS.le
    · intro a' b'
      have hcm := shellMultiPartial_const_mul hcutSmooth (1 + (z : ℂ)) a' b' u
      change ‖shellMultiPartial (fun y => (1 + (z : ℂ)) *
        (adaptedRescaledShellCutoff D 0 y : ℂ)) (a', b') u‖ ≤ _
      rw [hcm, norm_mul]
      have hc := hcutjet u a' b'
      have hRS : Rcut ^ (a' + b') ≤ S ^ (a' + b') :=
        pow_le_pow_left₀ hRcut.le (le_max_left _ _) _
      calc
        _ ≤ 3 / 2 * (Ccut * Rcut ^ (a' + b') * (Nat.factorial (a' + b') : ℝ) ^ 2) :=
          mul_le_mul h3 hc (norm_nonneg _) (by norm_num)
        _ ≤ 3 / 2 * (Ccut * S ^ (a' + b') * (Nat.factorial (a' + b') : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    · intro a' b'
      refine (hinv a' b').trans ?_
      gcongr
      exact le_max_right _ _
  · have hnear : criticalRescaledRunningShell D j w z μ =ᶠ[𝓝 u]
        (fun _ : ℝ × ℝ => (0 : ℂ)) := by
      filter_upwards [hV.mem_nhds hu] with y hy
      exact hzero y hy
    have hz0 : shellMultiPartial (criticalRescaledRunningShell D j w z μ) (a, b) u = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hnear)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hz0, norm_zero]
    positivity

/-- The actual matched running multiplier in scale-one coordinates has
common Gevrey jets for both normalization regimes (§5.4.2 [`sec:critical-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_uniformMatchedRunningShell_jets
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε₀ t₀ A B : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < A ∧ 0 < B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (j : ℕ) (w : Fin 2) (z μ : ℝ), |z| ≤ ε₀ →
        CriticalRunningRegime M.infrared j ε₀ t₀ μ →
        ContDiff ℝ ∞ (criticalRescaledRunningShell M.infrared j w z μ) ∧
        ∀ (u : ℝ × ℝ) (a b : ℕ),
          ‖shellMultiPartial (criticalRescaledRunningShell M.infrared j w z μ) (a, b) u‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨ε₀, t₀, δ, hε₀, hε₀h, ht₀, hδ, hlow⟩ :=
    lastMode_uniformMatchedRunningDenominator_lower F
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  let r := 2 * max I 1
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _))
  obtain ⟨Cc, Rc, hCc, hRc, hcut⟩ := lastMode_commonCutoffJets F
  obtain ⟨AE, BE, hAE, hBE, hE⟩ := lastMode_uniformMatchedRemainderJets F r hr
  obtain ⟨_, _, BL, _, _, hBL, hDisp⟩ := lastMode_uniformActiveDispersion_bounds F
  let KL := (r + 1) * BL + 1
  have hKL : 0 < KL := by dsimp [KL]; positivity
  obtain ⟨A, B, hA, hB, hjets⟩ := lastMode_runningShell_jets_of_chartBounds
    ε₀ t₀ δ F.s₀.val r Cc Rc AE BE KL hε₀h ht₀ hδ F.s₀.property.le hCc hRc hAE hBE hKL
  refine ⟨ε₀, t₀, A, B, hε₀, hε₀h, ht₀, hA, hB, ?_⟩
  intro param β Δ w₀ Dk M hP hχ
  let D := M.infrared
  have hDstar : D.shell.dStar.1 = F.s₀.1 := by
    have h := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hP)
    change infraredScale M.infrared.shell 0 = F.s₀.1 at h
    simpa only [infraredScale, pow_zero, div_one] using h
  obtain ⟨hχjets, hcutjet⟩ := hcut param M hP hχ
  have hR : adaptedRescaledSupportRadius D ≤ r := by
    change 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 ≤ r
    have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := by
      change ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ I
      rw [lastMode_matchedAdaptedCoordinateEquiv_eq F param M hP]
      exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall param
    exact mul_le_mul_of_nonneg_left (max_le_max_right 1 hInv) (by norm_num)
  have hLjets (ν : Fin 2) : AdaptedRemainderBallJets (linearDispersion D.shell ν) KL 1 r := by
    refine adaptedRemainderBallJets_mono (adaptedRemainderLinearCoordinate_ballJets
      (D.shell.differential ν) hr) ?_ zero_le_one le_rfl
    have hν := (hDisp param M hP ν 0).2.1
    dsimp [KL]
    gcongr
  have hEjets (i : ℕ) (ν : Fin 2) : AdaptedRemainderBallJets
      (normalizedRescaledDispersionRemainder D.shell i ν) AE BE r := by
    intro u hu m n
    exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      (normalizedRescaledDispersionRemainder_contDiff D.shell i ν).contDiffOn u
      (Set.mem_univ u) m n).trans (hE param M hP i ν u hu (m + n))
  exact hjets D hDstar.le hR hχjets hcutjet hLjets hEjets (hlow param M hP hχ)

end TiltedIsing.Impl.Transfer
