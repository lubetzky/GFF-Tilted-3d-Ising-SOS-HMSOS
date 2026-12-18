-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedRemainderJets
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder

import Mathlib.Tactic

/-! # Uniform adapted covariance remainder jets

The adapted cutoff, nonlinear denominator, linear denominator, and normalized Taylor remainder
have common Gevrey jets throughout the dressed source family (Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

private theorem infraredDirectionalJet_neg (v : ℝ × ℝ) (n : ℕ)
    (f : ℝ × ℝ → ℂ) :
    infraredDirectionalJet v n (-f) = -infraredDirectionalJet v n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q
    simp [infraredDirectionalJet, ih, fderiv_neg]

/-- Uniform Gevrey jets of the linearized denominator reciprocal on every adapted annulus. -/
theorem DressedDispersionSourceFamilySmall.adaptedLinearDispersion_inverse_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar,
        ∀ (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ),
        1 / 2 ≤ momentumNorm ((F.adaptedShellData y).A q) →
        momentumNorm ((F.adaptedShellData y).A q) ≤ 2 → ∀ a b : ℕ,
          ‖shellMultiPartial (fun z =>
            (linearDispersion (F.adaptedShellData y).shell flavor z)⁻¹) (a, b) q‖ ≤
              C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨Cg, Bg, hCg, hBg, hsm, hbound⟩ :=
    F.physicalDressedDispersion_uniformGevreyTwo
  let Q := F.adaptedAnnulusRadius
  have hQ : 0 < Q := F.adaptedAnnulusRadius_pos
  let K := Cg * Bg
  have hK : 0 < K := mul_pos hCg hBg
  let A₀ := K * (Q + 1) + K + 1
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  let R₀ := 4 * (1 + 2 * A₀)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  refine ⟨2, R₀, by norm_num, hR₀, ?_⟩
  intro y j flavor q hlo hupp a b
  let D := F.adaptedShellData y
  let l := linearDispersion D.shell flavor
  let U := {z : ℝ × ℝ | l z ≠ 0}
  have hsetup : dressedSourceFamilySetup F y =
      dressedDispersionSourceFamilySetup F.toSourceFamily y := by
    unfold dressedSourceFamilySetup dressedSourceFamilyParameter
    have hparam : F.sourceParameter y = y := by
      apply Subtype.ext
      rfl
    rw [hparam]
  have hD : D.shell.D = fun k =>
      physicalDressedDispersion (dressedSourceFamilySetup F y) k := by
    funext k
    change (F.sourceShellData y).D k = _
    rw [F.sourceShellData_D_eq y, hsetup]
  have hdiffNorm : ‖D.shell.differential flavor‖ ≤ K := by
    have hfirst : ‖iteratedFDeriv ℝ 1 D.shell.D (D.shell.p flavor)‖ ≤ K := by
      rw [hD]
      simpa [K] using hbound y 1 (D.shell.p flavor)
    have hderiv := (D.shell.hasDifferential flavor).fderiv
    simpa [norm_iteratedFDeriv_one, hderiv, l, linearDispersion] using hfirst
  have hlSmooth : ContDiff ℝ ∞ l := (D.shell.differential flavor).contDiff
  have hU : IsOpen U := isOpen_ne_fun hlSmooth.continuous continuous_const
  have hnormq : ‖q‖ ≤ Q := by
    have hinv : ‖D.A.symm.toContinuousLinearMap‖ ≤
        2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ := by
      simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using
        dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F y
    have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
          gcongr
          exact momentumProductNorm_le _
    dsimp [Q, DressedDispersionSourceFamilySmall.adaptedAnnulusRadius]
    calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
        hqnorm.trans (mul_le_mul_of_nonneg_left hupp (norm_nonneg _))
      _ ≤ 2 * (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) := by
        calc
          _ ≤ (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) * 2 :=
            mul_le_mul_of_nonneg_right hinv (by norm_num : (0 : ℝ) ≤ 2)
          _ = 2 * (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) := by ring
      _ ≤ 2 * max (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1 := by
        nlinarith [le_max_left (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1]
  have hlinlower : (1 / 2 : ℝ) ≤ ‖l q‖ := by
    rw [adaptedLinearDispersion_norm]
    exact hlo
  have hmem : q ∈ U := by
    change l q ≠ 0
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlinlower)
  have hderiv (z : ℝ × ℝ) (hz : ‖z‖ ≤ Q + 1) (n : ℕ) :
      ‖iteratedFDeriv ℝ n l z‖ ≤ A₀ := by
    change ‖iteratedFDeriv ℝ n (D.shell.differential flavor) z‖ ≤ A₀
    rcases n with _ | n
    · simp only [norm_iteratedFDeriv_zero]
      have hlin := (D.shell.differential flavor).le_opNorm z
      dsimp [A₀]
      nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (D.shell.differential flavor)), hdiffNorm]
    · rcases n with _ | n
      · rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one,
          (D.shell.differential flavor).fderiv]
        have hterm : 0 ≤ K * (Q + 1) := by positivity
        have hKle : K ≤ A₀ := by dsimp [A₀]; linarith
        exact hdiffNorm.trans hKle
      · have hz' : ‖iteratedFDeriv ℝ (n + 1 + 1)
            (D.shell.differential flavor) z‖ = 0 := by
          rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
          rw [show fderiv ℝ (⇑(D.shell.differential flavor)) =
            (fun _ => D.shell.differential flavor) by
              funext x
              exact (D.shell.differential flavor).fderiv]
          simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        simpa only [show n + 1 + 1 = n + 2 by omega, hz'] using (by positivity : (0 : ℝ) ≤ A₀)
  have hjets (u v : ℕ) :
      ‖shellMultiPartial l (u, v) q‖ ≤
        A₀ * 1 ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    have hn := shellMultiPartial_norm_le_iteratedFDeriv hU hlSmooth.contDiffOn q hmem u v
    have hfact : 1 ≤ (Nat.factorial (u + v) : ℝ) := by
      have hfactN : 1 ≤ Nat.factorial (u + v) :=
        Nat.succ_le_iff.mpr (Nat.factorial_pos _)
      exact_mod_cast hfactN
    have hbound' := hderiv q (hnormq.trans (by linarith)) (u + v)
    calc
      _ ≤ A₀ := hn.trans hbound'
      _ ≤ A₀ * 1 ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
        simp only [one_pow, mul_one]
        nlinarith [sq_nonneg ((Nat.factorial (u + v) : ℝ) - 1)]
  have hinv := shellMultiPartial_inverse_gevreyTwo hU hlSmooth.contDiffOn
    (fun _ hz => hz) q hmem (1 / 2) A₀ 1 (by norm_num) hA₀ zero_lt_one hlinlower hjets a b
  simpa [R₀] using hinv

/-- Uniform factorial-square coordinate jets for the normalized nonlinear-minus-linear adapted
symbol over the dressed family. -/
theorem DressedDispersionSourceFamilySmall.adaptedRescaledShellRemainderSymbol_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ y j flavor q a b,
      ‖shellMultiPartial
        (adaptedRescaledShellRemainderSymbol (F.adaptedShellData y) j flavor) (a, b) q‖ ≤
          C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨Ccut, Rcut, hCcut, hRcut, hcut⟩ :=
    F.adaptedRescaledShellCutoff_uniform_jets
  obtain ⟨Ce, Re, hCe, hRe, he⟩ := F.adaptedNormalizedRemainder_uniform_jets
  obtain ⟨Cd, Rd, hCd, hRd, hd⟩ :=
    F.adaptedNormalizedRescaledDispersion_inverse_uniform_jets
  obtain ⟨Cl, Rl, hCl, hRl, hl⟩ := F.adaptedLinearDispersion_inverse_uniform_jets
  let S := max (max Rcut Re) (max Rd Rl)
  have hS : 0 < S := by dsimp [S]; positivity
  have hRcutS : Rcut ≤ S := le_trans (le_max_left _ _) (le_max_left _ _)
  have hReS : Re ≤ S := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRdS : Rd ≤ S := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRlS : Rl ≤ S := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Ccut * (Ce * (Cd * Cl)), 8 * S, by positivity, by positivity, ?_⟩
  intro y j flavor q a b
  let D := F.adaptedShellData y
  let Ann := {z : ℝ × ℝ | 1 / 2 ≤ momentumNorm (D.A z) ∧ momentumNorm (D.A z) ≤ 2}
  by_cases hq : q ∈ Ann
  · have hball : ‖q‖ ≤ F.adaptedAnnulusRadius := by
      have hinv : ‖D.A.symm.toContinuousLinearMap‖ ≤
          2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ := by
        simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using
          dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F y
      have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        calc
          ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
          _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
            D.A.symm.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
            gcongr
            exact momentumProductNorm_le _
      dsimp [DressedDispersionSourceFamilySmall.adaptedAnnulusRadius]
      calc
        ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
          hqnorm.trans (mul_le_mul_of_nonneg_left hq.2 (norm_nonneg _))
        _ ≤ (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) * 2 :=
          mul_le_mul_of_nonneg_right hinv (by norm_num : (0 : ℝ) ≤ 2)
        _ ≤ 2 * max (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1 := by
          nlinarith [le_max_left (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1]
    let d := adaptedNormalizedRescaledDispersion D j flavor
    let l := linearDispersion D.shell flavor
    let e := normalizedRescaledDispersionRemainder D.shell j flavor
    let U := {z : ℝ × ℝ | d z ≠ 0 ∧ l z ≠ 0}
    have hdSmooth : ContDiff ℝ ∞ d := by
      change ContDiff ℝ ∞ (normalizedRescaledLocalDispersion D.shell j flavor)
      exact normalizedRescaledLocalDispersion_contDiff D.shell j flavor
    have hlSmooth : ContDiff ℝ ∞ l := (D.shell.differential flavor).contDiff
    have heSmooth : ContDiff ℝ ∞ e := normalizedRescaledDispersionRemainder_contDiff D.shell j flavor
    have hcutSmooth : ContDiff ℝ ∞ (fun z => (adaptedRescaledShellCutoff D j z : ℂ)) :=
      (adaptedRescaledShellCutoff_isGevreyTwo D 0).1
    have hU : IsOpen U := (isOpen_ne_fun hdSmooth.continuous continuous_const).inter
      (isOpen_ne_fun hlSmooth.continuous continuous_const)
    obtain ⟨δ, hδ, hdlower⟩ := F.adaptedNormalizedRescaledDispersion_uniform_lower
    have hqd : d q ≠ 0 := by
      change adaptedNormalizedRescaledDispersion D j flavor q ≠ 0
      exact norm_pos_iff.mp (hδ.trans_le (hdlower y j flavor q hq.1 hq.2))
    have hql : l q ≠ 0 := by
      change linearDispersion D.shell flavor q ≠ 0
      apply norm_pos_iff.mp
      rw [adaptedLinearDispersion_norm]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hq.1
    have hmem : q ∈ U := ⟨hqd, hql⟩
    have hdi : ContDiffOn ℝ ∞ (fun z => (d z)⁻¹) U :=
      hdSmooth.contDiffOn.inv (fun _ hz => hz.1)
    have hli : ContDiffOn ℝ ∞ (fun z => (l z)⁻¹) U :=
      hlSmooth.contDiffOn.inv (fun _ hz => hz.2)
    have hcutjet (u v : ℕ) : ‖shellMultiPartial
        (fun z => (adaptedRescaledShellCutoff D j z : ℂ)) (u, v) q‖ ≤
        Ccut * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hsource : ‖shellMultiPartial
          (fun z => (adaptedRescaledShellCutoff D j z : ℂ)) (u, v) q‖ ≤
          Ccut * Rcut ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
        simpa [adaptedRescaledShellCutoff, D] using hcut y j q u v
      have hrate : Rcut ^ (u + v) ≤ (4 * S) ^ (u + v) :=
        pow_le_pow_left₀ hRcut.le (by linarith [hRcutS, hS]) _
      exact hsource.trans (by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hCcut.le)
          (sq_nonneg (Nat.factorial (u + v) : ℝ)))
    have hejet (u v : ℕ) : ‖shellMultiPartial e (u, v) q‖ ≤
        Ce * (2 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hder := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        heSmooth.contDiffOn q (Set.mem_univ q) u v
      have hsource := he y j flavor q hball (u + v)
      have hrate : Re ^ (u + v) ≤ (2 * S) ^ (u + v) := by
        have hRe2S : Re ≤ 2 * S := by linarith [hReS, hS]
        exact pow_le_pow_left₀ hRe.le hRe2S _
      calc
        _ ≤ ‖iteratedFDeriv ℝ (u + v) e q‖ := hder
        _ ≤ Ce * Re ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := hsource
        _ ≤ Ce * (2 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrate hCe.le)
            (sq_nonneg (Nat.factorial (u + v) : ℝ))
    have hdjet (u v : ℕ) : ‖shellMultiPartial (fun z => (d z)⁻¹) (u, v) q‖ ≤
        Cd * S ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hh := hd y j flavor q hq.1 hq.2 u v
      change ‖shellMultiPartial (fun z =>
        (adaptedNormalizedRescaledDispersion D j flavor z)⁻¹) (u, v) q‖ ≤ _
      have hrate : Rd ^ (u + v) ≤ S ^ (u + v) :=
        pow_le_pow_left₀ hRd.le hRdS _
      calc
        _ ≤ Cd * Rd ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := hh
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hCd.le)
          (sq_nonneg (Nat.factorial (u + v) : ℝ))
    have hlj (u v : ℕ) : ‖shellMultiPartial (fun z => (l z)⁻¹) (u, v) q‖ ≤
        Cl * S ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hh := hl y j flavor q hq.1 hq.2 u v
      change ‖shellMultiPartial (fun z =>
        (linearDispersion D.shell flavor z)⁻¹) (u, v) q‖ ≤ _
      have hrate : Rl ^ (u + v) ≤ S ^ (u + v) :=
        pow_le_pow_left₀ hRl.le hRlS _
      calc
        _ ≤ Cl * Rl ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := hh
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hCl.le)
          (sq_nonneg (Nat.factorial (u + v) : ℝ))
    let i := fun z => (d z)⁻¹ * (l z)⁻¹
    have hi : ContDiffOn ℝ ∞ i U := hdi.mul hli
    have hijet (u v : ℕ) : ‖shellMultiPartial i (u, v) q‖ ≤
        (Cd * Cl) * (2 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      exact shellMultiPartial_mul_gevreyTwo_bound hU hdi hli q hmem Cd Cl S
        hCd.le hCl.le hS.le hdjet hlj u v
    let t := fun z => e z * i z
    have ht : ContDiffOn ℝ ∞ t U := heSmooth.contDiffOn.mul hi
    have htjet (u v : ℕ) : ‖shellMultiPartial t (u, v) q‖ ≤
        (Ce * (Cd * Cl)) * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hh := shellMultiPartial_mul_gevreyTwo_bound hU heSmooth.contDiffOn hi q hmem
        Ce (Cd * Cl) (2 * S) hCe.le (mul_nonneg hCd.le hCl.le) (by positivity)
        (fun u v => hejet u v) hijet u v
      simpa [t, show 2 * (2 * S) = 4 * S by ring] using hh
    let cutNeg := fun z => -(adaptedRescaledShellCutoff D j z : ℂ)
    have hcutNegContDiff : ContDiff ℝ ∞ cutNeg := by
      simpa [cutNeg] using hcutSmooth.neg
    have hcutNegSmooth : ContDiffOn ℝ ∞ cutNeg U := hcutNegContDiff.contDiffOn
    have hcutNegJet (u v : ℕ) : ‖shellMultiPartial cutNeg (u, v) q‖ ≤
        Ccut * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hneg : shellMultiPartial cutNeg (u, v) q = -shellMultiPartial
          (fun z => (adaptedRescaledShellCutoff D j z : ℂ)) (u, v) q := by
        rw [show cutNeg = -(fun z => (adaptedRescaledShellCutoff D j z : ℂ)) by rfl]
        simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
          ← infraredDirectionalJet_eq_partialY]
        simp only [infraredDirectionalJet_neg]
        rfl
      have hsource : ‖shellMultiPartial
          (fun z => (adaptedRescaledShellCutoff D j z : ℂ)) (u, v) q‖ ≤
          Ccut * Rcut ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
        simpa [adaptedRescaledShellCutoff, D] using hcut y j q u v
      calc
        _ = ‖shellMultiPartial
            (fun z => (adaptedRescaledShellCutoff D j z : ℂ)) (u, v) q‖ := by
          rw [hneg]
          simp
        _ ≤ Ccut * Rcut ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := hsource
        _ ≤ Ccut * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
          have hrate : Rcut ^ (u + v) ≤ (4 * S) ^ (u + v) :=
            pow_le_pow_left₀ hRcut.le (by linarith [hRcutS, hS]) _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrate hCcut.le)
            (sq_nonneg (Nat.factorial (u + v) : ℝ))
    have hprod := shellMultiPartial_mul_gevreyTwo_bound hU hcutNegSmooth ht q hmem
      Ccut (Ce * (Cd * Cl)) (4 * S) hCcut.le (by positivity) (by positivity)
      hcutNegJet htjet a b
    have hfactors := adaptedRescaledShellRemainderSymbol_partial_eq_taylor_factors
      D j flavor q hqd hql a b
    have hfun : (fun z => -(adaptedRescaledShellCutoff D j z : ℂ) *
        normalizedRescaledDispersionRemainder D.shell j flavor z *
        (adaptedNormalizedRescaledDispersion D j flavor z)⁻¹ *
        (linearDispersion D.shell flavor z)⁻¹) = fun z => cutNeg z * t z := by
      funext z
      dsimp [cutNeg, t, i, d, l, e]
      ring
    rw [hfactors, hfun]
    convert hprod using 1 <;> ring
  · have hclosed : IsClosed Ann := by
      have hc : Continuous (fun z : ℝ × ℝ => momentumNorm (D.A z)) := by
        unfold momentumNorm
        fun_prop
      exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hzero : adaptedRescaledShellRemainderSymbol D j flavor =ᶠ[𝓝 q]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with z hz
      have hc : adaptedRescaledShellCutoff D j z = 0 := by
        by_contra hn
        exact hz (adaptedRescaledShellCutoff_window D j z hn)
      rw [adaptedRescaledShellRemainderSymbol,
        adaptedRescaledShellMultiplier_eq_normalized,
        adaptedRescaledLinearShellMultiplier_eq_normalized]
      change (((adaptedRescaledShellCutoff D j z : ℝ) : ℂ) *
          (adaptedNormalizedRescaledDispersion D j flavor z)⁻¹ -
        ((adaptedRescaledShellCutoff D j z : ℝ) : ℂ) *
          (linearDispersion D.shell flavor z)⁻¹) /
          (infraredScale D.shell j : ℂ) = 0
      rw [hc]
      simp
    have hderiv : shellMultiPartial (adaptedRescaledShellRemainderSymbol D j flavor)
        (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hzero)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hderiv, norm_zero]
    positivity

end TiltedIsing.Impl.RG

