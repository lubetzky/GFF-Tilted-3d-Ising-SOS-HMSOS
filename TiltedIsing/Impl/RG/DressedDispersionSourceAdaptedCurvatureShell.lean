-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedLinearJets
public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
public import TiltedIsing.Impl.RG.RunningCurvatureClosedSupport
public import TiltedIsing.Impl.RG.RunningCurvatureFourier
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder

import Mathlib.Tactic

/-! # Adapted running-curvature shell factors

The common curvature comparison is formed on the actual elliptic annulus of `χ(A_y q)`.
The shell profile, tangent map, and Taylor remainder inherit common Gevrey bounds from the
source family (Lemma 5.20 [`lem:running-curvature`]; Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

/-- The closed annulus supporting the source's adapted rescaled shell cutoff. -/
@[expose] def dressedSourceAdaptedCurvatureAnnulus (D : AdaptedInfraredCutoffData) :
    Set (ℝ × ℝ) :=
  {q | 1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2}

theorem dressedSourceAdaptedCurvatureAnnulus_isClosed
    (D : AdaptedInfraredCutoffData) :
    IsClosed (dressedSourceAdaptedCurvatureAnnulus D) := by
  have hc : Continuous (fun q : ℝ × ℝ => momentumNorm (D.A q)) := by
    unfold momentumNorm
    fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

/-- The multiplier bounds required on each elliptic adapted annulus. -/
@[expose] def DressedSourceAdaptedMultiplierBounds
    (F : DressedDispersionSourceFamilySmall) (δ A R : ℝ)
    (a : DressedSourceParameter F.s₀.1 F.bStar → (ℝ × ℝ → ℂ)) : Prop :=
  (∀ y, ContDiff ℝ ∞ (a y)) ∧
  ∀ y q, q ∈ dressedSourceAdaptedCurvatureAnnulus (F.adaptedShellData y) →
    δ ≤ ‖a y q‖ ∧ ∀ u v,
      ‖shellMultiPartial (a y) (u, v) q‖ ≤
        A * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2

/-- The adapted normalized source factors for the full and linear reference propagators. -/
@[expose] noncomputable def dressedSourceAdaptedCurvatureShell
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2)
    (a : ℝ × ℝ → ℂ) (r : ℝ) : RunningCurvatureShell where
  cut := fun q => (adaptedRescaledShellCutoff D j q : ℂ)
  linear := fun q => a q * linearDispersion D.shell flavor q
  quadratic := normalizedRescaledDispersionRemainder D.shell j flavor
  ratio := r

/-- The reciprocal-comparison hypotheses with support and denominator control on the elliptic
annulus determined by the adapted coordinate map. -/
structure DressedSourceAdaptedCurvatureShellBounds
    (D : AdaptedInfraredCutoffData) (δ A B K R : ℝ)
    (S : RunningCurvatureShell) : Prop where
  cut_smooth : ContDiff ℝ ∞ S.cut
  linear_smooth : ContDiff ℝ ∞ S.linear
  quadratic_smooth : ContDiff ℝ ∞ S.quadratic
  cut_support : Function.support S.cut ⊆ dressedSourceAdaptedCurvatureAnnulus D
  cut_jets : ∀ q u v, ‖shellMultiPartial S.cut (u, v) q‖ ≤
    K * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2
  denominator : ∀ q ∈ dressedSourceAdaptedCurvatureAnnulus D,
    δ ≤ ‖S.linear q‖ ∧
    (∀ u v, ‖shellMultiPartial S.linear (u, v) q‖ ≤
      A * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2) ∧
    (∀ u v, ‖shellMultiPartial S.quadratic (u, v) q‖ ≤
      B * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2)
  ratio_nonneg : 0 ≤ S.ratio
  ratio_le_one : S.ratio ≤ 1
  ratio_small : S.ratio * B ≤ δ / 2

/-- The source's Gevrey and adapted-chart controls give one set of curvature shell constants
uniform over the moving parameter, shell, and flavor. The only history-dependent premise is the
source multiplier's nonvanishing and Gevrey bound on the adapted annulus. -/
theorem DressedDispersionSourceFamilySmall.adaptedCurvatureShell_uniform_bounds
    (F : DressedDispersionSourceFamilySmall) (δa Aa Ra : ℝ)
    (ha : 0 < δa) (hAa : 0 < Aa) (hRa : 0 < Ra)
    (a : DressedSourceParameter F.s₀.1 F.bStar → (ℝ × ℝ → ℂ))
    (haBounds : DressedSourceAdaptedMultiplierBounds F δa Aa Ra a) :
    ∃ δ A B K R : ℝ, 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < K ∧ 0 < R ∧
      ∀ y j flavor r, 0 ≤ r → r ≤ 1 → r * B ≤ δ / 2 →
        DressedSourceAdaptedCurvatureShellBounds (F.adaptedShellData y) δ A B K R
          (dressedSourceAdaptedCurvatureShell (F.adaptedShellData y) j flavor (a y) r) := by
  obtain ⟨Kcut, Rcut, hKcut, hRcut, hcut⟩ :=
    F.adaptedRescaledShellCutoff_uniform_jets
  obtain ⟨Alin, Rlin, hAlin, hRlin, hlin⟩ :=
    F.adaptedLinearDispersion_uniform_jets
  obtain ⟨Bquad, Rquad, hBquad, hRquad, hquad⟩ :=
    F.adaptedNormalizedRemainder_uniform_jets
  let δ := δa / 2
  let A := Aa * Alin
  let B := Bquad
  let K := Kcut
  let R := 2 * (Ra + Rlin + Rcut + Rquad + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; exact hBquad
  have hK : 0 < K := by dsimp [K]; exact hKcut
  have hR : 0 < R := by dsimp [R]; positivity
  have hRaR : Ra ≤ R := by dsimp [R]; linarith
  have hAlinR : Rlin ≤ R := by dsimp [R]; linarith
  have hRcutR : Rcut ≤ R := by dsimp [R]; linarith
  have hRquadR : Rquad ≤ R := by dsimp [R]; linarith
  refine ⟨δ, A, B, K, R, hδ, hA, hB, hK, hR, ?_⟩
  intro y j flavor r hr₀ hr₁ hr
  let D := F.adaptedShellData y
  let ann := dressedSourceAdaptedCurvatureAnnulus D
  have hcutSmooth : ContDiff ℝ ∞
      (fun q => (adaptedRescaledShellCutoff D j q : ℂ)) :=
    (adaptedRescaledShellCutoff_isGevreyTwo D j).1
  have hcutSupport : Function.support
      (fun q => (adaptedRescaledShellCutoff D j q : ℂ)) ⊆ ann := by
    intro q hq
    have hnonzero : adaptedRescaledShellCutoff D j q ≠ 0 :=
      Complex.ofReal_ne_zero.mp (Function.mem_support.mp hq)
    exact adaptedRescaledShellCutoff_window D j q
      hnonzero
  have hcutJets : ∀ q u v, ‖shellMultiPartial
      (fun q => (adaptedRescaledShellCutoff D j q : ℂ)) (u, v) q‖ ≤
        K * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    intro q u v
    have hh := hcut y j q u v
    dsimp [K] at hh ⊢
    exact hh.trans (by gcongr)
  have hlinearSmooth : ContDiff ℝ ∞
      (fun q => a y q * linearDispersion D.shell flavor q) :=
    (haBounds.1 y).mul (D.shell.differential flavor).contDiff
  have hqAnnulus : ∀ q, q ∈ ann → ‖q‖ ≤ F.adaptedAnnulusRadius := by
    intro q hq
    have hinv : ‖D.A.symm.toContinuousLinearMap‖ ≤
        2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ := by
      simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using
        dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F y
    have hnormNonneg : 0 ≤ momentumNorm (D.A q) := by
      unfold momentumNorm
      positivity
    have hcoefNonneg : 0 ≤ 2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ :=
      mul_nonneg (by norm_num) (inv_nonneg.mpr
        (dressedSourceAdaptedLinearLowerConstant_pos F).le)
    calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        calc
          ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
          _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
            D.A.symm.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
            gcongr
            exact momentumProductNorm_le _
      _ ≤ (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) * 2 :=
        mul_le_mul hinv hq.2 hnormNonneg hcoefNonneg
      _ ≤ F.adaptedAnnulusRadius := by
        dsimp [DressedDispersionSourceFamilySmall.adaptedAnnulusRadius]
        calc
          (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) * 2 =
              2 * (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) := by ring
          _ ≤ 2 * max (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hlinearJets : ∀ q ∈ ann, ∀ u v,
      ‖shellMultiPartial (fun z => a y z * linearDispersion D.shell flavor z)
        (u, v) q‖ ≤ A * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    intro q hq u v
    let S := Ra + Rlin + 1
    have hRaS : Ra ≤ S := by dsimp [S]; linarith
    have hRlinS : Rlin ≤ S := by dsimp [S]; linarith
    have hprod := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ
      (haBounds.1 y).contDiffOn (D.shell.differential flavor).contDiff.contDiffOn
      q (Set.mem_univ q) Aa Alin S hAa.le hAlin.le (by dsimp [S]; positivity)
      (fun i k => ((haBounds.2 y q hq).2 i k).trans (by
        have hpos : 0 ≤ (Nat.factorial (i + k) : ℝ) ^ 2 := sq_nonneg _
        gcongr))
      (fun i k => (hlin y flavor q (hqAnnulus q hq) i k).trans (by
        have hpos : 0 ≤ (Nat.factorial (i + k) : ℝ) ^ 2 := sq_nonneg _
        gcongr)) u v
    have hSR : 2 * S ≤ R := by dsimp [S, R]; linarith
    calc
      _ ≤ (Aa * Alin) * (2 * S) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := hprod
      _ ≤ A * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
        dsimp [A]
        gcongr
  have hquadSmooth : ContDiff ℝ ∞
      (normalizedRescaledDispersionRemainder D.shell j flavor) :=
    normalizedRescaledDispersionRemainder_contDiff D.shell j flavor
  have hquadJets : ∀ q ∈ ann, ∀ u v,
      ‖shellMultiPartial (normalizedRescaledDispersionRemainder D.shell j flavor)
        (u, v) q‖ ≤ B * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    intro q hq u v
    have hqball := hqAnnulus q hq
    have hcoord := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      hquadSmooth.contDiffOn q (Set.mem_univ q) u v
    have hh := hquad y j flavor q hqball (u + v)
    have hRle : Rquad ≤ R := hRquadR
    calc
      _ ≤ ‖iteratedFDeriv ℝ (u + v)
          (normalizedRescaledDispersionRemainder D.shell j flavor) q‖ := hcoord
      _ ≤ Bquad * Rquad ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by simpa [B] using hh
      _ ≤ B * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
        dsimp [B]
        gcongr
  have hlinearLower : ∀ q ∈ ann,
      δ ≤ ‖a y q * linearDispersion D.shell flavor q‖ := by
    intro q hq
    have ha' := (haBounds.2 y q hq).1
    have hnormL : ‖linearDispersion D.shell flavor q‖ = momentumNorm (D.A q) := by
      fin_cases flavor
      · exact D.linear_plus_norm q
      · change ‖linearDispersion D.shell 1 q‖ = momentumNorm (D.A q)
        rw [D.linear_minus_reflection q, norm_neg, norm_star]
        exact D.linear_plus_norm q
    rw [norm_mul, hnormL]
    dsimp [δ]
    have hhalf : (2 : ℝ)⁻¹ ≤ momentumNorm (D.A q) := by
      simpa [one_div] using hq.1
    exact mul_le_mul ha' hhalf (by positivity) (norm_nonneg _)
  refine {
    cut_smooth := hcutSmooth
    linear_smooth := hlinearSmooth
    quadratic_smooth := hquadSmooth
    cut_support := hcutSupport
    cut_jets := hcutJets
    denominator := ?_
    ratio_nonneg := hr₀
    ratio_le_one := hr₁
    ratio_small := hr }
  intro q hq
  exact ⟨hlinearLower q hq, hlinearJets q hq, hquadJets q hq⟩

end TiltedIsing.Impl.RG
