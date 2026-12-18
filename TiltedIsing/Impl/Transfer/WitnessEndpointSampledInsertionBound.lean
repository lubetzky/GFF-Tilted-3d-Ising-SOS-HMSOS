-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingOneInsertionBound
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # Unnormalized insertion bounds from the sampled terminal response -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter RG Lozenge Grassmann
open scoped Classical RG.FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The stopped marked response, evaluated with the
zero-source prefactor and action, gives an unnormalized estimate at
the zero-source normalization. This is valid even when the Berezin
integral of the unmarked action is zero. -/
theorem witnessInsertionCoefficient_le_of_stoppedReadout
    {P Z : ℂ} {H R : Algebra 2} {a : ℂ} {S Cpref M Cmark q : ℝ}
    (hS : 0 ≤ S) (hPref : ‖P‖ ≤ Cpref * S) (hCpref : 0 ≤ Cpref)
    (hH : ‖H‖ ≤ M)
    (ha : ‖a‖ ≤ Cmark * q) (hR : witnessLastModeAlgebraMass R ≤ Cmark * q)
    (hZ : Z = P * berezin 2 (NormedSpace.exp H * (algebraMap ℂ (Algebra 2) a + R))) :
    ‖Z‖ ≤ (Cpref * ‖(berezin 2).toContinuousLinearMap‖ * Real.exp M *
      ((1 + witnessLastModeBasisMass) * Cmark)) * q * S := by
  let B := (berezin 2).toContinuousLinearMap
  let A := algebraMap ℂ (Algebra 2) a + R
  have hBasis : 0 ≤ witnessLastModeBasisMass := witnessLastModeBasisMass_nonneg
  have hA : ‖A‖ ≤ (1 + witnessLastModeBasisMass) * Cmark * q := by
    refine (norm_add_le _ _).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
    calc
      ‖a‖ + ‖R‖ ≤ Cmark * q + witnessLastModeBasisMass * (Cmark * q) :=
        add_le_add ha ((lastMode_norm_le_algebraMass R).trans
          (mul_le_mul_of_nonneg_left hR hBasis))
      _ = _ := by ring
  rw [hZ, norm_mul]
  change ‖P‖ * ‖B (NormedSpace.exp H * A)‖ ≤ _
  have hEval : ‖B (NormedSpace.exp H * A)‖ ≤ ‖B‖ *
      (Real.exp M * ((1 + witnessLastModeBasisMass) * Cmark * q)) :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans
        (mul_le_mul (lastMode_exp_norm_le H M hH) hA (norm_nonneg _) (Real.exp_nonneg _)))
      (norm_nonneg _))
  exact (mul_le_mul hPref hEval (norm_nonneg _) (mul_nonneg hCpref hS)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Once the sampled stop supplies
its marked response, the uniform unnormalized bound takes only the
actual stopped response and the shared zero-source estimates. The
constants precede the temperature, and the size cutoff precedes the
torus, weight, twist, anchor and insertion. -/
theorem oneInsertionMovingBound_of_stoppedReadout
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
    (Δ : (w : K) → ℝ → Ξ →
      DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar → ℂ)
    (a c ρ M Cdet Cmark : ℝ) (hc : 0 ≤ c) (hCdet : 0 < Cdet) (hCmark : 0 ≤ Cmark)
    (hinputs : ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
      ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : K) (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
        (y : Fin 3 → ℂ), IsUnitTwist y →
        let Z := witnessMovingUnnormalizedInsertion D β ξ T hT (cut w).cutoff.weights y (family w) z
        let Dk := rgDressedFourierDispersion (sourceFastSetup (family w) z)
        ∃ data : WitnessLastModeZeroSource T y Dk (Δ w β ξ z) (Z 1) ρ,
          ‖data.action‖ ≤ M ∧
          (let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            Dk data.plusMode data.minusMode
           let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
           Cdet⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * S) ∧
          ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
            (Q : WitnessMovingRetainedAlgebra T y (family w) z),
            HasBalancedMovingInsertionRepresentative (cut w) y (family w) z a c x Q q →
            ∃ b : ℂ, ∃ R : Algebra 2,
              Z Q = data.prefactor * berezin 2 (NormedSpace.exp data.action *
                (algebraMap ℂ (Algebra 2) b + R)) ∧
              ‖b‖ ≤ Cmark * q ∧
              witnessLastModeAlgebraMass R ≤ Cmark * q * (T.scale : ℝ) ^ (-(1 / 2 : ℝ))) :
    OneInsertionMovingBound D K family cut Δ a c := by
  let Cpref := Cdet * Real.exp ρ
  let B := Cpref * ‖(berezin 2).toContinuousLinearMap‖ * Real.exp M *
    ((1 + witnessLastModeBasisMass) * Cmark)
  have hCpref : 0 ≤ Cpref := mul_nonneg hCdet.le (Real.exp_nonneg _)
  have hB : 0 ≤ B := by
    have hBasis : 0 ≤ witnessLastModeBasisMass := witnessLastModeBasisMass_nonneg
    dsimp only [B]
    positivity
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [hinputs] with β hβ hmem
  obtain ⟨N, hN⟩ := hβ hmem
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hsize w z y hy x q Q hQ
  obtain ⟨data, hH, hdet, hmarked⟩ := hN ξ hξ T hT hsize w z y hy
  obtain ⟨b, R, hEq, hb, hR⟩ := hmarked x q Q hQ
  have hq : 0 ≤ q := by
    obtain ⟨n, out, kernel, _, _, hn⟩ := hQ
    exact (show 0 ≤ singleInsertionNorm out a c x kernel by unfold singleInsertionNorm; positivity).trans hn
  let S := rgDeletedDeterminantNormalization T
    (rgDressedFourierDispersion (sourceFastSetup (family w) z)) (Δ w β ξ z)
  have hS : 0 ≤ S := (rgDeletedDeterminantNormalization_pos _ _ _).le
  have hPref : ‖data.prefactor‖ ≤ Cpref * S :=
    (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
      hdet.1 hdet.2 data.prefactor_formula).2
  have hT₁ : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hdecay : (T.scale : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_zero (T.scale : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hT₁ (by norm_num)
  have hR' := hR.trans (mul_le_of_le_one_right (mul_nonneg hCmark hq) hdecay)
  have hbound := witnessInsertionCoefficient_le_of_stoppedReadout
    hS hPref hCpref hH hb hR' hEq
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hq) hS)

end TiltedIsing.Impl.Transfer
