-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import Mathlib.Tactic

/-! # Uniform readout of one localized insertion in the matched flow -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter RG Lozenge Grassmann
open scoped Classical FirstSourceGaussianBanach

/-- The unnormalized conclusion of Lemma 5.47 [`lem:one-insertion-rg`] at the matched
first integration, over the specified weight set (Lemma 5.47 [`lem:one-insertion-rg`]). -/
def OneInsertionMovingBound {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
    (Δ : (w : K) → ℝ → Ξ →
      DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar → ℂ)
    (a c : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
    ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
    ∀ (w : K) (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
      (y : Fin 3 → ℂ), IsUnitTwist y →
    ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
      (Q : WitnessMovingRetainedAlgebra T y (family w) z),
      HasBalancedMovingInsertionRepresentative (cut w) y (family w) z a c x Q q →
      ‖witnessMovingUnnormalizedInsertion D β ξ T hT (cut w).cutoff.weights y (family w) z Q‖ ≤
        C * q * rgDeletedDeterminantNormalization T
          (rgDressedFourierDispersion (sourceFastSetup (family w) z)) (Δ w β ξ z)

set_option backward.isDefEq.respectTransparency false in
/-- Conditional assembly of eq. (5.62) [`eq:one-insertion-unnormalized`], Lemma 5.47 [`lem:one-insertion-rg`].
The last-mode formula for each normalized insertion uses the same prefactor,
action, dressed symbol and deleted modes as the actual zero-source evaluation.
The affine recursion has causal memory. Its coefficients are fixed before the
insertion and its support are quantified. -/
theorem oneInsertionMovingBound_of_endpointFlow_and_torusLastMode
    {Ξ : Type} [TopologicalSpace Ξ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
    (Δ : (w : K) → ℝ → Ξ →
      DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar → ℂ)
    (a c ρ M Cdet Cmark Cflow κ : ℝ)
    (hc : 0 < c) (hCdet : 0 < Cdet) (hCmark : 0 ≤ Cmark) (hκ : 0 ≤ κ)
    (hinputs : ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
      ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : K) (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
        (y : Fin 3 → ℂ), IsUnitTwist y →
        let Z := witnessMovingUnnormalizedInsertion D β ξ T hT (cut w).cutoff.weights y (family w) z
        let Dk := rgDressedFourierDispersion (sourceFastSetup (family w) z)
        ∃ data : WitnessLastModeZeroSource T y Dk (Δ w β ξ z) (Z 1) ρ,
        ∃ (ζ : ℕ → ℂ) (memory : ℕ → ℕ → E →L[ℂ] E) (η : ℝ),
          ‖data.action‖ ≤ M ∧
          (let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            Dk data.plusMode data.minusMode
           let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
           Cdet⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * S) ∧
          ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
            (Q : WitnessMovingRetainedAlgebra T y (family w) z),
            HasBalancedMovingInsertionRepresentative (cut w) y (family w) z a c x Q q →
            ∃ (Γ force : ℕ → E) (scalar : ℕ → ℂ),
              WitnessEndpointAffineFlowBounds ζ memory Γ force scalar η Cflow q ∧
              (WitnessEndpointAffineFlowBounds ζ memory Γ force scalar η Cflow q →
                ∃ Cq : ℂ, ∃ Rq : Algebra 2,
                  Z Q = data.prefactor * berezin 2 (NormedSpace.exp data.action *
                    (algebraMap ℂ (Algebra 2) Cq + Rq)) ∧
                  ‖Cq‖ ≤ Cmark * q ∧
                  witnessLastModeAlgebraMass Rq ≤ Cmark * q * (T.scale : ℝ)^(-κ) ∧
                  (∀ U : Finset (Fin 4), (monomialBasis 2).coord U Rq ≠ 0 → U.card = 2 ∨ U.card = 4))) :
    OneInsertionMovingBound D K family cut Δ a c := by
  let B := Cdet * Real.exp ρ * ‖(berezin 2).toContinuousLinearMap‖ *
    Real.exp M * ((1 + witnessLastModeBasisMass) * Cmark)
  have hB : 0 ≤ B := by
    have hb : 0 ≤ witnessLastModeBasisMass := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    dsimp only [B]
    positivity
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [hinputs] with β hβinputs hβ
  obtain ⟨N, hN⟩ := hβinputs hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hNT w z y hy x q Q hQ
  obtain ⟨data, ζ, memory, η, hH, hdet, hlocal⟩ := hN ξ hξ T hT hNT w z y hy
  obtain ⟨Γ, force, scalar, hFlow, hLast⟩ := hlocal x q Q hQ
  have hq : 0 ≤ q := by
    obtain ⟨d, out, kernel, _, _, hn⟩ := hQ
    have hnonneg : 0 ≤ singleInsertionNorm out a c x kernel := by
      unfold singleInsertionNorm
      positivity
    exact hnonneg.trans hn
  have h := witnessMovingInsertionCoefficient_le_of_endpointFlow_and_torusLastMode
    D β ξ T hT (cut w) y (family w) z Q data ζ memory Γ force scalar η Cflow q κ Cmark Cdet M
    hq hκ hCmark hCdet hH hdet hFlow hLast
  have hM := (rgDeletedDeterminantNormalization_pos T
    (rgDressedFourierDispersion (sourceFastSetup (family w) z)) (Δ w β ξ z)).le
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hq) hM)

end TiltedIsing.Impl.Transfer
end
