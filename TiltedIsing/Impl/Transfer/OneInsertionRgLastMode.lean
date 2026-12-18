-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
public import TiltedIsing.Impl.Transfer.WitnessLastModeMomentum
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # The single-insertion last-mode readout

See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The conditional assembly shares the zero-source
prefactor and action with the linear-in-insertion identity. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Lozenge Dimers Grassmann RG
open scoped Classical Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Data of the zero-source last-mode formula (Proposition 5.37 [`prop:last-mode-source-formula`])
at one torus and character. The deleted product here is evaluated at the
two selected points of the shifted grid. -/
structure WitnessLastModeZeroSource (T : RGTorusShape) (y : Fin 3 → ℂ)
    (Dk : FourierTorus → ℂ) (Δ Z₀ : ℂ) (ρ : ℝ) where
  plusZero : FourierTorus
  minusZero : FourierTorus
  zeros : ∀ k, Dk k = 0 ↔ k = plusZero ∨ k = minusZero
  plusMode : FourierTorus
  minusMode : FourierTorus
  plusMode_nearest : IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
    (rgKasteleynModeShift T y) plusZero plusMode
  minusMode_nearest : IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
    (rgKasteleynModeShift T y) minusZero minusMode
  modes_ne : plusMode ≠ minusMode
  prefactor : ℂ
  action : Algebra 2
  action_shape : ∃ aPlus aMinus v : ℂ,
    action = aPlus • pair 0 0 + aMinus • pair 1 1 + v • (pair 0 0 * pair 1 1)
  prefactor_formula : IsLastModePrefactor prefactor T.scale (rgTorusVolume T) Δ
    (deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk plusMode minusMode) ρ
  partition_formula : Z₀ = prefactor * berezin 2 (NormedSpace.exp action)

/-- The bounds obtained for the differentiated source flow along the fixed
zero-source matrices (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The data are the localized
endpoint trajectory, the forcing and the scalar shell contributions. -/
def WitnessEndpointFlowBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℕ → E →L[ℂ] E) (Γ force : ℕ → E) (scalar : ℕ → ℂ) (η C q : ℝ) : Prop :=
  ‖Γ 0‖ ≤ C * q ∧ ∀ j : ℕ,
    Γ (j + 1) = A j (Γ j) + force j ∧
    ‖force j‖ ≤ C * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) ∧
    ‖Γ j‖ ≤ C * q * (2 : ℝ) ^ (η * j) ∧
    ‖scalar j‖ ≤ C * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)

/-- The sum of absolute monomial coefficients on the last four generators
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
noncomputable def witnessLastModeAlgebraMass (R : Algebra 2) : ℝ :=
  ∑ U : Finset (Fin 4), ‖(monomialBasis 2).coord U R‖

/-- A fixed norm-equivalence constant from the four-generator basis. -/
noncomputable def witnessLastModeBasisMass : ℝ :=
  ∑ U : Finset (Fin 4), ‖monomialBasis 2 U‖

private theorem witnessLastModeBasisMass_nonneg : 0 ≤ witnessLastModeBasisMass :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_norm_le_algebraMass (R : Algebra 2) :
    ‖R‖ ≤ witnessLastModeBasisMass * witnessLastModeAlgebraMass R := by
  have hR : (∑ U, (monomialBasis 2).coord U R • monomialBasis 2 U) = R :=
    (monomialBasis 2).sum_repr R
  calc
    ‖R‖ = ‖∑ U, (monomialBasis 2).coord U R • monomialBasis 2 U‖ := by rw [hR]
    _ ≤ ∑ U, ‖(monomialBasis 2).coord U R‖ * ‖monomialBasis 2 U‖ := by
      simpa only [norm_smul] using
        (norm_sum_le (Finset.univ : Finset (Finset (Fin 4)))
          (fun U => (monomialBasis 2).coord U R • monomialBasis 2 U))
    _ ≤ ∑ U, witnessLastModeBasisMass * ‖(monomialBasis 2).coord U R‖ := by
      refine Finset.sum_le_sum fun U _ => ?_
      rw [mul_comm ‖(monomialBasis 2).coord U R‖]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun V _ => norm_nonneg (monomialBasis 2 V)) (Finset.mem_univ U))
        (norm_nonneg _)
    _ = _ := by rw [witnessLastModeAlgebraMass, Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_exp_norm_le (H : Algebra 2) (M : ℝ) (hM : ‖H‖ ≤ M) :
    ‖NormedSpace.exp H‖ ≤ Real.exp M := by
  have hHexp := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Algebra 2)) H
  have hMexp := congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := ℝ)) M
  rw [hHexp, Real.exp_eq_exp_ℝ, hMexp]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) H)).trans ?_
  apply (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) H).tsum_le_tsum _
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) M)
  intro j
  simp only [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le H j).trans
    (pow_le_pow_left₀ (norm_nonneg H) hM _)) (by positivity)

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the conditional unnormalized readout of
`lem:one-insertion-rg` (the proof of Lemma 5.47 [`lem:one-insertion-rg`]).
`data` is the formula at zero source for the same torus and character.
`hdet` is the two-sided deleted product comparison for its selected modes.
`hFlow` supplies the differentiated endpoint-flow bounds.
`hLast` takes those bounds and supplies the marked last-mode formula
with the same prefactor and action, as well as the scalar and remainder bounds.
The conclusion bounds the unnormalized coefficient of the insertion by
a constant times `q` times the pinned normalization. -/
theorem oneInsertionCoefficient_le_of_endpointFlow_and_torusLastMode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : RGTorusShape} {Dk : FourierTorus → ℂ}
    {y : Fin 3 → ℂ} {Δ Z₀ Z₁ : ℂ} {ρ : ℝ}
    (data : WitnessLastModeZeroSource T y Dk Δ Z₀ ρ)
    (A : ℕ → E →L[ℂ] E) (Γ force : ℕ → E) (scalar : ℕ → ℂ) (η Cflow : ℝ)
    (q κ Cmark Cdet M : ℝ) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hCmark : 0 ≤ Cmark) (hCdet : 0 < Cdet) (hH : ‖data.action‖ ≤ M)
    (hdet :
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        Dk data.plusMode data.minusMode
      let scale := ((T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk))
      Cdet⁻¹ * scale ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * scale)
    (hFlow : WitnessEndpointFlowBounds A Γ force scalar η Cflow q)
    (hLast : WitnessEndpointFlowBounds A Γ force scalar η Cflow q →
      ∃ Cq : ℂ, ∃ Rq : Algebra 2,
        Z₁ = data.prefactor * berezin 2 (NormedSpace.exp data.action *
          (algebraMap ℂ (Algebra 2) Cq + Rq)) ∧
        ‖Cq‖ ≤ Cmark * q ∧ witnessLastModeAlgebraMass Rq ≤ Cmark * q * (T.scale : ℝ) ^ (-κ) ∧
        (∀ U : Finset (Fin 4), (monomialBasis 2).coord U Rq ≠ 0 → U.card = 2 ∨ U.card = 4)) :
    ‖Z₁‖ ≤ (Cdet * Real.exp ρ * ‖(berezin 2).toContinuousLinearMap‖ *
      Real.exp M * ((1 + witnessLastModeBasisMass) * Cmark)) * q * rgDeletedDeterminantNormalization T Dk Δ := by
  obtain ⟨Cq, Rq, heq, hCq, hRq, _⟩ := hLast hFlow
  have hP := (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
    hdet.1 hdet.2 data.prefactor_formula).2
  have hscale : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hscaleκ : (T.scale : ℝ) ^ (-κ) ≤ 1 := by
    rw [← Real.rpow_zero (T.scale : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hscale (by linarith)
  have hR : ‖Rq‖ ≤ witnessLastModeBasisMass * (Cmark * q) :=
    (lastMode_norm_le_algebraMass Rq).trans (mul_le_mul_of_nonneg_left
      (hRq.trans (mul_le_of_le_one_right (by positivity) hscaleκ)) witnessLastModeBasisMass_nonneg)
  have hsum : ‖algebraMap ℂ (Algebra 2) Cq + Rq‖ ≤ ((1 + witnessLastModeBasisMass) * Cmark) * q := by
    refine (norm_add_le _ _).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
    calc
      ‖Cq‖ + ‖Rq‖ ≤ Cmark * q + witnessLastModeBasisMass * (Cmark * q) := add_le_add hCq hR
      _ = _ := by ring
  let B := (berezin 2).toContinuousLinearMap
  rw [heq, norm_mul]
  change ‖data.prefactor‖ * ‖B (NormedSpace.exp data.action *
    (algebraMap ℂ (Algebra 2) Cq + Rq))‖ ≤ _
  calc
    _ ≤ ‖data.prefactor‖ * (‖B‖ * (‖NormedSpace.exp data.action‖ *
        ‖algebraMap ℂ (Algebra 2) Cq + Rq‖)) := by
      exact mul_le_mul_of_nonneg_left
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _)
    _ ≤ (Cdet * Real.exp ρ * deletedDeterminantNormalization (rgTorusVolume T)
        (dispersionPressure Dk) Δ) * (‖B‖ * (Real.exp M * (((1 + witnessLastModeBasisMass) * Cmark) * q))) := by
      exact mul_le_mul hP
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (lastMode_exp_norm_le _ _ hH) hsum (norm_nonneg _) (Real.exp_nonneg _))
          (norm_nonneg _))
        (by have := witnessLastModeBasisMass_nonneg; positivity)
        (mul_nonneg (mul_nonneg hCdet.le (Real.exp_nonneg _))
          (deletedDeterminantNormalization_pos _ _ _).le)
    _ = _ := by unfold rgDeletedDeterminantNormalization; ring

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the conditional uniform estimate
`eq:one-insertion-unnormalized` (Lemma 5.47 [`lem:one-insertion-rg`]).
The hypotheses supply the common zero-source last-mode data and the
two-sided deleted determinant comparison, followed by the differentiated
endpoint-flow and torus last-mode statements for each balanced insertion.
The formula for that insertion uses the prefactor and action of the
actual zero-source integral. The constants precede temperature, torus,
character and the balanced (Q) of anchored norm at most (q).
The conclusion is the unnormalized estimate, including singular unit
characters. -/
theorem oneInsertionRgBound_of_endpointFlow_and_torusLastMode
    {Ξ : Type} [TopologicalSpace Ξ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (cutOf : RgCutoffFamily Ξ) (a c ρ M Cdet Cmark Cflow κ : ℝ)
    (hc : 0 < c) (hCdet : 0 < Cdet) (hCmark : 0 ≤ Cmark) (hκ : 0 ≤ κ)
    (hinputs : ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
      ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) →
      ∀ w ∈ K, ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
      let v := w.toLiquidHoneycombWeights
      let cut := cutOf β ξ T v y
      ∃ data : WitnessLastModeZeroSource T y (Dsp β ξ v) (Δ β ξ v)
          (firstIntegratedInsertionBerezin D β ξ T hT cut.cutoff y 1) ρ,
      ∃ (A : ℕ → E →L[ℂ] E) (η : ℝ),
        ‖data.action‖ ≤ M ∧
        (let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (Dsp β ξ v) data.plusMode data.minusMode
         let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure (Dsp β ξ v))
         Cdet⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * S) ∧
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ) (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y))),
          HasBalancedSingleInsertionRepresentative cut y a c x Q q →
          ∃ (Γ force : ℕ → E) (scalar : ℕ → ℂ),
            WitnessEndpointFlowBounds A Γ force scalar η Cflow q ∧
            (WitnessEndpointFlowBounds A Γ force scalar η Cflow q →
              ∃ Cq : ℂ, ∃ Rq : Algebra 2,
                firstIntegratedInsertionBerezin D β ξ T hT cut.cutoff y Q =
                  data.prefactor * berezin 2 (NormedSpace.exp data.action *
                    (algebraMap ℂ (Algebra 2) Cq + Rq)) ∧
                ‖Cq‖ ≤ Cmark * q ∧ witnessLastModeAlgebraMass Rq ≤ Cmark * q * (T.scale : ℝ)^(-κ) ∧
                (∀ U : Finset (Fin 4), (monomialBasis 2).coord U Rq ≠ 0 → U.card = 2 ∨ U.card = 4))) :
    OneInsertionRgBound D K Dsp Δ cutOf a c := by
  let B := Cdet * Real.exp ρ * ‖(berezin 2).toContinuousLinearMap‖ * Real.exp M * ((1 + witnessLastModeBasisMass) * Cmark)
  have hB : 0 ≤ B := by
    have := witnessLastModeBasisMass_nonneg
    dsimp only [B]
    positivity
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [hinputs] with β hβinputs hβ
  obtain ⟨N, hN⟩ := hβinputs hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hNT w hw y hy x q Q hQ
  obtain ⟨data, A, η, hH, hdet, hlocal⟩ := hN ξ hξ T hT hNT w hw y hy
  obtain ⟨Γ, force, scalar, hFlow, hLast⟩ := hlocal x q Q hQ
  have hq : 0 ≤ q := by
    obtain ⟨d, out, k, _, _, hn⟩ := hQ
    have hnonneg : 0 ≤ singleInsertionNorm out a c x k := by
      unfold singleInsertionNorm
      positivity
    exact hnonneg.trans hn
  refine (oneInsertionCoefficient_le_of_endpointFlow_and_torusLastMode data A Γ force scalar η Cflow
    q κ Cmark Cdet M hq hκ hCmark hCdet hH hdet hFlow hLast).trans ?_
  have hM := (rgDeletedDeterminantNormalization_pos T (Dsp β ξ w.toLiquidHoneycombWeights)
    (Δ β ξ w.toLiquidHoneycombWeights)).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hq) hM

end TiltedIsing.Impl.Transfer
