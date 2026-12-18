-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingVacuum
public import TiltedIsing.Impl.Transfer.LastModeActiveShellAbsorption
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumHistory
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import TiltedIsing.Impl.Grassmann.Relabel
import TiltedIsing.Impl.RG.DiracParityBerezinChange
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import TiltedIsing.Impl.RG.TruncatedExpectationIndependentFunctional
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # The causal shell history of the actual discarded moment -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers Grassmann

private theorem lastMode_movingDensity_map_diagonal {n : ℕ} (t : ℂ) (ht : t ≠ 0)
    (d : Fin n → ℂ) (X : Algebra n) :
    movingSlowGaussianDensity (Matrix.diagonal fun i => t ^ 2 * d i) X =
      movingSlowGaussianDensity (Matrix.diagonal d)
        (ExteriorAlgebra.map ((t⁻¹ : ℂ) • LinearMap.id) X) := by
  let e := lastMode_generatorChange (Equiv.refl (Fin n)) t t ht ht
  have he (i : Fin n) := lastMode_generatorChange_spec (Equiv.refl (Fin n)) t t ht ht i
  have hlinear : e.toLinearMap = t • LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro k
    obtain ⟨i, rfl⟩ := (colorSumEquiv n).surjective k
    cases i with
    | inl i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change e (blackVector i) = t • blackVector i
      exact (he i).1
    | inr i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change e (whiteVector i) = t • whiteVector i
      exact (he i).2
  have hmap := lastMode_map_diagonalExp e (Equiv.refl (Fin n)) t t he d
  rw [hlinear, ← pow_two] at hmap
  simp only [Equiv.refl_symm, Equiv.refl_apply] at hmap
  have hcancel :
      ExteriorAlgebra.map (t • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
        (ExteriorAlgebra.map ((t⁻¹ : ℂ) • LinearMap.id) X) = X := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hcomp :
        (t • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)).comp
          ((t⁻¹ : ℂ) • LinearMap.id) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [hcomp, ExteriorAlgebra.map_id]
    rfl
  let Y := ExteriorAlgebra.map ((t⁻¹ : ℂ) • LinearMap.id) X
  have hdet : (Matrix.diagonal fun i => t ^ 2 * d i).det =
      (t ^ 2) ^ n * (Matrix.diagonal d).det := by
    simp only [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hdet' := lastMode_coordinateDeterminant e (Equiv.refl (Fin n)) t t he
  rw [hlinear, ← pow_two] at hdet'
  have hnum : berezin n (X * bilinearExp n (Matrix.diagonal fun i => t ^ 2 * d i)) =
      (t ^ 2) ^ n * berezin n (Y * bilinearExp n (Matrix.diagonal d)) := by
    rw [← hdet', ← diracBerezin_map_linear, map_mul (ExteriorAlgebra.map _),
      hmap, show ExteriorAlgebra.map (t • LinearMap.id) Y = X from hcancel]
  unfold movingSlowGaussianDensity
  rw [hnum, hdet]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ ht))

/-- Express the compensated first polynomial on the actual discarded positive
cutoff carrier in the original field units of the matched shell. -/
@[expose] noncomputable def LastModeMovingCoordinates.discardedInitial
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F) : Algebra S.discarded :=
  ExteriorAlgebra.map ((S.scale⁻¹ : ℂ) • LinearMap.id) (S.discardedInteraction D β ξ hT w F A)

/-- The discarded zero-source moment is a Gaussian on the matched outer shell
in the original Fourier field units (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingDiscardedMoment_eq_initial_of_profile
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori}
    {w : LiquidHoneycombWeights} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi) :
    ∃ ω : Fin S.discarded → Fin 2,
      let q j := physicalTorusChartDifference (S.discardedMomentum j) (M.infrared.shell.p (ω j))
      (∀ j, 0 < adaptedInfraredCutoff M.infrared 0 (q j)) ∧
      S.discardedMoment D β ξ hT w F 0 =
        movingSlowGaussianDensity (movingSlowQuadraticKernel
          (fun j => localDispersion M.infrared.shell (ω j) (q j))
          (fun j => (adaptedInfraredCutoff M.infrared 0 (q j) : ℂ)))
          (S.discardedInitial D β ξ hT w F 0) := by
  obtain ⟨ω, hpos, hmoment⟩ := lastMode_movingDiscardedMoment_eq_outerShell_of_profile
    (D := D) (ξ := ξ) (hT := hT) S F hP hχ
  refine ⟨ω, hpos, hmoment.trans ?_⟩
  simp only [movingSlowQuadraticKernel, mul_div_assoc, LastModeMovingCoordinates.discardedInitial]
  exact lastMode_movingDensity_map_diagonal S.scale S.scale_ne _ _

/-- A mode discarded by nearest-mode selection cannot be at a Fermi center. -/
theorem lastMode_discardedChartDifference_ne_zero
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {T : RGTorusShape} {y : Fin 3 → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (S : LastModeMovingCoordinates T y)
    (hNear : ∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω))
    (i : Fin S.discarded) (ω : Fin 2) :
    physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p ω) ≠ 0 := by
  intro hq
  let k := S.discardedMomentum i
  let p := M.infrared.shell.p ω
  obtain ⟨a, b, hperiod⟩ := physicalTorusChartDifference_reconstruct_shell k p
  rw [show physicalTorusChartDifference k p = 0 from hq, add_zero] at hperiod
  have hp : rgFourierProjection k = rgFourierProjection p := by
    have h (m : ℤ) : ((2 * Real.pi * (m : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [show 2 * Real.pi * (m : ℝ) = m • (2 * Real.pi) by rw [zsmul_eq_mul, mul_comm],
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [hperiod]
    apply Prod.ext <;> simp [rgFourierProjection, h]
  have hg := torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T y
    ((torusFirstStepCharacterModeIndex T).symm (S.order (Fin.castAdd 2 i)).val)
  have hs : S.mode ω = rgFourierProjection k := by
    have hle := (hNear ω).2 (rgFourierProjection k) hg
    change dist (S.mode ω) (rgFourierProjection p) ≤
      dist (rgFourierProjection k) (rgFourierProjection p) at hle
    rw [← hp, dist_self] at hle
    exact dist_le_zero.mp hle
  have hmode (j : Fin 2) : S.mode j = rgFourierProjection
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded j)).val)) := by
    simp only [LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
      Equiv.symm_apply_apply]
  rw [hmode ω] at hs
  have hi := (lastMode_actualMomentum_injective T y) hs
  have horder := S.order.injective
    (Subtype.ext ((torusFirstStepCharacterModeIndex T).symm.injective hi))
  have hval := congrArg Fin.val horder
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

private theorem lastMode_outerRelativeBound
    (D : AdaptedInfraredCutoffData) (z : ℝ) (ω : Fin 2) (q : ℝ × ℝ) (hq : q ≠ 0)
    (hχ : 0 < adaptedInfraredCutoff D 0 q)
    (hz : |z| * ‖D.shell.differential ω‖ <
      shellLocalConstant D.shell.toShellDispersionData ω) :
    ‖(z : ℂ) * (adaptedInfraredCutoff D 0 q : ℂ) * linearDispersion D.shell ω q‖ <
      ‖localDispersion D.shell ω q‖ := by
  let s := infraredScale D.shell 0
  have hs : 0 < s := by simpa [s, infraredScale] using D.shell.dStar.property
  let u := s⁻¹ • q
  have hu : momentumNorm (D.A u) < 2 := by
    by_contra! hu
    exact hχ.ne' (D.shell.chi_zero _ hu)
  have hqnorm : ‖q‖ ≤ 2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ := by
    have hq_eq : q = s • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hu_norm : ‖u‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 := by
      calc
        ‖u‖ = ‖D.A.symm (D.A u)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A u‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
          mul_le_mul_of_nonneg_left ((momentumProductNorm_le _).trans hu.le) (norm_nonneg _)
    rw [hq_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hs_eq : s = D.shell.dStar.1 := by simp [s, infraredScale]
    rw [hs_eq]
    calc
      _ ≤ D.shell.dStar.1 * (‖D.A.symm.toContinuousLinearMap‖ * 2) :=
        mul_le_mul_of_nonneg_left hu_norm D.shell.dStar.property.le
      _ = _ := by ring
  have hmargin : 2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ <
      shellLocalRadius D.shell.toShellDispersionData ω := by
    fin_cases ω
    · exact D.adapted_chart_margin.trans_le (min_le_left _ _)
    · exact D.adapted_chart_margin.trans_le (min_le_right _ _)
  have hball := Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hqnorm.trans_lt hmargin :
    dist q 0 < shellLocalRadius D.shell.toShellDispersionData ω)
  have hlocal := ((shellLocalRadius_spec D.shell.toShellDispersionData ω).2.2 q hball).1
  have hcut_le : adaptedInfraredCutoff D 0 q ≤ 1 := (infraredCutoff_value_bounds _ _).2
  have hlin : ‖linearDispersion D.shell ω q‖ ≤
      ‖D.shell.differential ω‖ * momentumNorm q :=
    ((D.shell.differential ω).le_opNorm q).trans
      (mul_le_mul_of_nonneg_left (momentumProductNorm_le q) (norm_nonneg _))
  have hqpos : 0 < momentumNorm q := (norm_pos_iff.mpr hq).trans_le (momentumProductNorm_le q)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hχ]
  calc
    _ ≤ |z| * (1 : ℝ) * (‖D.shell.differential ω‖ * momentumNorm q) := by
      gcongr
    _ = (|z| * ‖D.shell.differential ω‖) * momentumNorm q := by ring
    _ < shellLocalConstant D.shell.toShellDispersionData ω * momentumNorm q :=
      mul_lt_mul_of_pos_right hz hqpos
    _ ≤ _ := hlocal

private theorem lastMode_activeCutoff_norm
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (hχ : adaptedInfraredCutoff D j q ≠ 0) :
    ‖q‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by exact div_pos D.shell.dStar.property (by positivity)
  let u := s⁻¹ • q
  have hu : momentumNorm (D.A u) < 2 := by
    by_contra! hu
    exact hχ (D.shell.chi_zero _ hu)
  have heq : q = s • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hnorm : ‖u‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 := by
    calc
      ‖u‖ = ‖D.A.symm (D.A u)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A u‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((momentumProductNorm_le _).trans hu.le) (norm_nonneg _)
  calc
    ‖q‖ = s * ‖u‖ := by rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    _ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * 2) := mul_le_mul_of_nonneg_left hnorm hs.le
    _ = _ := by dsimp [s]; ring

/-- Small normalization ratios bound the quadratic denominators below
on the full active cutoff away from its center (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
For a normalization close to one, compare to the dressed dispersion
using the chart margin. At later scales, compare to the linear part using
the quadratic Taylor bound and the small ratio of the scale to `Z_j`. -/
theorem lastMode_activeDenominator_lower_of_smallHistory (D : AdaptedInfraredCutoffData) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < c ∧ (∀ ω, 4 * ε * ‖D.shell.differential ω‖ ≤ c) ∧
      ∀ (z Z : ℕ → ℝ), Z 0 = 1 →
      (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ j, (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (ω : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D j q ≠ 0 →
      ∀ a : ℝ, |a| ≤ ε →
        c * Z j * momentumNorm q ≤
          ‖(Z j : ℂ) * (1 + (a : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) *
            linearDispersion D.shell ω q +
            (localDispersion D.shell ω q - linearDispersion D.shell ω q)‖ := by
  obtain ⟨A, hA, hTaylor⟩ := localDispersion_sub_linear_uniform_quadratic D.shell
  let cω := shellLocalConstant D.shell.toShellDispersionData
  let c := min (cω 0) (cω 1)
  have hc : 0 < c := lt_min
    (shellLocalRadius_spec _ 0).2.1 (shellLocalRadius_spec _ 1).2.1
  have hcc (ω : Fin 2) : c ≤ cω ω := by
    fin_cases ω
    · exact min_le_left _ _
    · exact min_le_right _ _
  let B := ‖D.shell.differential 0‖ + ‖D.shell.differential 1‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hBB (ω : Fin 2) : ‖D.shell.differential ω‖ ≤ B := by
    fin_cases ω <;> dsimp [B] <;>
      linarith [norm_nonneg (D.shell.differential 0), norm_nonneg (D.shell.differential 1)]
  let K := 2 * Real.sqrt 2 * (‖D.A.symm.toContinuousLinearMap‖ + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  let e := min (1 / 4) (c / (16 * B))
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 / 4 := min_le_left _ _
  have he₂ : 16 * B * e ≤ c := by
    have h := min_le_right (1 / 4) (c / (16 * B))
    rw [le_div_iff₀ (by positivity)] at h
    simpa only [e, mul_comm (16 * B)] using h
  let t := c / (4 * A * K)
  have ht : 0 < t := by dsimp [t]; positivity
  have htEq : A * K * t = c / 4 := by dsimp [t]; field_simp
  obtain ⟨η, hη, -, hregime⟩ := criticalNormalization_regime D.shell.dStar.property
    (show 0 < t / 2 by positivity) he
  refine ⟨min η e, c / 4, lt_min hη he, (min_le_right _ _).trans he₁, by positivity, ?_, ?_⟩
  · intro ω
    have hb := mul_le_mul (min_le_right η e) (hBB ω)
      (norm_nonneg _) he.le
    linarith
  intro z Z hZ₀ hstep j hz ω q hq hχ a ha
  obtain ⟨hZ, hreg⟩ := hregime z Z hZ₀ hstep j
    (fun k hk => (hz k hk).trans (min_le_left _ _))
  let s := infraredScale D.shell j
  let χ := adaptedInfraredCutoff D j q
  let L := linearDispersion D.shell ω q
  let d := localDispersion D.shell ω q
  let m := momentumNorm q
  have hm : 0 < m := (norm_pos_iff.mpr hq).trans_le (momentumProductNorm_le q)
  have hχbounds : 0 ≤ χ ∧ χ ≤ 1 := infraredCutoff_value_bounds _ _
  have hnorm := lastMode_activeCutoff_norm D j q hχ
  have hs : 0 < s := by exact div_pos D.shell.dStar.property (by positivity)
  have hs₀ : s ≤ D.shell.dStar.1 := by
    dsimp [s, infraredScale]
    exact div_le_self D.shell.dStar.property.le (one_le_pow₀ (by norm_num))
  have hqball : q ∈ Metric.ball (0 : ℝ × ℝ)
      (shellLocalRadius D.shell.toShellDispersionData ω) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hR : 2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ <
        shellLocalRadius D.shell.toShellDispersionData ω := by
      fin_cases ω
      · exact D.adapted_chart_margin.trans_le (min_le_left _ _)
      · exact D.adapted_chart_margin.trans_le (min_le_right _ _)
    apply hnorm.trans_lt
    exact (show 2 * ‖D.A.symm.toContinuousLinearMap‖ * s ≤
        2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ by
      calc
        _ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * D.shell.dStar.1 :=
          mul_le_mul_of_nonneg_left hs₀ (by positivity)
        _ = _ := by ring).trans_lt hR
  have hlow := (shellLocalRadius_spec _ ω).2.2 q hqball
  have hd : c * m ≤ ‖d‖ := (mul_le_mul_of_nonneg_right (hcc ω) hm.le).trans hlow.1
  have hL : c * m ≤ ‖L‖ := (mul_le_mul_of_nonneg_right (hcc ω) hm.le).trans hlow.2
  have hL' : ‖L‖ ≤ B * m :=
    ((D.shell.differential ω).le_opNorm q).trans (mul_le_mul (hBB ω)
      (momentumProductNorm_le q) (norm_nonneg _) hB.le)
  have haχ : ‖(a : ℂ) * (χ : ℂ)‖ ≤ e := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hχbounds.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχbounds.2).trans (ha.trans (min_le_right _ _))
  let b := (Z j : ℂ) * (1 + (a : ℂ) * (χ : ℂ))
  let U := b * L + (d - L)
  change c / 4 * Z j * m ≤ ‖U‖
  rcases hreg with hclose | hsmall
  · have hZhi : Z j ≤ 2 := by linarith [(abs_le.mp hclose).2]
    have hb : ‖b - 1‖ ≤ 3 * e := by
      rw [show b - 1 = ((Z j : ℂ) - 1) + (Z j : ℂ) * ((a : ℂ) * (χ : ℂ)) by
        dsimp [b]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have haux := mul_le_mul hZhi haχ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hdiff : U - (b - 1) * L = d := by dsimp [U]; ring
    have htri := norm_sub_le U ((b - 1) * L)
    rw [hdiff, norm_mul] at htri
    have hu := mul_le_mul hb hL' (norm_nonneg _) (show 0 ≤ 3 * e by positivity)
    have hbound : 3 * e * B ≤ c / 2 := by nlinarith
    have herror := mul_le_mul_of_nonneg_right hbound hm.le
    have hfirst := mul_le_mul_of_nonneg_right hZhi
      (show 0 ≤ c / 4 * m by positivity)
    nlinarith
  · have hms : m ≤ K * s := by
      calc
        m ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
        _ ≤ Real.sqrt 2 * (2 * ‖D.A.symm.toContinuousLinearMap‖ * s) :=
          mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
        _ ≤ K * s := by dsimp [K]; nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hs.le]
    have hsZ : s ≤ t * Z j := by
      simpa only [s, infraredScale, pow_succ, div_mul_eq_div_div, div_le_div_iff_of_pos_right
        (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div] using hsmall
    have hb : Z j / 2 ≤ ‖b‖ := by
      have he' := norm_sub_le (1 + (a : ℂ) * (χ : ℂ)) ((a : ℂ) * (χ : ℂ))
      rw [add_sub_cancel_right, norm_one] at he'
      rw [show ‖b‖ = Z j * ‖1 + (a : ℂ) * (χ : ℂ)‖ by
        simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]]
      have hh := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤
        ‖1 + (a : ℂ) * (χ : ℂ)‖) hZ.le
      linarith
    have hrem : ‖d - L‖ ≤ (c / 4 * Z j) * m := by
      have hmZ : m ≤ K * (t * Z j) := hms.trans (mul_le_mul_of_nonneg_left hsZ hK.le)
      calc
        _ ≤ A * m ^ 2 := hTaylor ω q
        _ ≤ A * (K * (t * Z j)) * m := by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmZ hA.le) hm.le
        _ = _ := by rw [← htEq]; ring
    have hdiff : U - (d - L) = b * L := by dsimp [U]; ring
    have htri := norm_sub_le U (d - L)
    rw [hdiff, norm_mul] at htri
    have hlo := mul_le_mul hb hL (by positivity : 0 ≤ c * m) (norm_nonneg b)
    linarith only [htri, hrem, hlo]

private theorem lastMode_gaussian_add_eq_shellMoment {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (X : Algebra n) :
    gaussianCovarianceFunctional (C₁ + C₂) X =
      gaussianCovarianceFunctional C₂
        (finiteVolumeShellMoment C₁ LinearMap.id LinearMap.id X) := by
  classical
  let l := (firstStepGaussianAdditionIndexEquiv n) ∘ Sum.inl
  let r := (firstStepGaussianAdditionIndexEquiv n) ∘ Sum.inr
  let B := gaussianGeneratorMap l l
  let W := gaussianGeneratorMap r r
  let G := B.coprod W
  let C := firstStepGaussianAdditionDirectSumCovariance C₁ C₂
  let diagonal := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id
  have hleft (i j : Fin n) : C (l i) (l j) = C₁ i j := by
    simp [C, l, firstStepGaussianAdditionDirectSumCovariance]
  have hright (i j : Fin n) : C (r i) (r j) = C₂ i j := by
    simp [C, r, firstStepGaussianAdditionDirectSumCovariance]
  have hlr (i j : Fin n) : C (l i) (r j) = 0 := by
    simp [C, l, r, firstStepGaussianAdditionDirectSumCovariance]
  have hrl (i j : Fin n) : C (r i) (l j) = 0 := by
    simp [C, l, r, firstStepGaussianAdditionDirectSumCovariance]
  have h₁ : C.submatrix l l = C₁ := Matrix.ext hleft
  have h₂ : C.submatrix r r = C₂ := Matrix.ext hright
  have hsplit : G.comp diagonal = firstStepGaussianAdditionFieldMap n := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro k
    obtain ⟨i, rfl⟩ := (colorSumEquiv n).surjective k
    cases i with
    | inl i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change B (blackVector i) + W (blackVector i) =
        firstStepGaussianAdditionFieldMap n (blackVector i)
      simp [B, W, l, r, firstStepGaussianAdditionFieldMap,
        firstStepGaussianAdditionFieldCoefficient, Finset.sum_add_distrib, add_smul]
    | inr i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change B (whiteVector i) + W (whiteVector i) =
        firstStepGaussianAdditionFieldMap n (whiteVector i)
      simp [B, W, l, r, firstStepGaussianAdditionFieldMap,
        firstStepGaussianAdditionFieldCoefficient, Finset.sum_add_distrib, add_smul]
  have hfubini : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map G).toLinearMap =
      (gaussianCovarianceFunctional C₂).comp (externalCovarianceFunctional (d := n) C₁) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n n)
    rintro _ ⟨a, b, d, u, v, e, _, _, rfl⟩
    have hinl : G.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)) = B :=
      LinearMap.coprod_inl _ _
    have hinr : G.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)) = W :=
      LinearMap.coprod_inr _ _
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord,
      externalCovarianceFunctional_separated, map_smul, smul_eq_mul, map_mul, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hinl, hinr]
    rw [gaussianCovarianceFunctional_independent C l l r r hlr hrl, h₁, h₂]
  rw [firstStepGaussianAddition, ← hsplit, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact LinearMap.congr_fun hfubini (ExteriorAlgebra.map diagonal X)

private theorem lastMode_shellMoment_rescale {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) (X : Algebra n) :
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t • LinearMap.id
    gaussianCovarianceFunctional (t ^ 2 • C₂)
        (finiteVolumeShellMoment (t ^ 2 • C₁) LinearMap.id LinearMap.id X) =
      gaussianCovarianceFunctional C₂ (finiteVolumeShellMoment C₁ f f X) := by
  intro f
  have hid : gaussianGeneratorMap (id : Fin n → Fin n) id = LinearMap.id := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro k
    obtain ⟨i, rfl⟩ := (colorSumEquiv n).surjective k
    cases i with
    | inl i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inl]
      exact gaussianGeneratorMap_black id id i
    | inr i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inr]
      exact gaussianGeneratorMap_white id id i
  have hf : diracScalarGeneratorMap (n := n) t id id = f := by
    rw [diracScalarGeneratorMap, hid]
  have hmap : (diracJointGeneratorMap (n := n) (d := n) t id id).comp
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id) =
        f.prod f := by
    simp only [diracJointGeneratorMap, hf]
    apply LinearMap.ext
    intro v
    rfl
  have hshell := externalCovarianceFunctional_scalar_change (t ^ 2 • C₁) C₁ t rfl
    (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod
      LinearMap.id) X)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hmap] at hshell
  have hfinal := LinearMap.congr_fun (gaussianCovarianceFunctional_scalar_change
    (t ^ 2 • C₂) C₂ t rfl) (finiteVolumeShellMoment (t ^ 2 • C₁) LinearMap.id LinearMap.id X)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hfinal
  rw [← hfinal]
  unfold finiteVolumeShellMoment
  rw [← hshell]

/-- Absorb the first matched scalar into the actual discarded Gaussian.
The first integration uses the matched field scale and leaves the next
slow covariance in those normalized field units. The small perturbation
ensures both inverse kernels exist on these discarded modes
(§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingDiscardedMoment_eq_firstShell_of_nearest_and_small
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori}
    {w : LiquidHoneycombWeights} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω))
    (hsmall : ∀ ω, |M.bulk.referenceNormalization 1 - 1| * ‖M.infrared.shell.differential ω‖ <
      shellLocalConstant M.infrared.shell.toShellDispersionData ω) :
    let z : ℝ := M.bulk.referenceNormalization 1 - 1
    ∃ ω : Fin S.discarded → Fin 2,
      let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let L i := linearDispersion M.infrared.shell (ω i) (x i)
      let R i := localDispersion M.infrared.shell (ω i) (x i) - L i
      let Z : ℂ := 1 + (z : ℂ)
      let f : GeneratorSpace S.discarded →ₗ[ℂ] GeneratorSpace S.discarded :=
        M.torusHistory.fieldScale 0 • LinearMap.id
      let C₁ := Matrix.diagonal fun i => criticalAbsorbedShell M.infrared 0 1 z false (ω i) (x i)
      let C₂ := Z • Matrix.diagonal (fun i =>
        (adaptedInfraredCutoff M.infrared 1 (x i) : ℂ) / (Z * L i + R i))
      let A := bilinearExp S.discarded (movingSlowJetKernel fun i => -(z : ℂ) * L i)
      S.discardedMoment D β ξ hT w F 0 =
        Complex.exp (∑ i, Complex.log (1 + (z : ℂ) *
          (adaptedInfraredCutoff M.infrared 0 (x i) : ℂ) * L i / (L i + R i))) *
          gaussianCovarianceFunctional C₂
            (finiteVolumeShellMoment C₁ f f (S.discardedInitial D β ξ hT w F 0 * A)) := by
  intro z
  obtain ⟨ω, hpos, hmoment⟩ :=
    lastMode_movingDiscardedMoment_eq_initial_of_profile (D := D) (ξ := ξ) (hT := hT) S F hP hχ
  refine ⟨ω, ?_⟩
  let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
  let L i := linearDispersion M.infrared.shell (ω i) (x i)
  let μ i := localDispersion M.infrared.shell (ω i) (x i)
  let χ i := (adaptedInfraredCutoff M.infrared 0 (x i) : ℂ)
  have hz : 1 + z ≠ 0 := by
    have he : 1 + z = M.bulk.referenceNormalization 1 := by dsimp [z]; ring
    exact he ▸ (M.bulk.referenceNormalization_pos 1).ne'
  have hχne (i : Fin S.discarded) : χ i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hpos i).ne'
  have hrelative (i : Fin S.discarded) : ‖(z : ℂ) * χ i * L i‖ < ‖μ i‖ :=
    lastMode_outerRelativeBound M.infrared z (ω i) (x i)
      (lastMode_discardedChartDifference_ne_zero M S hNear i (ω i)) (hpos i) (hsmall (ω i))
  have hμ (i : Fin S.discarded) : μ i ≠ 0 := by
    intro h
    have hlt := hrelative i
    rw [h, norm_zero] at hlt
    exact (not_lt_of_ge (norm_nonneg _)) hlt
  have hν (i : Fin S.discarded) :
      (1 + (z : ℂ) * χ i) * L i + (μ i - L i) ≠ 0 := by
    intro h
    have he : μ i = -((z : ℂ) * χ i * L i) := by linear_combination h
    exact (lt_irrefl ‖(z : ℂ) * χ i * L i‖) (by simpa only [he, norm_neg] using hrelative i)
  have habsorb := lastMode_absorbedMoment_eq_causalShellMoment_of_nonzero
    M.infrared 0 1 z one_ne_zero hz ω x (S.discardedInitial D β ξ hT w F 0)
  dsimp only at habsorb
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel, div_one, neg_mul, one_mul] at habsorb
  have h := habsorb hχne hμ (fun i => by
    simpa only [← mul_assoc] using hν i)
  let t := M.torusHistory.fieldScale 0
  have hzC : (1 + (z : ℂ)) = M.torusHistory.Z 1 := by
    change 1 + (z : ℂ) = (M.bulk.referenceNormalization 1 : ℂ)
    simp only [z, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have ht : t ^ 2 * (1 + (z : ℂ)) = 1 := by
    rw [hzC]
    exact (M.torusHistory.fieldScale_sq 0).trans M.torusHistory.Z_zero
  dsimp only
  rw [← lastMode_shellMoment_rescale, smul_smul, ht, one_smul]
  have hcov : t ^ 2 • Matrix.diagonal (fun i =>
      criticalAbsorbedShell M.infrared 0 1 z false (ω i) (x i)) =
        Matrix.diagonal (fun i =>
          criticalAbsorbedShell M.infrared 0 1 z false (ω i) (x i) / (1 + (z : ℂ))) := by
    have hz' : (1 + (z : ℂ)) ≠ 0 := by
      rw [hzC]
      exact M.torusHistory.Z_ne_zero 1
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [eq_div_iff hz']
    linear_combination criticalAbsorbedShell M.infrared 0 1 z false (ω i) (x i) * ht
  rw [hcov, ← lastMode_gaussian_add_eq_shellMoment, firstStepGaussianAddition, hmoment]
  simpa only [Complex.ofReal_add, Complex.ofReal_one, one_mul, ← neg_mul,
    div_one, add_sub_cancel, Nat.zero_add] using h

/-- Absorb the next jet at a separate outer cutoff index. Here the
bare matching shell has already been integrated, so cutoff index `j + 1`
uses input normalization `Z j` (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_discardedGaussian_eq_nextShellAt_of_nonzero
    (D : AdaptedInfraredCutoffData) (H : FiniteTorusPrescribedHistory)
    (Z : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (hHZ : ∀ j, H.Z j = Z j)
    (j k : ℕ) {n : ℕ} (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (X : Algebra n) :
    let z := Z (j + 1) / Z j - 1
    let χ l i := (adaptedInfraredCutoff D (k + l) (q i) : ℂ)
    let L i := linearDispersion D.shell (ω i) (q i)
    let R i := localDispersion D.shell (ω i) (q i) - L i
    let μ k i := (Z k : ℂ) * L i + R i
    let ν i := (Z j : ℂ) * (1 + (z : ℂ) * χ 0 i) * L i + R i
    (∀ i, χ 0 i ≠ 0 → μ j i ≠ 0) →
    (∀ i, χ 0 i ≠ 0 → ν i ≠ 0) →
    let C l := Matrix.diagonal fun i => (Z (j + l) : ℂ) * (χ l i / μ (j + l) i)
    let G := Matrix.diagonal fun i => criticalAbsorbedShell D k (Z j) z false (ω i) (q i)
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := H.fieldScale j • LinearMap.id
    let A := bilinearExp n (movingSlowJetKernel fun i =>
      if χ 0 i = 0 then 0 else -(z : ℂ) * L i)
    gaussianCovarianceFunctional (C 0) X =
      Complex.exp (∑ i, Complex.log (1 + (z : ℂ) * χ 0 i * L i /
        (L i + R i / (Z j : ℂ)))) *
        gaussianCovarianceFunctional (C 1) (finiteVolumeShellMoment G f f (X * A)) := by
  classical
  intro z χ L R μ ν hμ hν C G f A
  let a := (Z j : ℂ)
  let b := (Z (j + 1) : ℂ)
  let t := H.fieldScale j
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ j).ne'
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ (j + 1)).ne'
  have hz : 1 + z = Z (j + 1) / Z j := by dsimp [z]; ring
  have hz' : 1 + z ≠ 0 := hz ▸ div_ne_zero (hZ (j + 1)).ne' (hZ j).ne'
  have hab : ((Z j * (1 + z) : ℝ) : ℂ) = b := by
    rw [hz]
    dsimp only [b]
    exact_mod_cast (show Z j * (Z (j + 1) / Z j) = Z (j + 1) by
      field_simp [(hZ j).ne'])
  have ht : t ^ 2 * b = a := by
    simpa only [t, a, b, ← hHZ] using H.fieldScale_sq j
  let jet i := if χ 0 i = 0 then 0 else -(z : ℂ) * L i
  let U i := μ j i / a
  let V i := ν i / a
  have hj (i : Fin n) : U i - V i = χ 0 i * jet i := by
    dsimp [U, V, μ, ν]
    change (a * L i + R i) / a - (a * (1 + (z : ℂ) * χ 0 i) * L i + R i) / a = _
    by_cases hi : χ 0 i = 0 <;> simp only [jet, hi, ite_true, ite_false] <;>
      field_simp <;> ring
  have hAbs := lastMode_activeGaussian_absorption_of_nonzero (χ 0) U V jet
    (fun i hi => div_ne_zero (hμ i hi) ha) (fun i hi => div_ne_zero (hν i hi) ha)
    hj (fun i hi => by simp [jet, hi]) X
  have hbefore : (fun i => χ 0 i / U i) = fun i => a * (χ 0 i / μ j i) := by
    funext i
    simp only [U, div_div_eq_mul_div, mul_comm (χ 0 i) a, mul_div_assoc]
  have hratio : (∏ i, if χ 0 i = 0 then 1 else V i / U i) =
      Complex.exp (∑ i, Complex.log (1 + (z : ℂ) * χ 0 i * L i /
        (L i + R i / a))) := by
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : χ 0 i = 0
    · simp [hi]
    · have hm := hμ i hi
      have he : L i + R i / a = U i := by
        dsimp [U, μ]
        rw [add_div, mul_div_cancel_left₀ _ ha]
      have he' : V i = U i + (z : ℂ) * χ 0 i * L i := by
        dsimp [U, V, μ, ν]
        field_simp
        ring
      have hU : U i ≠ 0 := div_ne_zero hm ha
      rw [ite_eq_right hi, he, ← div_self hU, ← add_div, ← he', Complex.exp_log]
      exact div_ne_zero (div_ne_zero (hν i hi) ha) hU
  have hafter : Matrix.diagonal (fun i => χ 0 i / V i) = t ^ 2 • G + t ^ 2 • C 1 := by
    dsimp only [G, C]
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    change χ 0 i / V i = t ^ 2 * criticalAbsorbedShell D k (Z j) z false (ω i) (q i) +
      t ^ 2 * (b * (χ 1 i / μ (j + 1) i))
    have hs := lastMode_absorbedSlowCovariance_eq_causalShell_add_next_of_normalization
      D k (Z j) z (hZ j).ne' hz' (ω i) (q i)
    dsimp only at hs
    rw [hab] at hs
    change χ 0 i / ν i = _ / b + χ 1 i / μ (j + 1) i at hs
    rw [show χ 0 i / V i = a * (χ 0 i / ν i) by
      simp only [V, div_div_eq_mul_div, mul_comm (χ 0 i) a, mul_div_assoc], hs, ← ht]
    rw [mul_add, mul_assoc, mul_div_cancel₀ _ hb]
    ring
  rw [hbefore, hratio, hafter, lastMode_gaussian_add_eq_shellMoment, lastMode_shellMoment_rescale] at hAbs
  exact hAbs

/-- The absorption step with the cutoff and incoming normalization at the
same index. -/
theorem lastMode_discardedGaussian_eq_nextShell_of_nonzero
    (D : AdaptedInfraredCutoffData) (H : FiniteTorusPrescribedHistory)
    (Z : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (hHZ : ∀ j, H.Z j = Z j)
    (j : ℕ) {n : ℕ} (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (X : Algebra n) :
    let z := Z (j + 1) / Z j - 1
    let χ k i := (adaptedInfraredCutoff D k (q i) : ℂ)
    let L i := linearDispersion D.shell (ω i) (q i)
    let R i := localDispersion D.shell (ω i) (q i) - L i
    let μ k i := (Z k : ℂ) * L i + R i
    let ν i := (Z j : ℂ) * (1 + (z : ℂ) * χ j i) * L i + R i
    (∀ i, χ j i ≠ 0 → μ j i ≠ 0) →
    (∀ i, χ j i ≠ 0 → ν i ≠ 0) →
    let C k := Matrix.diagonal fun i => (Z k : ℂ) * (χ k i / μ k i)
    let G := Matrix.diagonal fun i => criticalAbsorbedShell D j (Z j) z false (ω i) (q i)
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := H.fieldScale j • LinearMap.id
    let A := bilinearExp n (movingSlowJetKernel fun i =>
      if χ j i = 0 then 0 else -(z : ℂ) * L i)
    gaussianCovarianceFunctional (C j) X =
      Complex.exp (∑ i, Complex.log (1 + (z : ℂ) * χ j i * L i /
        (L i + R i / (Z j : ℂ)))) *
        gaussianCovarianceFunctional (C (j + 1)) (finiteVolumeShellMoment G f f (X * A)) :=
  lastMode_discardedGaussian_eq_nextShellAt_of_nonzero D H Z hZ hHZ j j ω q X

/-- Move the scalar on the noise fields into their covariance and use the
retained-field map of the shifted-grid vacuum history. -/
theorem lastMode_shellMoment_eq_scaledNoiseCovariance {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) (X : Algebra n) :
    let f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := t • LinearMap.id
    finiteVolumeShellMoment G f f X =
      finiteVolumeShellMoment (t ^ 2 • G) LinearMap.id f X := by
  intro f
  have hm : f.prod f = (f.prodMap LinearMap.id).comp (LinearMap.id.prod f) := by
    apply LinearMap.ext
    intro v
    rfl
  have hf : diracScalarGeneratorMap (n := n) t id id = f := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro k
    obtain ⟨i, rfl⟩ := (colorSumEquiv n).surjective k
    cases i with
    | inl i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change t • gaussianGeneratorMap id id (blackVector i) = t • blackVector i
      simp only [gaussianGeneratorMap_black, id_eq]
    | inr i =>
      rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change t • gaussianGeneratorMap id id (whiteVector i) = t • whiteVector i
      simp only [gaussianGeneratorMap_white, id_eq]
  have hGaussian : (gaussianCovarianceFunctional G).comp (ExteriorAlgebra.map f).toLinearMap =
      gaussianCovarianceFunctional (t ^ 2 • G) := by
    rw [← hf]
    exact gaussianCovarianceFunctional_scalar_change (t ^ 2 • G) G t rfl
  have hExternal :
      (externalCovarianceFunctional (d := n) G).comp
        (ExteriorAlgebra.map (f.prodMap LinearMap.id)).toLinearMap =
      externalCovarianceFunctional (t ^ 2 • G) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n n)
    rintro _ ⟨a, b, d, u, v, e, _, _, rfl⟩
    have hleft : (f.prodMap (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)).comp
        (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)) =
        (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)).comp f := by
      ext v <;> simp
    have hright : (f.prodMap (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)).comp
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)) =
        LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n) := by
      ext v <;> simp
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord,
      map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hleft, hright]
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_separated, externalCovarianceFunctional_separated]
    exact congrArg (fun c : ℂ => c • ExteriorAlgebra.ιMulti ℂ d e)
      (LinearMap.congr_fun hGaussian (gaussianColourWord u v))
  unfold finiteVolumeShellMoment
  rw [hm, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact LinearMap.congr_fun hExternal (ExteriorAlgebra.map (LinearMap.id.prod f) X)

/-- Exact normalization of the actual discarded moment through the stopped
causal shell prefix. The final Gaussian contracts the remaining discarded
modes at the stopping scale. This identity retains the vacuum scalars in
the successive moments (the proof of Proposition 5.37 [`prop:last-mode-source-formula`], with the indexing ). -/
theorem lastMode_movingDiscardedMoment_eq_stoppedShellHistory_of_nonzero
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori}
    {w : LiquidHoneycombWeights} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) :
    ∃ ω : Fin S.discarded → Fin 2,
      let Z := M.bulk.referenceNormalization
      let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let z j := Z (j + 1) / Z j - 1
      let χ j i := (adaptedInfraredCutoff M.infrared j (x i) : ℂ)
      let L i := linearDispersion M.infrared.shell (ω i) (x i)
      let R i := localDispersion M.infrared.shell (ω i) (x i) - L i
      let μ j i := (Z j : ℂ) * L i + R i
      let ν j i := (Z j : ℂ) * (1 + (z j : ℂ) * χ j i) * L i + R i
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (x i)) ∧
      ((∀ j < S.J, ∀ i, χ j i ≠ 0 → μ j i ≠ 0 ∧ ν j i ≠ 0) →
        let C j := Matrix.diagonal fun i => (Z j : ℂ) * (χ j i / μ j i)
        let G j := Matrix.diagonal fun i =>
          criticalAbsorbedShell M.infrared j (Z j) (z j) false (ω i) (x i)
        let f (j : ℕ) : GeneratorSpace S.discarded →ₗ[ℂ] GeneratorSpace S.discarded :=
          M.torusHistory.fieldScale j • LinearMap.id
        let A j := bilinearForm S.discarded (movingSlowJetKernel fun i =>
          if χ j i = 0 then 0 else -(z j : ℂ) * L i)
        let W := witnessUnnormalizedShellHistory
          (fun j => M.torusHistory.fieldScale j ^ 2 • G j) (fun _ => LinearMap.id) f A
          (S.discardedInitial D β ξ hT w F 0)
        S.discardedMoment D β ξ hT w F 0 =
          Complex.exp (∑ j ∈ Finset.range S.J, ∑ i,
            Complex.log (1 + (z j : ℂ) * χ j i * L i / (L i + R i / (Z j : ℂ)))) *
            gaussianCovarianceFunctional (C S.J) (W S.J)) := by
  obtain ⟨ω, hpos, hmoment⟩ :=
    lastMode_movingDiscardedMoment_eq_initial_of_profile (D := D) (ξ := ξ) (hT := hT) S F hP hχ
  refine ⟨ω, ?_⟩
  intro Z x z χ L R μ ν
  refine ⟨hpos, ?_⟩
  intro hnonzero C G f A W
  have hZ₀ : (Z 0 : ℂ) = 1 := M.torusHistory.Z_zero
  have hμ₀ (i : Fin S.discarded) : localDispersion M.infrared.shell (ω i) (x i) ≠ 0 := by
    have h := lastMode_outerRelativeBound M.infrared 0 (ω i) (x i)
      (lastMode_discardedChartDifference_ne_zero M S hNear i (ω i)) (hpos i) (by
        simp only [abs_zero, zero_mul]
        exact (shellLocalRadius_spec M.infrared.shell.toShellDispersionData (ω i)).2.1)
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have hC₀ : C 0 = Matrix.diagonal (fun i => χ 0 i /
      localDispersion M.infrared.shell (ω i) (x i)) := by
    dsimp only [C, μ, R]
    simp only [hZ₀, one_mul, add_sub_cancel]
  have h₀ : S.discardedMoment D β ξ hT w F 0 =
      gaussianCovarianceFunctional (C 0) (W 0) := by
    rw [hC₀, lastMode_diagonalGaussian_eq_density _ _ hμ₀
      (fun i => Complex.ofReal_ne_zero.mpr (hpos i).ne')]
    exact hmoment
  let a j := ∑ i, Complex.log (1 + (z j : ℂ) * χ j i * L i / (L i + R i / (Z j : ℂ)))
  change _ = Complex.exp (∑ j ∈ Finset.range S.J, a j) *
    gaussianCovarianceFunctional (C S.J) (W S.J)
  have hprefix (k : ℕ) (hk : k ≤ S.J) :
      S.discardedMoment D β ξ hT w F 0 =
        Complex.exp (∑ j ∈ Finset.range k, a j) * gaussianCovarianceFunctional (C k) (W k) := by
    induction k with
    | zero => simpa using h₀
    | succ j ih =>
      have hstep := lastMode_discardedGaussian_eq_nextShell_of_nonzero
        M.infrared M.torusHistory Z M.bulk.referenceNormalization_pos (fun _ => rfl)
        j ω x (W j) (fun i hi => (hnonzero j hk i hi).1) (fun i hi => (hnonzero j hk i hi).2)
      have he : gaussianCovarianceFunctional (C j) (W j) =
          Complex.exp (a j) * gaussianCovarianceFunctional (C (j + 1)) (W (j + 1)) := by
        have hExp (K : Matrix (Fin S.discarded) (Fin S.discarded) ℂ) :
            IsNilpotent.exp (bilinearForm S.discarded K) = bilinearExp S.discarded K := by
          rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
          unfold bilinearExp finiteExp
          apply Finset.sum_congr rfl
          intro k _
          symm
          calc
            ((Nat.factorial k : ℂ)⁻¹) • bilinearForm S.discarded K ^ k =
                (((Nat.factorial k : ℚ)⁻¹ : ℂ) • bilinearForm S.discarded K ^ k) := by
                  congr 1
            _ = ((Nat.factorial k : ℚ)⁻¹) • bilinearForm S.discarded K ^ k := by
              rw [← Rat.cast_inv]
              exact grassmann_rat_smul _ _
        have hW : W (j + 1) = finiteVolumeShellMoment
            (M.torusHistory.fieldScale j ^ 2 • G j) LinearMap.id (f j)
            (W j * IsNilpotent.exp (A j)) := rfl
        rw [hW, ← lastMode_shellMoment_eq_scaledNoiseCovariance]
        simpa only [A, hExp] using hstep
      rw [ih (Nat.le_of_succ_le hk), he, Finset.sum_range_succ, Complex.exp_add, mul_assoc]
  exact hprefix S.J le_rfl

/-- On the actual discarded momentum grid, a small matched normalization
history gives the stopped-shell identity, nonzero terminal denominators,
and the zeroth-order residual bound for the actual quadratic logarithms.
The threshold depends on the infrared chart and is independent of the
torus, twist and stopping index (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingDiscardedMoment_eq_stoppedShellHistory_of_smallRatios
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧
      ∀ {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
        (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge),
      sourceFastSetup S.family S.member = M.physical →
      M.infrared.shell.chi = M.physical.chi →
      (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) →
      (∀ j < S.J, |M.bulk.referenceNormalization (j + 1) /
        M.bulk.referenceNormalization j - 1| ≤ ε) →
      ∃ ω : Fin S.discarded → Fin 2,
      let Z := M.bulk.referenceNormalization
      let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let z j := Z (j + 1) / Z j - 1
      let χ j i := (adaptedInfraredCutoff M.infrared j (x i) : ℂ)
      let L i := linearDispersion M.infrared.shell (ω i) (x i)
      let R i := localDispersion M.infrared.shell (ω i) (x i) - L i
      let μ j i := (Z j : ℂ) * L i + R i
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (x i)) ∧
      (∀ i, χ S.J i ≠ 0 → μ S.J i ≠ 0) ∧
      (∀ j < S.J, ∀ i, ‖(z j : ℂ) * χ j i * L i / (L i + R i / (Z j : ℂ))‖ ≤ 1 / 4) ∧
      (∀ j < S.J, ∀ i,
        ‖Complex.log (1 + (z j : ℂ) * χ j i * L i / (L i + R i / (Z j : ℂ))) -
          Complex.log (1 + (z j : ℂ) * χ j i)‖ ≤ B * |z j| * (Z j)⁻¹ * momentumNorm (x i)) ∧
      (let C j := Matrix.diagonal fun i => (Z j : ℂ) * (χ j i / μ j i)
        let G j := Matrix.diagonal fun i =>
          criticalAbsorbedShell M.infrared j (Z j) (z j) false (ω i) (x i)
        let f (j : ℕ) : GeneratorSpace S.discarded →ₗ[ℂ] GeneratorSpace S.discarded :=
          M.torusHistory.fieldScale j • LinearMap.id
        let A j := bilinearForm S.discarded (movingSlowJetKernel fun i =>
          if χ j i = 0 then 0 else -(z j : ℂ) * L i)
        let W := witnessUnnormalizedShellHistory
          (fun j => M.torusHistory.fieldScale j ^ 2 • G j) (fun _ => LinearMap.id) f A
          (S.discardedInitial D β ξ hT w F 0)
        S.discardedMoment D β ξ hT w F 0 =
          Complex.exp (∑ j ∈ Finset.range S.J, ∑ i,
            Complex.log (1 + (z j : ℂ) * χ j i * L i / (L i + R i / (Z j : ℂ)))) *
            gaussianCovarianceFunctional (C S.J) (W S.J)) := by
  obtain ⟨ε, c, hε, hε₁, hc, hεc, hactive⟩ :=
    lastMode_activeDenominator_lower_of_smallHistory M.infrared
  obtain ⟨A, hA, hTaylor⟩ := localDispersion_sub_linear_uniform_quadratic M.infrared.shell
  refine ⟨ε, 2 * A / c, hε, by positivity, fun {T} hT {y} S F hP hχ hNear hratio => ?_⟩
  obtain ⟨ω, hpos, hmoment⟩ :=
    lastMode_movingDiscardedMoment_eq_stoppedShellHistory_of_nonzero
      (D := D) (ξ := ξ) (hT := hT) S F hP hχ hNear
  refine ⟨ω, ?_⟩
  intro Z x z χ L R μ
  let a : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | n + 1 => z n
  have hZ₀ : Z 0 = 1 := by
    rw [show Z = M.bulk.referenceNormalization from rfl, M.bulk.referenceNormalization_eq_flow,
      M.bulk.flow.referenceNormalization_zero]
  have hstep (k : ℕ) : Z (k + 1) = Z k * (1 + a (k + 1)) := by
    have hz : Z k ≠ 0 := (M.bulk.referenceNormalization_pos k).ne'
    change Z (k + 1) = Z k * (1 + (Z (k + 1) / Z k - 1))
    field_simp
    ring
  have hden (j : ℕ) (hj : j ≤ S.J) (i : Fin S.discarded) (hi : χ j i ≠ 0)
      (b : ℝ) (hb : |b| ≤ ε) :
      c * Z j * momentumNorm (x i) ≤ ‖(Z j : ℂ) * (1 + (b : ℂ) * χ j i) * L i + R i‖ := by
    apply hactive a Z hZ₀ hstep j _ (ω i) (x i)
      (lastMode_discardedChartDifference_ne_zero M S hNear i (ω i))
      (fun he => hi (Complex.ofReal_eq_zero.mpr he)) b hb
    intro k hk
    cases k with
    | zero => simpa only [a, abs_zero] using hε.le
    | succ k => exact hratio k (by omega)
  have hposDen (j : ℕ) (i : Fin S.discarded) : 0 < c * Z j * momentumNorm (x i) := by
    have hZ := M.bulk.referenceNormalization_pos j
    have hx := (norm_pos_iff.mpr (lastMode_discardedChartDifference_ne_zero M S hNear i (ω i)))
      |>.trans_le (momentumProductNorm_le (x i))
    exact mul_pos (mul_pos hc hZ) hx
  have hμ (j : ℕ) (hj : j ≤ S.J) (i : Fin S.discarded) (hi : χ j i ≠ 0) :
      c * Z j * momentumNorm (x i) ≤ ‖μ j i‖ := by
    simpa only [μ, Complex.ofReal_zero, zero_mul, add_zero, mul_one] using
      hden j hj i hi 0 (by simpa only [abs_zero] using hε.le)
  have hχ₁ (j : ℕ) (i : Fin S.discarded) : ‖χ j i‖ ≤ 1 := by
    have hχr : 0 ≤ adaptedInfraredCutoff M.infrared j (x i) ∧
        adaptedInfraredCutoff M.infrared j (x i) ≤ 1 := infraredCutoff_value_bounds _ _
    simpa only [χ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχr.1] using hχr.2
  have hchange (j : ℕ) (i : Fin S.discarded) : L i + R i / (Z j : ℂ) = μ j i / (Z j : ℂ) := by
    have hZ' : (Z j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.bulk.referenceNormalization_pos j).ne'
    dsimp only [μ]
    rw [add_div, mul_comm (Z j : ℂ), mul_div_cancel_right₀ _ hZ']
  have hlog (j : ℕ) (hj : j < S.J) (i : Fin S.discarded) :
      ‖(z j : ℂ) * χ j i * L i / (L i + R i / (Z j : ℂ))‖ ≤ 1 / 4 := by
    by_cases hi : χ j i = 0
    · simp [hi]
    have hZ := M.bulk.referenceNormalization_pos j
    have hnorm : ‖L i‖ ≤ ‖M.infrared.shell.differential (ω i)‖ * momentumNorm (x i) :=
      ((M.infrared.shell.differential (ω i)).le_opNorm (x i)).trans
        (mul_le_mul_of_nonneg_left (momentumProductNorm_le _) (norm_nonneg _))
    have hZnorm : ‖(Z j : ℂ)‖ = Z j :=
      Complex.norm_real (Z j) |>.trans (by exact abs_of_pos hZ)
    rw [hchange j i, div_div_eq_mul_div, norm_div]
    apply (div_le_iff₀ ((hposDen j i).trans_le (hμ j hj.le i hi))).2
    calc
      _ = |z j| * ‖χ j i‖ * ‖L i‖ * Z j := by
        rw [norm_mul, hZnorm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ε * 1 * (‖M.infrared.shell.differential (ω i)‖ * momentumNorm (x i)) * Z j := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (hratio j hj) (hχ₁ j i) (norm_nonneg _) hε.le)
            hnorm (norm_nonneg _) (by positivity)) hZ.le
      _ = (ε * ‖M.infrared.shell.differential (ω i)‖) * (Z j * momentumNorm (x i)) := by ring
      _ ≤ (1 / 4) * ‖μ j i‖ := by
        calc
          _ ≤ (c / 4) * (Z j * momentumNorm (x i)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hεc (ω i)])
              (mul_nonneg hZ.le (momentumNorm_nonneg _))
          _ ≤ _ := by linarith only [hμ j hj.le i hi]
  have hresidual (j : ℕ) (hj : j < S.J) (i : Fin S.discarded) :
      ‖Complex.log (1 + (z j : ℂ) * χ j i * L i / (L i + R i / (Z j : ℂ))) -
        Complex.log (1 + (z j : ℂ) * χ j i)‖ ≤
        (2 * A / c) * |z j| * (Z j)⁻¹ * momentumNorm (x i) := by
    have hZ : 0 < Z j := M.bulk.referenceNormalization_pos j
    have hm : 0 ≤ momentumNorm (x i) := momentumNorm_nonneg _
    let u := (z j : ℂ) * χ j i
    let v := u * L i / (L i + R i / (Z j : ℂ))
    change ‖Complex.log (1 + v) - Complex.log (1 + u)‖ ≤ _
    have hu : ‖u‖ ≤ |z j| := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hχ₁ j i)
    by_cases hi : χ j i = 0
    · have h₀ : u = 0 := by simp [u, hi]
      simp only [v, h₀, zero_mul, zero_div, sub_self, norm_zero]
      positivity
    have hμpos := (hposDen j i).trans_le (hμ j hj.le i hi)
    have hμne := norm_pos_iff.mp hμpos
    have hv : v - u = -(u * R i) / μ j i := by
      dsimp only [v]
      rw [hchange j i, div_div_eq_mul_div]
      field_simp [hμne]
      dsimp only [μ]
      ring
    have hquot : ‖R i‖ / ‖μ j i‖ ≤ (A / c) * (Z j)⁻¹ * momentumNorm (x i) := by
      apply (div_le_iff₀ hμpos).2
      calc
        _ ≤ A * momentumNorm (x i) ^ 2 := hTaylor (ω i) (x i)
        _ = (A / c * (Z j)⁻¹ * momentumNorm (x i)) * (c * Z j * momentumNorm (x i)) := by
          rw [show (A / c * (Z j)⁻¹ * momentumNorm (x i)) *
              (c * Z j * momentumNorm (x i)) =
                ((A / c) * c) * ((Z j)⁻¹ * Z j) * momentumNorm (x i) ^ 2 by ring,
            div_mul_cancel₀ _ hc.ne', inv_mul_cancel₀ hZ.ne', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hμ j hj.le i hi) (by positivity)
    calc
      _ ≤ 2 * ‖v - u‖ := witnessLog_one_add_sub_le ((hlog j hj i).trans (by norm_num))
        (hu.trans ((hratio j hj).trans (hε₁.trans (by norm_num))))
      _ = 2 * (‖u‖ * (‖R i‖ / ‖μ j i‖)) := by rw [hv, norm_div, norm_neg, norm_mul, mul_div_assoc]
      _ ≤ 2 * (|z j| * (A / c * (Z j)⁻¹ * momentumNorm (x i))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hu hquot (by positivity) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨hpos, fun i hi => norm_pos_iff.mp ((hposDen S.J i).trans_le (hμ S.J le_rfl i hi)),
    hlog, hresidual, hmoment ?_⟩
  intro j hj i hi
  exact ⟨norm_pos_iff.mp ((hposDen j i).trans_le (hμ j hj.le i hi)),
    norm_pos_iff.mp ((hposDen j i).trans_le (hden j hj.le i hi (z j) (hratio j hj)))⟩

/-- Split the actual discarded Gaussian into the bare matching shell
and its inner covariance, in the original field units. The first scalar jet
has yet to be absorbed (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem LastModeMovingCoordinates.discardedMoment_eq_bareMatchingShell
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori}
    {w : LiquidHoneycombWeights} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hNear : ∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) :
    ∃ ω : Fin S.discarded → Fin 2,
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let d i := localDispersion M.infrared.shell (ω i) (q i)
      let C := Matrix.diagonal fun i => (adaptedInfraredCutoff M.infrared 1 (q i) : ℂ) / d i
      let G := Matrix.diagonal fun i => (adaptedInfraredShellCutoff M.infrared 0 (q i) : ℂ) / d i
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0 (q i)) ∧
      S.discardedMoment D β ξ hT w F 0 = gaussianCovarianceFunctional C
        (finiteVolumeShellMoment G LinearMap.id LinearMap.id (S.discardedInitial D β ξ hT w F 0)) := by
  obtain ⟨ω, hpos, hmoment⟩ :=
    lastMode_movingDiscardedMoment_eq_initial_of_profile (D := D) (ξ := ξ) (hT := hT) S F hP hχ
  refine ⟨ω, ?_⟩
  intro q d C G
  have hne (i : Fin S.discarded) : d i ≠ 0 := by
    have h := lastMode_outerRelativeBound M.infrared 0 (ω i) (q i)
      (lastMode_discardedChartDifference_ne_zero M S hNear i (ω i)) (hpos i) (by
        simp only [abs_zero, zero_mul]
        exact (shellLocalRadius_spec M.infrared.shell.toShellDispersionData (ω i)).2.1)
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  refine ⟨hpos, ?_⟩
  have hsum : G + C = Matrix.diagonal fun i =>
      (adaptedInfraredCutoff M.infrared 0 (q i) : ℂ) / d i := by
    dsimp only [G, C]
    rw [Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    simp only [Pi.add_apply, adaptedInfraredShellCutoff, Complex.ofReal_sub, ← add_div, sub_add_cancel]
  rw [← lastMode_gaussian_add_eq_shellMoment, hsum, lastMode_diagonalGaussian_eq_density _ _ hne
    (fun i => Complex.ofReal_ne_zero.mpr (hpos i).ne')]
  exact hmoment

end TiltedIsing.Impl.Transfer
