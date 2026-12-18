-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSupport
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Logarithm of the bounded terminal Gaussian contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge Dimers
open scoped FirstSourceGaussianBanach

private theorem lastMode_terminalGaussian_one {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    gaussianCovarianceFunctional C 1 = 1 := by
  simpa using gaussianCovarianceFunctional_pairWord C (r := 0) Fin.elim0 Fin.elim0

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_terminalGaussian_bound (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (g : Fin n → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ X : Algebra n, ‖gaussianCovarianceFunctional (Matrix.diagonal g) X‖ ≤ K * ‖X‖ := by
  classical
  let b := monomialBasis n
  let f (p : (Fin n → ℂ) × Algebra n) := gaussianCovarianceFunctional (Matrix.diagonal p.1) p.2
  have hcoord (a : Finset (Fin (2 * n))) :
      Continuous (fun X : Algebra n => b.coord a X) :=
    (b.coord a).toContinuousLinearMap.continuous
  have hdiag : Continuous (Matrix.diagonal : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) := by
    fun_prop
  have hf : Continuous f := by
    have hsum (p : (Fin n → ℂ) × Algebra n) :
        f p = ∑ a, b.coord a p.2 * gaussianCovarianceFunctional (Matrix.diagonal p.1) (b a) := by
      change gaussianCovarianceFunctional (Matrix.diagonal p.1) p.2 = _
      conv_lhs => rw [← b.sum_repr p.2]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    simp only [show f = _ from funext hsum]
    exact continuous_finsetSum _ fun a _ => ((hcoord a).comp continuous_snd).mul
      ((TiltedIsing.Impl.Reference.continuous_gaussianCovarianceFunctional (b a)).comp
        (hdiag.comp continuous_fst))
  let S := Metric.closedBall (0 : Fin n → ℂ) B ×ˢ Metric.closedBall (0 : Algebra n) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := hS.bddAbove_image hf.norm.continuousOn
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro g hg X
  by_cases hx : X = 0
  · simp [hx]
  have hxpos : 0 < ‖X‖ := norm_pos_iff.mpr hx
  let Y := ((‖X‖⁻¹ : ℝ) : ℂ) • X
  have hY : ‖Y‖ = 1 := by
    simp only [Y, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg X), inv_mul_cancel₀ hxpos.ne']
  have hgY : (g, Y) ∈ S := by
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (pi_norm_le_iff_of_nonneg hB).mpr hg
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hY.le
  have hbound := (hK (Set.mem_image_of_mem _ hgY)).trans (le_max_right 1 K)
  change ‖gaussianCovarianceFunctional (Matrix.diagonal g) Y‖ ≤ max 1 K at hbound
  simp only [Y, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg X)] at hbound
  exact (div_le_iff₀ hxpos).mp (by simpa only [div_eq_mul_inv, mul_comm] using hbound)

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_terminalGaussian_log_fixed (n : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (g : Fin n → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ U : Algebra n, ‖U‖ < η →
          let z := gaussianCovarianceFunctional (Matrix.diagonal g) (NormedSpace.exp U)
          ‖z - 1‖ < 1 / 2 ∧ Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ C * ‖U‖ := by
  obtain ⟨K, hK, hgauss⟩ := lastMode_terminalGaussian_bound n B hB
  have hO := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Algebra n)).isBigO_sub
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hA
  let D := K * max 1 A
  have hD : 0 < D := mul_pos hK (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨min r (1 / (2 * D)), (3 / 2) * D, lt_min hr (by positivity), by positivity, ?_⟩
  intro g hg U hU z
  have heU := he (dist_zero_right U ▸ lt_of_lt_of_le hU (min_le_left _ _))
  simp only [NormedSpace.exp_zero, sub_zero] at heU
  have hz : ‖z - 1‖ ≤ D * ‖U‖ := by
    rw [show z - 1 = gaussianCovarianceFunctional (Matrix.diagonal g) (NormedSpace.exp U - 1)
      from by simp only [z, map_sub, lastMode_terminalGaussian_one]]
    exact (hgauss g hg _).trans
      (by dsimp only [D]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (heU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U))) hK.le)
  have hzsmall : ‖z - 1‖ < 1 / 2 := hz.trans_lt (by
    have h := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp
      (hU.trans_le (min_le_right _ _))
    nlinarith)
  have hzne : z ≠ 0 := by
    intro hz0
    simp [hz0] at hzsmall
    norm_num at hzsmall
  refine ⟨hzsmall, Complex.exp_log hzne, ?_⟩
  have hlog := Complex.norm_log_one_add_half_le_self hzsmall.le
  rw [show 1 + (z - 1) = z by ring] at hlog
  exact hlog.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz (by norm_num))

set_option backward.isDefEq.respectTransparency false in
/-- For any bounded number of terminal modes, the logarithm of their
normalized Gaussian moment is controlled by the interaction in rescaled
field units. Both the smallness threshold and the bound are uniform over
the terminal covariance coefficients in a fixed disk (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalGaussian_log_of_boundedModes (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ n ≤ b, ∀ (g : Fin n → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ U : Algebra n, ‖U‖ < η →
          let z := gaussianCovarianceFunctional (Matrix.diagonal g) (NormedSpace.exp U)
          ‖z - 1‖ < 1 / 2 ∧ Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ C * ‖U‖ := by
  induction b with
  | zero =>
    obtain ⟨η, C, hη, hC, h⟩ := lastMode_terminalGaussian_log_fixed 0 B hB
    refine ⟨η, C, hη, hC, ?_⟩
    intro n hn
    have hz : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact h
  | succ b ih =>
    obtain ⟨η, C, hη, hC, h⟩ := ih
    obtain ⟨η', C', hη', hC', h'⟩ := lastMode_terminalGaussian_log_fixed (b + 1) B hB
    refine ⟨min η η', max C C', lt_min hη hη',
      hC.trans_le (le_max_left _ _), ?_⟩
    intro n hn g hg U hU z
    rcases Nat.lt_or_eq_of_le hn with hn | rfl
    · obtain ⟨ha, hb, hc⟩ := h n (Nat.le_of_lt_succ hn) g hg U
        (hU.trans_le (min_le_left _ _))
      exact ⟨ha, hb, hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg U))⟩
    · obtain ⟨ha, hb, hc⟩ := h' g hg U (hU.trans_le (min_le_right _ _))
      exact ⟨ha, hb, hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U))⟩

private theorem lastMode_terminalGaussian_restrict {n m : ℕ}
    (e : Fin m ↪ Fin n) (g : Fin n → ℂ) (hg : ∀ i, i ∉ Set.range e → g i = 0)
    (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal g) X =
      gaussianCovarianceFunctional (Matrix.diagonal (g ∘ e))
        (ExteriorAlgebra.map (lastModeGridRestriction e) X) := by
  classical
  let A (i : Fin n) (j : Fin m) : ℂ := if e j = i then 1 else 0
  have h := LinearMap.congr_fun
    (firstStepGaussianLinearFunctional_naturality (Matrix.diagonal (g ∘ e)) A A) X
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  rw [show Matrix.of (fun i j => ∑ a, ∑ b,
      A i a * Matrix.diagonal (g ∘ e) a b * A j b) = Matrix.diagonal g from ?_] at h
  exact h.symm
  ext i j
  change (∑ a, ∑ b, A i a * Matrix.diagonal (g ∘ e) a b * A j b) = Matrix.diagonal g i j
  have hsum (a : Fin m) :
      (∑ b, A i a * Matrix.diagonal (g ∘ e) a b * A j b) = A i a * g (e a) * A j a := by
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
    · intro b _ hb
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · simp
  simp_rw [hsum]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hi
    rw [Finset.sum_eq_single a]
    · by_cases hj : e a = j <;> simp [A, hj]
    · intro b _ hb
      have hba : e b ≠ e a := fun h => hb (e.injective h)
      simp [A, hba]
    · simp
  · have hzero (a : Fin m) : A i a = 0 := ite_eq_right fun h => hi ⟨a, h⟩
    simp [hzero, Matrix.diagonal_apply, hg i hi]

set_option backward.isDefEq.respectTransparency false in
/-- Uniform logarithm estimate on the actual discarded terminal covariance
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The field map drops precisely the
zero covariance modes and rescales both colours by `√N`. Smallness is
measured on this rescaled interaction. -/
theorem lastMode_terminalGaussian_log_of_rescaledInteraction
    (F : DressedDispersionSourceExactZeroFamily) {H Ucap : ℝ} (hH : 0 < H) (hUcap : 0 ≤ Ucap) :
    ∃ ε η C : ℝ, 0 < ε ∧ 0 < η ∧ 0 < C ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      (T.scale : ℝ) * infraredScale M.infrared.shell S.J ≤ Ucap →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      let Z := M.bulk.referenceNormalization
      (∀ j < S.J, |Z (j + 1) / Z j - 1| ≤ ε) →
      ∀ (ω : Fin S.discarded → Fin 2) {d : ℕ}
        (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (V₀ : Algebra d), IsNilpotent V₀ →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
      let V := ExteriorAlgebra.map (lastModeGridRestriction e₀) V₀
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let L i := linearDispersion M.infrared.shell (ω i) (q i)
      let R i := localDispersion M.infrared.shell (ω i) (q i) - L i
      let g i := (Z S.J : ℂ) * ((adaptedInfraredCutoff M.infrared S.J (q i) : ℂ) /
        ((Z S.J : ℂ) * L i + R i))
      let active := Finset.univ.filter (fun i => g i ≠ 0)
      let e : Fin active.card ↪ Fin S.discarded :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm.toEmbedding.trans
          ⟨Subtype.val, Subtype.val_injective⟩
      let t : ℂ := Real.sqrt (T.scale : ℝ)
      let read := ExteriorAlgebra.map
        ((diracScalarGeneratorMap t id id).comp (lastModeGridRestriction e)) V
      ‖read‖ < η →
      let terminal ν x :=
        let L := linearDispersion M.infrared.shell ν x
        let R := localDispersion M.infrared.shell ν x - L
        (Z S.J : ℂ) * ((adaptedInfraredCutoff M.infrared S.J x : ℂ) / ((Z S.J : ℂ) * L + R))
      let terminalCov := Matrix.diagonal fun i =>
        if i ∈ Finset.univ.image e₀ then terminal (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))
        else 0
      let z := gaussianCovarianceFunctional terminalCov (IsNilpotent.exp V₀)
      ‖z - 1‖ < 1 / 2 ∧ Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ C * ‖read‖ := by
  classical
  obtain ⟨Bcard, _, hcard⟩ := lastMode_terminalSupport_card_le_of_matchedFamily F hH hUcap
  obtain ⟨ε, B, hε, hB, hcov⟩ := lastMode_terminalCovariance_le_of_matchedFamily F hH
  obtain ⟨η, C, hη, hC, hlog⟩ := lastMode_terminalGaussian_log_of_boundedModes ⌈Bcard⌉₊ B hB
  refine ⟨ε, η, C, hε, hη, hC, ?_⟩
  intro a β δ w Dk M hPhys T y S hshape hstop hNear Z hratio ω d grid V₀ hV₀ Γ τ e₀
    V q L R g active e t read hread terminal terminalCov z
  have hcard' : active.card ≤ ⌈Bcard⌉₊ :=
    Nat.cast_le.mp ((hcard a M hPhys S hshape hstop ω).trans (Nat.le_ceil Bcard))
  let g' (i : Fin active.card) := g (e i) / (T.scale : ℂ)
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hg' (i : Fin active.card) : ‖g' i‖ ≤ B := by
    dsimp only [g']
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN]
    exact hcov a M hPhys S hshape hNear hratio (e i) (ω (e i))
  have he : ∀ i, i ∉ Set.range e → g i = 0 := by
    intro i hi
    by_contra hg
    let ai : active := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
    exact hi ⟨Fintype.equivFinOfCardEq (Fintype.card_coe active) ai, by simp [e, ai]⟩
  have ht : t ^ 2 = (T.scale : ℂ) := by
    simpa only [t, Complex.ofReal_pow, Complex.ofReal_natCast] using
      congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt hN.le)
  have hN₀ : (T.scale : ℂ) ≠ 0 := by exact_mod_cast T.scale.pos.ne'
  have hscale : t ^ 2 • Matrix.diagonal g' = Matrix.diagonal (g ∘ e) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [ht, g', mul_div_cancel₀ _ hN₀]
    · simp [Matrix.diagonal_apply_ne _ hij]
  let Rmap := ExteriorAlgebra.map ((diracScalarGeneratorMap t id id).comp (lastModeGridRestriction e))
  have hz : z = gaussianCovarianceFunctional (Matrix.diagonal g') (NormedSpace.exp read) := by
    have hmap : Continuous Rmap := Rmap.toLinearMap.toContinuousLinearMap.continuous
    have h := LinearMap.congr_fun (gaussianCovarianceFunctional_scalar_change
      (Matrix.diagonal (g ∘ e)) (Matrix.diagonal g') t hscale)
      (ExteriorAlgebra.map (lastModeGridRestriction e) (NormedSpace.exp V))
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map] at h
    change gaussianCovarianceFunctional (Matrix.diagonal g') (Rmap (NormedSpace.exp V)) = _ at h
    rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) Rmap hmap V (by
      rw [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball]
      exact edist_lt_top _ _)] at h
    have hExp : NormedSpace.exp V = IsNilpotent.exp V := by
      obtain ⟨k, hk⟩ := hV₀.map (ExteriorAlgebra.map (lastModeGridRestriction e₀))
      rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
      refine tsum_eq_sum (s := Finset.range k) (fun i hi => ?_)
      have hki : k ≤ i := by simpa using hi
      rw [pow_eq_zero_of_le hki hk, smul_zero]
    have hdiscarded : z = gaussianCovarianceFunctional (Matrix.diagonal g) (NormedSpace.exp V) := by
      rw [hExp]
      change gaussianCovarianceFunctional terminalCov (IsNilpotent.exp V₀) = _
      rw [S.discardedGridRestriction_terminalGaussian M ω grid, IsNilpotent.map_exp hV₀]
    exact hdiscarded.trans ((lastMode_terminalGaussian_restrict e g he _).trans h.symm)
  rw [hz]
  exact hlog active.card hcard' g' hg' read hread

end TiltedIsing.Impl.Transfer
