-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # Finite-window pinned Gaussian variation majorant

For every fixed positive window width, the pinned bare measure has an exponential
total-variation bound. The theta series is covered by finitely many periods of length at
least one, and the potential is bounded on the full torus (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Classical MeasureTheory
open Filter
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open scoped BigOperators ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private def packet9PinnedResidueEquiv (k : ℕ) (hk : 0 < k) : Fin k × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + k * p.2
  invFun n := (⟨(n % (k : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos n (by exact_mod_cast hk : (0 : ℤ) < k)
    omega⟩, n / (k : ℤ))
  left_inv := by
    rintro ⟨i, n⟩
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    have hi : (i.val : ℤ) < k := by exact_mod_cast i.isLt
    have hi₀ : (0 : ℤ) ≤ i.val := by positivity
    apply Prod.ext
    · apply Fin.ext
      change (((i.val : ℤ) + k * n) % k).toNat = i.val
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi₀ hi]
      simp
    · change ((i.val : ℤ) + k * n) / k = n
      rw [Int.add_mul_ediv_left _ _ hk'.ne', Int.ediv_eq_zero_of_lt hi₀ hi, zero_add]
  right_inv n := by
    have hn := Int.emod_nonneg n (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
    change ((n % (k : ℤ)).toNat : ℤ) + k * (n / (k : ℤ)) = n
    rw [Int.toNat_of_nonneg hn, Int.emod_add_mul_ediv]

private theorem packet9_theta_gaussian_summable (L : ℝ) (_hL : 0 < L) (u : ℝ) :
    Summable fun n : ℤ => referenceUV_gauss0 (u + L * n) := by
  have hbase := referenceUV_summable_int_exp_neg_mul_sq
    (c := L^2 / 2) (by positivity : 0 < L^2 / 2)
  refine Summable.of_norm_bounded (hbase.mul_left (Real.exp (u^2))) fun n => ?_
  rw [Real.norm_of_nonneg (by unfold referenceUV_gauss0; positivity)]
  unfold referenceUV_gauss0
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (u + L * n)^2 + u^2 - (L * n)^2 / 2 := by
    nlinarith [sq_nonneg (L * (n : ℝ) + 2*u)]
  nlinarith [hsq]

private theorem packet9_theta_cover (L : ℝ) (hL : 0 < L) (k : ℕ) (hk : 0 < k)
    (hbig : 1 ≤ (k : ℝ) * L) :
    referenceUV_theta L = fun u =>
      ∑ i : Fin k, referenceUV_theta ((k : ℝ) * L) (u + L * (i.val : ℝ)) := by
  funext u
  let F : Fin k × ℤ → ℝ := fun p =>
    referenceUV_gauss0 ((u + L * (p.1.val : ℝ)) + ((k : ℝ) * L) * (p.2 : ℝ))
  have hs : Summable F := (summable_prod_of_nonneg (fun p => by
    exact (Real.exp_pos _).le)).mpr
    ⟨fun i => referenceUV_thetaSum_summable
      (fun x => (referenceUV_gaussJet_le x).1) hbig (u + L * (i.val : ℝ)),
      Summable.of_finite⟩
  unfold referenceUV_theta referenceUV_thetaSum
  rw [← (packet9PinnedResidueEquiv k hk).tsum_eq, ← tsum_fintype (L := .unconditional _)
    (fun i : Fin k => ∑' n : ℤ, F (i,n)), ← hs.tsum_prod]
  apply tsum_congr
  rintro ⟨i, n⟩
  simp only [packet9PinnedResidueEquiv, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, F]
  congr 1
  ring

private theorem packet9_theta_continuous_pos (L : ℝ) (hL : 0 < L) :
    Continuous (referenceUV_theta L) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let s : Set ℝ := Metric.closedBall x 1
  let R : ℝ := |x| + 1
  let b : ℤ → ℝ := fun n => Real.exp (R^2) * Real.exp (-(L^2/2) * (n : ℝ)^2)
  have hb : Summable b := by
    simpa [b, ← Real.exp_add, mul_comm] using
      (referenceUV_summable_int_exp_neg_mul_sq
        (c := L^2/2) (by positivity : 0 < L^2/2)).mul_left (Real.exp (R^2))
  have hbound : ∀ (n : ℤ) y, y ∈ s →
      ‖referenceUV_gauss0 (y + L * (n : ℝ))‖ ≤ b n := by
    intro n y hy
    have hyR : |y| ≤ R := by
      have hdist : |y-x| ≤ 1 := by
        simpa [Real.dist_eq] using (Metric.mem_closedBall.mp hy)
      have hupper : y ≤ |x| + 1 := by
        calc y = (y-x) + x := by ring
          _ ≤ |y-x| + |x| := add_le_add (le_abs_self _) (le_abs_self _)
          _ ≤ |x| + 1 := by linarith
      have hxlower : -|x| ≤ x := (abs_le.mp (le_rfl : |x| ≤ |x|)).1
      have hlower : -(|x| + 1) ≤ y := by
        have h := abs_le.mp (show |y-x| ≤ 1 from hdist)
        linarith [hxlower]
      exact abs_le.mpr (by constructor <;> dsimp [R] at * <;> linarith)
    rw [Real.norm_of_nonneg (by unfold referenceUV_gauss0; positivity)]
    change Real.exp (-(y + L * (n : ℝ))^2) ≤ b n
    dsimp [b]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (y + L*n)^2 + y^2 - (L*n)^2/2 := by
      nlinarith [sq_nonneg (L * (n : ℝ) + 2*y)]
    have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
    have hy2 : y^2 ≤ R^2 := by
      have hyabs := abs_le.mp hyR
      nlinarith [sq_abs y, sq_abs R]
    nlinarith [hsq]
  have hcontOn : ContinuousOn (referenceUV_thetaSum referenceUV_gauss0 L) s := by
    apply continuousOn_tsum (f := fun (n : ℤ) (y : ℝ) =>
      referenceUV_gauss0 (y + L * (n : ℝ))) (u := b)
    · intro n
      change ContinuousOn (fun y : ℝ =>
        Real.exp (-(y + L * (n : ℝ))^2)) s
      fun_prop
    · exact hb
    · exact hbound
  have hsnhds : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x one_pos
  have hx : ContinuousAt (referenceUV_thetaSum referenceUV_gauss0 L) x :=
    hcontOn.continuousAt hsnhds
  simpa [referenceUV_theta] using hx

private theorem packet9_theta_global_bound (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |referenceUV_theta L u| ≤ C := by
  let k : ℕ := ⌈L⁻¹⌉₊ + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hceil : L⁻¹ ≤ (⌈L⁻¹⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil (L⁻¹)
  have hkbound : L⁻¹ ≤ (k : ℝ) := by
    calc L⁻¹ ≤ (⌈L⁻¹⌉₊ : ℝ) := hceil
      _ ≤ (k : ℝ) := by dsimp [k]; push_cast; norm_num
  have hbig : 1 ≤ (k : ℝ) * L := by
    have hinv : L⁻¹ * L = 1 := by field_simp
    calc 1 = L⁻¹ * L := hinv.symm
      _ ≤ (k : ℝ) * L := mul_le_mul_of_nonneg_right hkbound hL.le
  let C₀ : ℝ := 10 * ∑' n : ℤ, Real.exp (-(1/16) * (n : ℝ)^2)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨(k : ℝ) * C₀, by positivity, ?_⟩
  intro u
  rw [packet9_theta_cover L hL k hk hbig]
  have hlarge : ∀ x, |referenceUV_theta ((k : ℝ)*L) x| ≤ C₀ := by
    intro x
    have h := referenceUV_thetaSum_le
      (fun y => (referenceUV_gaussJet_le y).1) hbig x
    have h' : |referenceUV_theta ((k : ℝ)*L) x| ≤ C₀ *
        Real.exp (-‖(x : AddCircle ((k:ℝ)*L))‖^2 / 4) := by
      simpa [C₀, referenceUV_theta] using h
    calc
      |referenceUV_theta ((k : ℝ)*L) x| ≤ C₀ *
          Real.exp (-‖(x : AddCircle ((k:ℝ)*L))‖^2 / 4) := h'
      _ ≤ C₀ := by
        have he : Real.exp (-‖(x : AddCircle ((k:ℝ)*L))‖^2 / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
        calc
          C₀ * Real.exp (-‖(x : AddCircle ((k:ℝ)*L))‖^2 / 4) ≤ C₀ * 1 :=
            mul_le_mul_of_nonneg_left he hC₀
          _ = C₀ := by rw [mul_one]
  calc
    |∑ i : Fin k, referenceUV_theta ((k : ℝ)*L) (u + L * (i.val : ℝ))| ≤
        ∑ i : Fin k, |referenceUV_theta ((k : ℝ)*L) (u + L * (i.val : ℝ))| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sum_le Finset.univ (fun i : Fin k => referenceUV_theta ((k : ℝ)*L)
              (u + L * (i.val : ℝ))))
    _ ≤ ∑ _i : Fin k, C₀ := Finset.sum_le_sum fun i _ => hlarge _
    _ = (k : ℝ) * C₀ := by simp

private theorem packet9_gaussianPotential_continuous_and_bound (L : ℝ) (hL : 0 < L) :
    Continuous (referenceUV_gaussianTorusPotential L) ∧
      ∃ B : ℝ, 1 ≤ B ∧ ∀ z, ‖referenceUV_gaussianTorusPotential L z‖ ≤ B := by
  have hθc : Continuous (referenceUV_thetaCircle L) := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff]
    exact (packet9_theta_continuous_pos L hL).congr fun u =>
      (referenceUV_thetaCircle_coe L u).symm
  obtain ⟨C, hC, hθ⟩ := packet9_theta_global_bound L hL
  have hθcircle : ∀ z : AddCircle L, |referenceUV_thetaCircle L z| ≤ C := by
    intro z
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective z
    rw [← hx, referenceUV_thetaCircle_coe]
    exact hθ x
  let B₀ := Real.pi⁻¹ * C^2
  let B := max 1 B₀
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  refine ⟨?_, B, le_max_left _ _, ?_⟩
  · unfold referenceUV_gaussianTorusPotential
    fun_prop
  · intro z
    have hnorm : ‖referenceUV_gaussianTorusPotential L z‖ =
        Real.pi⁻¹ * |referenceUV_thetaCircle L z.1| * |referenceUV_thetaCircle L z.2| := by
      simp [referenceUV_gaussianTorusPotential, abs_of_pos Real.pi_pos]
    rw [hnorm]
    dsimp [B, B₀]
    have h1' := hθcircle z.1
    have h2' := hθcircle z.2
    have hCnonneg : 0 ≤ C := hC
    have hprod := mul_le_mul h1' h2' (abs_nonneg _) hCnonneg
    have hpi : 0 ≤ Real.pi⁻¹ := by positivity
    calc
      Real.pi⁻¹ * |referenceUV_thetaCircle L z.1| * |referenceUV_thetaCircle L z.2|
          ≤ Real.pi⁻¹ * C^2 := by
              nlinarith [mul_le_mul_of_nonneg_left hprod hpi]
      _ ≤ max 1 (Real.pi⁻¹ * C^2) := le_max_right _ _

private theorem packet9_toSquareTorus_continuous (L : ℝ) :
    Continuous (referenceUV_toSquareTorus L) :=
  ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)

/-- At each positive finite width, the actual pinned Gaussian bare measure has an exponential
total-variation majorant, with its base allowed to depend on the window (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeWindowPinnedGaussianVariation_norm_le_pow (w : Window) :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ r (j : Fin (2*r+0)),
      (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) j).variation
        Set.univ ≤ (A : ℝ≥0∞)^r := by
  obtain ⟨hVcont, B, hB, hV⟩ := packet9_gaussianPotential_continuous_and_bound w.L w.pos
  let V : ℝ≥0 := ⟨B, le_trans (by norm_num : (0:ℝ) ≤ 1) hB⟩
  have hV1 : 1 ≤ V := by exact_mod_cast hB
  let ball : Set (ℝ × ℝ) := Metric.closedBall 0 (w.L/2)
  let Q : ℝ≥0 := ⟨max 1 (volume ball).toReal, le_max_of_le_left (by norm_num)⟩
  have hQ1 : 1 ≤ Q := by exact_mod_cast (le_max_left 1 (volume ball).toReal)
  let A : ℝ≥0 := V * Q^2
  refine ⟨A, ?_, ?_⟩
  · calc
      (1 : ℝ≥0) = 1 * 1 := by norm_num
      _ ≤ V * Q^2 := mul_le_mul hV1 (one_le_pow₀ hQ1) (by norm_num) (by norm_num)
  · intro r j
    let μr : Measure (ReferenceUVBarePositions r 0) := Measure.pi
      (fun i : Fin (2*r+0) => if i = j then Measure.dirac (0 : ℝ × ℝ)
        else volume.restrict ball)
    let Pr : ReferenceUVBarePositions r 0 → ℂ :=
      referenceUV_barePotentialDensity w.L (referenceUV_gaussianTorusPotential w.L)
    have hmr : ∀ i : Fin (2*r+0), IsFiniteMeasure
        (if i = j then Measure.dirac (0 : ℝ × ℝ) else volume.restrict ball) := by
      intro i
      split_ifs
      · infer_instance
      · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    letI : ∀ i : Fin (2*r+0), IsFiniteMeasure
        (if i = j then Measure.dirac (0 : ℝ × ℝ) else volume.restrict ball) := hmr
    have hPcont : Continuous Pr := by
      unfold Pr referenceUV_barePotentialDensity
      apply continuous_finsetProd
      intro i hi
      exact (hVcont.comp (packet9_toSquareTorus_continuous w.L)).comp
        ((continuous_apply _).sub (continuous_apply _))
    have hPbound (x : ReferenceUVBarePositions r 0) : ‖Pr x‖ ≤ (V : ℝ)^r := by
      unfold Pr referenceUV_barePotentialDensity
      rw [norm_prod]
      calc ∏ i : Fin r, (‖referenceUV_gaussianTorusPotential w.L
          (referenceUV_toSquareTorus w.L
            (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))‖) ≤
          ∏ _i : Fin r, (V : ℝ) := Finset.prod_le_prod₀
            (fun _ _ => norm_nonneg _) (fun i _ => hV _)
        _ = (V : ℝ)^r := by simp
    have hpr : Integrable Pr μr := by
      apply Integrable.of_bound
        hPcont.aestronglyMeasurable
        ((V : ℝ)^r)
      exact Filter.Eventually.of_forall hPbound
    have hballTop : volume ball ≠ ∞ :=
      (isCompact_closedBall (0 : ℝ × ℝ) (w.L/2)).measure_ne_top
    have hball : volume ball ≤ (Q : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hballTop]
      exact (ENNReal.ofReal_le_coe).2 (by
        dsimp [Q]
        exact le_max_right _ _)
    have hQtoENN : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) := by exact_mod_cast hQ1
    have hfactor : ∀ i : Fin (2*r+0),
        (if i = j then Measure.dirac (0 : ℝ × ℝ) else volume.restrict ball) Set.univ
          ≤ (Q : ℝ≥0∞) := by
      intro i
      split_ifs with hij
      · simp [measure_univ, hQtoENN]
      · rw [Measure.restrict_apply_univ]
        exact hball
    have hmass : μr Set.univ ≤ (Q : ℝ≥0∞)^(2*r) := by
      rw [Measure.pi_univ]
      calc ∏ i : Fin (2*r+0),
          (if i = j then Measure.dirac (0 : ℝ × ℝ) else volume.restrict ball) Set.univ
          ≤ ∏ _i : Fin (2*r+0), (Q : ℝ≥0∞) := by
            apply Finset.prod_le_prod₀
            · intro i hi; exact bot_le
            · intro i hi; exact hfactor i
        _ = (Q : ℝ≥0∞)^(2*r) := by simp
    change (μr.withDensityᵥ Pr).variation Set.univ ≤ _
    rw [Measure.variation_withDensityᵥ hpr]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hden : ∀ x, ‖Pr x‖ₑ ≤ (V : ℝ≥0∞)^r := by
      intro x
      have hnn : ‖Pr x‖₊ ≤ V^r := by exact_mod_cast hPbound x
      rw [enorm_eq_nnnorm]
      exact_mod_cast hnn
    calc
      (∫⁻ x, ‖Pr x‖ₑ ∂μr) ≤ ∫⁻ _ : ReferenceUVBarePositions r 0,
          (V : ℝ≥0∞)^r ∂μr := by
            apply lintegral_mono
            exact hden
      _ = (V : ℝ≥0∞)^r * μr Set.univ := by rw [lintegral_const]
      _ ≤ (V : ℝ≥0∞)^r * (Q : ℝ≥0∞)^(2*r) := by
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (A : ℝ≥0∞)^r := by
        rw [show (A : ℝ≥0∞) = (V : ℝ≥0∞) * (Q : ℝ≥0∞)^2 by simp [A]]
        rw [mul_pow, pow_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
