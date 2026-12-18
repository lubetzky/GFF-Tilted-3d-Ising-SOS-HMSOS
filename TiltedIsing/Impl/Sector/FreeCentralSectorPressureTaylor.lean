-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureHessian

import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniform cubic remainder of the free pressure -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Filter
open scoped Topology Matrix ContDiff

noncomputable section

private theorem pressureLine_iteratedDeriv_eq (s v : ℝ × ℝ) (u : ℝ)
    (hu : s + u • v ∈ freeSectorLogWeightLiquidDomain) (j : ℕ) (hj : j ≤ 3) :
    iteratedDeriv j (fun r : ℝ => freeSectorLogWeightPressure (s + r • v)) u =
      iteratedFDeriv ℝ j freeSectorLogWeightPressure (s + u • v) (fun _ => v) := by
  let U := freeSectorLogWeightLiquidDomain
  let U' := (fun z : ℝ × ℝ => s + z) ⁻¹' U
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g (z : ℝ × ℝ) := freeSectorLogWeightPressure (s + z)
  have hU' : IsOpen U' := isOpen_freeSectorLogWeightLiquidDomain.preimage (by fun_prop)
  have hW : IsOpen (A ⁻¹' U') := hU'.preimage A.continuous
  have hu' : A u ∈ U' := hu
  have hg : ContDiffOn ℝ 3 g U' :=
    freeSectorLogWeightPressure_contDiffOn.comp (by fun_prop) fun _ h => h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ j (g ∘ A) u (fun _ => 1) = _
  rw [← iteratedFDerivWithin_of_isOpen j hW hu',
    A.iteratedFDerivWithin_comp_right hg hU'.uniqueDiffOn hW.uniqueDiffOn hu' (by exact_mod_cast hj),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDerivWithin_of_isOpen j hU' hu',
    iteratedFDeriv_comp_add_left]
  simp only [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]

/-- The logarithms of the two matched weights. -/
def freeSectorLogWeights (ρ : OpenDensitySimplex) : ℝ × ℝ :=
  (Real.log (freeWeights ρ 1), Real.log (freeWeights ρ 2))

private theorem freeSectorLogWeights_mem (ρ : OpenDensitySimplex) :
    freeSectorLogWeights ρ ∈ freeSectorLogWeightLiquidDomain := by
  have h₁ := Transfer.freeWeights_positive ρ 1
  have h₂ := Transfer.freeWeights_positive ρ 2
  change (Real.exp (Real.log (freeWeights ρ 1)), Real.exp (Real.log (freeWeights ρ 2))) ∈
    freeSectorLiquidPairDomain
  rw [Real.exp_log h₁, Real.exp_log h₂]
  obtain ⟨ha, hb, hc⟩ := freeSectorWeights_triangle ρ
  exact ⟨h₁, h₂, ha, hb, hc⟩

private theorem continuous_freeSectorLogWeights : Continuous freeSectorLogWeights :=
  ((Transfer.continuous_freeWeights 1).log (fun ρ => (Transfer.freeWeights_positive ρ 1).ne')).prodMk
    ((Transfer.continuous_freeWeights 2).log (fun ρ => (Transfer.freeWeights_positive ρ 2).ne'))

/-- The degree-two pressure polynomial in the unreflected logarithmic
weight increments, based at the matched density. -/
def freeSectorPressureQuadratic (ρ : OpenDensitySimplex) (v : ℝ × ℝ) : ℝ :=
  let H := freeSectorNodeHessian ρ
  freeSectorPressure ρ + (ρ.1 1 * v.1 + ρ.1 2 * v.2) +
    (H 0 0 * v.1 ^ 2 - 2 * H 0 1 * v.1 * v.2 + H 1 1 * v.2 ^ 2) /
      (2 * (Real.pi * Real.sqrt H.det))

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. A compact set of matched interior
densities determines a common log-weight neighborhood and a common cubic
remainder constant. This is the pressure Taylor estimate before multiplying
by the torus volume and substituting the period-dual tilt. -/
def FreeSectorLogWeightPressureTaylorStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ ρ ∈ K, ∀ v : ℝ × ℝ, ‖v‖ ≤ δ →
      |freeSectorLogWeightPressure (freeSectorLogWeights ρ + v) -
        freeSectorPressureQuadratic ρ v| ≤ C * ‖v‖ ^ 3

/-- The compact-uniform pressure Taylor estimate at the matched sine weights. -/
theorem freeSectorLogWeightPressureTaylorStatement : FreeSectorLogWeightPressureTaylorStatement := by
  intro K hK
  by_cases hne : K.Nonempty
  · let S := freeSectorLogWeights '' K
    let U := freeSectorLogWeightLiquidDomain
    let P := freeSectorLogWeightPressure
    have hS : IsCompact S := hK.image continuous_freeSectorLogWeights
    have hSU : S ⊆ U := by
      rintro _ ⟨ρ, _, rfl⟩
      exact freeSectorLogWeights_mem ρ
    obtain ⟨δ, hδ, hΩU⟩ := hS.exists_cthickening_subset_open
      isOpen_freeSectorLogWeightLiquidDomain hSU
    let Ω := Metric.cthickening δ S
    let M (s : ℝ × ℝ) := ‖iteratedFDerivWithin ℝ 3 P U s‖
    have hΩ : IsCompact Ω := hS.cthickening
    have hΩne : Ω.Nonempty :=
      (hne.image freeSectorLogWeights).mono (Metric.self_subset_cthickening _)
    have hM : ContinuousOn M U :=
      (freeSectorLogWeightPressure_contDiffOn.continuousOn_iteratedFDerivWithin
        (by norm_num) isOpen_freeSectorLogWeightLiquidDomain.uniqueDiffOn).norm
    obtain ⟨x, hx, hmax⟩ := hΩ.exists_isMaxOn hΩne (hM.mono hΩU)
    let C := M x + 1
    have hC : 0 < C := by dsimp [C, M]; positivity
    refine ⟨C, δ, hC, hδ, fun ρ hρ v hv => ?_⟩
    let s := freeSectorLogWeights ρ
    let f (u : ℝ) := P (s + u • v)
    have hsS : s ∈ S := ⟨ρ, hρ, rfl⟩
    have hsU := hSU hsS
    have hpath (u : ℝ) (hu : u ∈ Icc 0 1) : s + u • v ∈ Ω := by
      apply Metric.mem_cthickening_of_dist_le _ s _ _ hsS
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hv
    have hIn (u : ℝ) (hu : u ∈ Icc 0 1) : ContDiffAt ℝ 3 f u := by
      have hP : ContDiffAt ℝ 3 P (s + u • v) :=
        freeSectorLogWeightPressure_contDiffOn.contDiffAt
          (isOpen_freeSectorLogWeightLiquidDomain.mem_nhds (hΩU (hpath u hu)))
      have hL : ContDiffAt ℝ 3 (fun y : ℝ => s + y • v) u := by fun_prop
      change ContDiffAt ℝ 3 (P ∘ fun y : ℝ => s + y • v) u
      exact hP.comp u hL
    have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    obtain ⟨u, hu, htaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := f) (n := 2) (by norm_num : (0 : ℝ) ≠ 1)
      (hI ▸ (fun j hj => (hIn j hj).contDiffWithinAt : ContDiffOn ℝ 3 f (Icc 0 1)))
    have hu' : u ∈ Icc (0 : ℝ) 1 := hI ▸ uIoo_subset_uIcc_self hu
    have h0 (j : ℕ) (hj : j ≤ 3) : iteratedDerivWithin j f (uIcc 0 1) 0 = iteratedDeriv j f 0 := by
      rw [hI]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hIn 0 ⟨le_rfl, zero_le_one⟩).of_le (by exact_mod_cast hj)) ⟨le_rfl, zero_le_one⟩
    have h₁ : Real.exp s.1 = freeWeights ρ 1 := Real.exp_log (Transfer.freeWeights_positive ρ 1)
    have h₂ : Real.exp s.2 = freeWeights ρ 2 := Real.exp_log (Transfer.freeWeights_positive ρ 2)
    have hzero : f 0 = freeSectorPressure ρ := by
      simp only [f, zero_smul, add_zero]
      exact freeSectorLogWeightPressure_eq ρ s h₁ h₂
    have hline : HasDerivAt (fun u : ℝ => s + u • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add s
    have hfirst : deriv f 0 = ρ.1 1 * v.1 + ρ.1 2 * v.2 := by
      have hP : HasFDerivAt P (freeSectorLogWeightPressureDerivative s) (s + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact freeSectorLogWeightPressure_hasFDerivAt s hsU
      have h := HasFDerivAt.comp_hasDerivAt 0 hP hline
      have hf : HasDerivAt f (freeSectorLogWeightPressureDerivative s v) 0 :=
        h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [hf.deriv]
      unfold freeSectorLogWeightPressureDerivative
      rw [freeSectorLogWeightGradient_eq ρ s h₁ h₂]
      rfl
    have hsecond := freeSectorLogWeightPressure_secondLine ρ s v h₁ h₂
    have heval : taylorWithinEval f 2 (uIcc 0 1) 0 1 = freeSectorPressureQuadratic ρ v := by
      rw [show 2 = 1 + 1 by decide, taylorWithinEval_succ, show 1 = 0 + 1 by decide,
        taylorWithinEval_succ]
      simp only [Nat.reduceAdd, h0 1 (by decide), h0 2 (by decide), iteratedDeriv_one]
      change iteratedDeriv 2 f 0 = _ at hsecond
      rw [hfirst, hsecond]
      simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, freeSectorPressureQuadratic,
        hzero, smul_eq_mul]
      ring
    have hthird : ‖iteratedDeriv 3 f u‖ ≤ C * ‖v‖ ^ 3 := by
      rw [pressureLine_iteratedDeriv_eq s v u (hΩU (hpath u hu')) 3 (by decide),
        ← iteratedFDerivWithin_of_isOpen 3 isOpen_freeSectorLogWeightLiquidDomain
          (hΩU (hpath u hu'))]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right ((hmax (hpath u hu')).trans (by dsimp [C]; linarith))
        (by positivity)
    rw [heval] at htaylor
    change |P (s + v) - freeSectorPressureQuadratic ρ v| ≤ _
    rw [show P (s + v) = f 1 by simp only [f, one_smul], htaylor]
    norm_num
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (by simpa only [Real.norm_eq_abs] using hthird)
  · exact ⟨1, 1, one_pos, one_pos, fun ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩

end

end TiltedIsing.Impl.RG

end
