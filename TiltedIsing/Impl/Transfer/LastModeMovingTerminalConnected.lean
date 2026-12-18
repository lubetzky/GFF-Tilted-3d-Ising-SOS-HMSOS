-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.TorusFirstTreesLocalCumulantContinuity
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Connected output of the terminal contraction with selected fields -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Filter
open scoped FirstSourceGaussianBanach Topology

private theorem lastMode_terminalPartialMoment_one {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
    finiteVolumeShellMoment C ξ ψ 1 = 1 := by
  have h := externalCovarianceFunctional_separated C (1 : Algebra m) (1 : Algebra d)
  simp only [map_one, mul_one] at h
  have hg : gaussianCovarianceFunctional C 1 = 1 := by
    simpa using gaussianCovarianceFunctional_pairWord C (r := 0) Fin.elim0 Fin.elim0
  simpa only [finiteVolumeShellMoment, map_one, hg, one_smul] using h

private theorem lastMode_uniformLinearBound_of_compact
    {P E F : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : P → E →ₗ[ℂ] F) (S : Set P) (hS : IsCompact S)
    (hA : Continuous (fun p : P × E => A p.1 p.2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ S, ∀ X : E, ‖A p X‖ ≤ K * ‖X‖ := by
  let W := S ×ˢ Metric.closedBall (0 : E) 1
  have hW : IsCompact W := hS.prod (isCompact_closedBall _ _)
  obtain ⟨K, hK⟩ := hW.bddAbove_image hA.norm.continuousOn
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro p hp X
  by_cases hx : X = 0
  · simp [hx]
  have hxpos : 0 < ‖X‖ := norm_pos_iff.mpr hx
  let Y := ((‖X‖⁻¹ : ℝ) : ℂ) • X
  have hY : ‖Y‖ = 1 := by
    simp only [Y, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg X), inv_mul_cancel₀ hxpos.ne']
  have hpY : (p, Y) ∈ W :=
    ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hY.le⟩
  have hbound := (hK (Set.mem_image_of_mem _ hpY)).trans (le_max_right 1 K)
  change ‖A p Y‖ ≤ max 1 K at hbound
  simp only [Y, map_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg X)] at hbound
  exact (div_le_iff₀ hxpos).mp (by simpa only [div_eq_mul_inv, mul_comm] using hbound)

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_terminalPartialMoment_bound {n m d : ℕ}
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ X : Algebra n, ‖finiteVolumeShellMoment (Matrix.diagonal g) ξ ψ X‖ ≤ K * ‖X‖ := by
  let P := Fin m → ℂ
  let E := Algebra n
  let A (g : P) : E →ₗ[ℂ] Algebra d := (externalCovarianceFunctional
    (Matrix.diagonal g)).comp (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap
  have h₁ : Continuous (fun p : P × E => Matrix.diagonal p.1) := by
    fun_prop
  let L : E →ₗ[ℂ] GaussianExternalAlgebra m d :=
    (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap
  have h₂ : Continuous (fun p : P × E => L p.2) :=
    L.continuous_of_finiteDimensional.comp continuous_snd
  let pairMap : P × E → Matrix (Fin m) (Fin m) ℂ × GaussianExternalAlgebra m d :=
    fun p => (Matrix.diagonal p.1, L p.2)
  have hp : Continuous pairMap := h₁.prodMk h₂
  let contract : Matrix (Fin m) (Fin m) ℂ × GaussianExternalAlgebra m d → Algebra d :=
    fun p => externalCovarianceFunctional p.1 p.2
  have hc : Continuous contract :=
    torusFirstTrees_continuous_externalCovarianceFunctional (n := m) (d := d)
  have hA : Continuous (fun p : P × E => A p.1 p.2) := by
    change Continuous (contract ∘ pairMap)
    exact hc.comp hp
  let S := Metric.closedBall (0 : P) B
  obtain ⟨K, hK, h⟩ := lastMode_uniformLinearBound_of_compact A S
    (isCompact_closedBall _ _) hA
  refine ⟨K, hK, fun g hg X => h g ?_ X⟩
  simpa only [S, Metric.mem_closedBall, dist_zero_right] using (pi_norm_le_iff_of_nonneg hB).mpr hg

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_connectedInteraction_normalized_near_one (d : ℕ) :
    ∃ η A : ℝ, 0 < η ∧ 0 < A ∧ ∀ Z : Algebra d, ‖Z - 1‖ < η →
      grassmannScalarPart d Z ≠ 0 ∧
      ‖finiteVolumeConnectedInteraction ((grassmannScalarPart d Z)⁻¹ • Z)‖ ≤ A * ‖Z - 1‖ := by
  let f (Z : Algebra d) := finiteVolumeConnectedInteraction ((grassmannScalarPart d Z)⁻¹ • Z)
  have hscalar := (grassmannScalarPart d).toContinuousLinearMap.differentiableAt (x := 1)
  have hnorm : DifferentiableAt ℂ (fun Z : Algebra d => (grassmannScalarPart d Z)⁻¹ • Z) 1 :=
    (hscalar.inv (by change grassmannScalarPart d 1 ≠ 0; rw [referenceUV_scalarPart_one]; exact one_ne_zero)).smul
      differentiableAt_id
  have hf : DifferentiableAt ℂ f 1 := by
    dsimp only [f, finiteVolumeConnectedInteraction]
    apply DifferentiableAt.fun_sum
    intro r _
    exact ((hnorm.sub (differentiableAt_const (1 : Algebra d))).pow r).const_smul
      (((-1 : ℂ) ^ (r - 1)) / (r : ℂ))
  have hf₁ : f 1 = 0 := by
    simp only [f, referenceUV_scalarPart_one, inv_one, one_smul, finiteVolumeConnectedInteraction, sub_self]
    apply Finset.sum_eq_zero
    intro r hr
    rw [zero_pow (Finset.mem_erase.mp hr).1, smul_zero]
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp hf.isBigO_sub
  have hn : ∀ᶠ Z : Algebra d in 𝓝 (1 : Algebra d), grassmannScalarPart d Z ≠ 0 :=
    (grassmannScalarPart d).toContinuousLinearMap.continuous.continuousAt.eventually_ne
      (by change grassmannScalarPart d 1 ≠ 0; rw [referenceUV_scalarPart_one]; exact one_ne_zero)
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.mp (hn.and hA)
  refine ⟨η, max 1 A, hη, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Z hZ
  obtain ⟨hz, hF⟩ := h (show dist Z 1 < η from by rwa [dist_eq_norm])
  rw [hf₁, sub_zero] at hF
  exact ⟨hz, hF.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual terminal Gaussian, with the two selected modes surviving, has a
nonzero vacuum and a connected interaction of order the rescaled input norm.
The constants are common over a bounded number of active discarded modes and
a common bound on their rescaled covariance (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalSelectedConnected_le (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ m ≤ b, ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ U : Algebra (m + 2), ‖U‖ < η →
          let Z := finiteVolumeShellMoment (Matrix.diagonal g)
            (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
            (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
            (NormedSpace.exp U)
          grassmannScalarPart 2 Z ≠ 0 ∧
            ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Z)⁻¹ • Z)‖ ≤ C * ‖U‖ := by
  have fixed (m : ℕ) : ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ U : Algebra (m + 2), ‖U‖ < η →
          let Z := finiteVolumeShellMoment (Matrix.diagonal g)
            (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
            (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
            (NormedSpace.exp U)
          grassmannScalarPart 2 Z ≠ 0 ∧
            ‖finiteVolumeConnectedInteraction ((grassmannScalarPart 2 Z)⁻¹ • Z)‖ ≤ C * ‖U‖ := by
    let ξ := lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2))
    let ψ := lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))
    obtain ⟨K, hK, hmoment⟩ := lastMode_terminalPartialMoment_bound ξ ψ B hB
    obtain ⟨ρ, A, hρ, hA, hlog⟩ := lastMode_connectedInteraction_normalized_near_one 2
    obtain ⟨L, hL⟩ := Asymptotics.isBigO_iff.mp
      (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Algebra (m + 2))).isBigO_sub
    obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hL
    let D := K * max 1 L
    have hD : 0 < D := mul_pos hK (zero_lt_one.trans_le (le_max_left _ _))
    refine ⟨min r (ρ / D), A * D, lt_min hr (div_pos hρ hD), mul_pos hA hD, ?_⟩
    intro g hg U hU Z
    have hE := he (dist_zero_right U ▸ hU.trans_le (min_le_left _ _))
    simp only [NormedSpace.exp_zero, sub_zero] at hE
    have heq : Z - 1 = finiteVolumeShellMoment (Matrix.diagonal g) ξ ψ (NormedSpace.exp U - 1) := by
      conv_lhs => rw [← lastMode_terminalPartialMoment_one (Matrix.diagonal g) ξ ψ]
      simp only [finiteVolumeShellMoment, map_sub, Z, ξ, ψ]
    have hz : ‖Z - 1‖ ≤ D * ‖U‖ := by
      rw [heq]
      exact (hmoment g hg _).trans (by
        dsimp only [D]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hE.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hK.le)
    have hz' : ‖Z - 1‖ < ρ := hz.trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ hD).mp (hU.trans_le (min_le_right _ _)))
    obtain ⟨hn, hb⟩ := hlog Z hz'
    exact ⟨hn, hb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz hA.le)⟩
  induction b with
  | zero =>
    obtain ⟨η, C, hη, hC, h⟩ := fixed 0
    refine ⟨η, C, hη, hC, ?_⟩
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    exact h
  | succ b ih =>
    obtain ⟨η, C, hη, hC, h⟩ := ih
    obtain ⟨η', C', hη', hC', h'⟩ := fixed (b + 1)
    refine ⟨min η η', max C C', lt_min hη hη', hC.trans_le (le_max_left _ _), ?_⟩
    intro m hm g hg U hU Z
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · obtain ⟨hn, hb⟩ := h m (Nat.le_of_lt_succ hm) g hg U (hU.trans_le (min_le_left _ _))
      exact ⟨hn, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg U))⟩
    · obtain ⟨hn, hb⟩ := h' g hg U (hU.trans_le (min_le_right _ _))
      exact ⟨hn, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U))⟩

end TiltedIsing.Impl.Transfer
