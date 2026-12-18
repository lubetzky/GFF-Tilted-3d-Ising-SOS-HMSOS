-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCanonicalQuarticRevised
public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonRegressions
import Mathlib.Tactic

/-! # The first three prescribed prefixes in the units -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The beta of the physical Taylor history, expressed in canonical units
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem canonicalReferenceRawQuartic_betaV2 (D : AdaptedInfraredCutoffData)
    (u : ℕ → ℝ) (j : ℕ) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u k
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
    normalizedPureReferenceBeta D t j / Δ =
      (canonicalReferenceRawQuartic D t ρ j).re / Δ / (1 + ρ (j + 1)) ^ 2 - u j := by
  intro Δ t ρ
  have hΔ : Δ ≠ 0 := abs_ne_zero.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero
  rw [canonicalReferenceRawQuartic_beta, sub_div]
  change _ / (1 + ρ (j + 1)) ^ 2 / Δ - Δ * u j / Δ = _
  rw [mul_comm Δ, mul_div_cancel_right₀ _ hΔ, div_right_comm]

/-- Replay shell zero with the physical Taylor input and the outgoing quartic
converted to canonical units (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedComparison_shellZeroV2 (D : AdaptedInfraredCutoffData)
    {a : ℝ} {u : ℕ → ℝ} {J : ℕ} {V : (k : ℕ) → Action k} {ell z : ℕ → ℝ}
    (h₀ : bareCoordinate a = 4 * u 0) (h : PrintedPrescribedPrefix a u J V ell z) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u k
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
    ρ 0 = 0 ∧ z 0 = 0 ∧ V 0 = bare a ∧
    Functional.Step a 0 (fun _ => (bareCoordinate a, 0)) (V 1) ∧
    Jets 1 (V 1) (ell 1) (z 1) ∧ 1 + z 1 ≠ 0 ∧
    normalizedPureReferenceBeta D t 0 / Δ -
        (ell 1 / (1 + z 1)^2 - bareCoordinate a) / 4 =
      (canonicalReferenceRawQuartic D t ρ 0).re / Δ / (1 + ρ 1)^2 -
        ell 1 / (1 + z 1)^2 / 4 := by
  intro Δ t ρ
  obtain ⟨_, hz, hbare, hs, hj, hZ, _⟩ := printedComparison_shellZero D h₀ h
  refine ⟨(criticalCausalNormalization _).z_zero, hz, hbare, hs, hj, hZ, ?_⟩
  rw [canonicalReferenceRawQuartic_betaV2, h₀]
  ring

/-- Replay shell one with the physical Taylor input and the outgoing quartic
converted to canonical units (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedComparison_shellOneV2 (D : AdaptedInfraredCutoffData)
    {a : ℝ} {u : ℕ → ℝ} {J : ℕ} {V : (k : ℕ) → Action k} {ell z : ℕ → ℝ}
    (h₀ : bareCoordinate a = 4 * u 0) (hJ : 1 ≤ J) (h : PrintedPrescribedPrefix a u J V ell z) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u k
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (4 * u 1, z 1)]
    Functional.Step a 1 s (V 2) ∧ Jets 2 (V 2) (ell 2) (z 2) ∧ 1 + z 2 ≠ 0 ∧
    (∀ d q, HasSum (fun τ : ShellTree 1 => Functional.treeValue a 1 s d (Sum.inr τ) q)
      (V 2 d q - localQuartic 2 (4 * u 1) d q)) ∧
    normalizedPureReferenceBeta D t 1 / Δ - (ell 2 / (1 + z 2)^2 - 4 * u 1) / 4 =
      (canonicalReferenceRawQuartic D t ρ 1).re / Δ / (1 + ρ 2)^2 -
        ell 2 / (1 + z 2)^2 / 4 := by
  intro Δ t ρ s
  obtain ⟨hs, hj, hZ, hc, _⟩ := printedComparison_shellOne D h₀ hJ h
  refine ⟨hs, hj, hZ, hc, ?_⟩
  rw [canonicalReferenceRawQuartic_betaV2]
  ring

/-- Replay shell two with the physical Taylor input and the outgoing quartic
converted to canonical units (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedComparison_shellTwoV2 (D : AdaptedInfraredCutoffData)
    {a : ℝ} {u : ℕ → ℝ} {J : ℕ} {V : (k : ℕ) → Action k} {ell z : ℕ → ℝ}
    (h₀ : bareCoordinate a = 4 * u 0) (hJ : 2 ≤ J) (h : PrintedPrescribedPrefix a u J V ell z) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u k
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
    let s : ShellHistory 2 := ![(bareCoordinate a, 0), (4 * u 1, z 1), (4 * u 2, z 2)]
    Functional.Step a 2 s (V 3) ∧ Jets 3 (V 3) (ell 3) (z 3) ∧ 1 + z 3 ≠ 0 ∧
    (∀ d q, HasSum (fun τ : ShellTree 2 => Functional.treeValue a 2 s d (Sum.inr τ) q)
      (V 3 d q - localQuartic 3 (4 * u 2) d q)) ∧
    normalizedPureReferenceBeta D t 2 / Δ - (ell 3 / (1 + z 3)^2 - 4 * u 2) / 4 =
      (canonicalReferenceRawQuartic D t ρ 2).re / Δ / (1 + ρ 3)^2 -
        ell 3 / (1 + z 3)^2 / 4 := by
  intro Δ t ρ s
  obtain ⟨hs, hj, hZ, hc, _⟩ := printedComparison_shellTwo D h₀ hJ h
  refine ⟨hs, hj, hZ, hc, ?_⟩
  rw [canonicalReferenceRawQuartic_betaV2]
  ring

/-- The zero-input replay through shell two, including the two outgoing ratios. -/
theorem printedComparison_zero_through_twoV2 (D : AdaptedInfraredCutoffData) :
    let u := criticalExtendPrefix (fun _ : Fin 3 => (0 : ℝ))
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u k
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
    PrintedPrescribedPrefix (Real.log (1 - (4 * u 0) / 32)) u 2
      (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0) ∧
    ρ 0 = 0 ∧
    ∀ j ≤ 2,
      ρ (j + 1) = 0 ∧
      (canonicalReferenceRawQuartic D t ρ j).re / Δ / (1 + ρ (j + 1)) ^ 2 - u j = 0 ∧
      (0 : ℝ) / (1 + 0) ^ 2 - 4 * u j = 0 := by
  intro u Δ t ρ
  refine ⟨(printedComparison_zero_through_two D).1, (criticalCausalNormalization _).z_zero, ?_⟩
  intro j hj
  have hu : u = fun _ => 0 := by
    funext k
    simp [u, criticalExtendPrefix]
  have ht : t = fun _ => 0 := by simp [t, hu]
  obtain ⟨rρ, A, hrρ, _, Hρ⟩ := canonicalTaylorRatio_quadratic_prefixV2 D
  have hρ' := Hρ j u 0 le_rfl hrρ.le (fun k _ => by simp [hu]) (j + 1) le_rfl
  change |ρ (j + 1)| ≤ A * (0 : ℝ)^2 at hρ'
  have hρ : ρ (j + 1) = 0 := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, abs_nonpos_iff] using hρ'
  obtain ⟨r, K, hr, _, H⟩ := canonicalTaylorRawQuartic_sub_le D
  have hq := H j t 0 le_rfl hr.le (fun k _ => by simp [ht])
  have hraw : canonicalReferenceRawQuartic D t ρ j = 0 := by
    simpa [ρ, ht] using hq
  refine ⟨hρ, ?_⟩
  simp [hraw, hu]

end TiltedIsing.Impl.Reference.GMT17Printed
