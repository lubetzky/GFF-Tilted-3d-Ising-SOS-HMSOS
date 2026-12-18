-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCanonicalDatum

/-! # Absolute sourced-chart readout after exterior projection -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Classical
open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The actual Grassmann polynomial reads the complete ordered and alternating
representatives identically, at any finite retained degree cap. -/
theorem sourcedJetChartPolynomial_alternating
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (cap : ℕ) (ψ : JetLeg → Q[Γ] → GeneratorSpace d) (u : SourcedJetChart Γ) :
    sourcedJetChartPolynomial Γ e κ ρ s cap ψ
      (sourcedJetChartAlternating Γ e 2 κ ρ s hρ hs u) =
      sourcedJetChartPolynomial Γ e κ ρ s cap ψ u := by
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk,
    sourcedJetChartAlternating_decode]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [div_eq_mul_inv, mul_comm _ ((n.val + 2).factorial : ℂ)⁻¹, mul_smul,
    ← Finset.smul_sum]
  exact congrArg (((n.val + 2).factorial : ℂ)⁻¹ • ·)
    (Packet3.vacuumPlanarSpatial_alternatingPolynomial_eq
      (sourcedJetChartDecode Γ e 2 κ ρ s u n.val) (fun p => ψ p.1 p.2))

/-- The signed receiving coefficient of a norm-summable chart series is
the sum of its signed receiving coefficients. -/
theorem sourcedJetChartAlternating_decode_tsum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m n : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    {I : Type*} (U : I → SourcedJetChart Γ) (hU : Summable U)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let A := sourcedJetChartAlternating Γ e σ κ ρ s hρ hs
    let read (u : SourcedJetChart Γ) := sourcedJetChartDecode Γ e σ κ ρ s (A u) n a x
    read (∑' i, U i) = ∑' i, read (U i) := by
  intro A read
  letI one_le : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let L (π : Equiv.Perm (Fin (n + 2))) : SourcedJetChart Γ →L[ℂ] ℂ :=
    ((π.sign : ℂ) * (sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a ∘ π, x ∘ π⟩ : ℂ)⁻¹) •
      lp.evalCLM ℂ (fun _ : SourcedJetIndex Γ => ℂ) 1 ⟨n, a ∘ π, x ∘ π⟩
  let R : SourcedJetChart Γ →L[ℂ] ℂ := (((n + 2).factorial : ℂ)⁻¹) • ∑ π, L π
  have hR (u : SourcedJetChart Γ) : R u = read u := by
    have hL (π : Equiv.Perm (Fin (n + 2))) :
        L π u = (π.sign : ℂ) * sourcedJetChartDecode Γ e σ κ ρ s u n (a ∘ π) (x ∘ π) := by
      change ((π.sign : ℂ) * _) * u ⟨n, a ∘ π, x ∘ π⟩ = _
      rw [sourcedJetChartDecode, div_eq_inv_mul, mul_assoc]
    simp only [R, read, A, sourcedJetChartAlternating_decode, jetKernelOneStepAlternating,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, hL]
  simpa only [hR] using R.map_tsum hU

end TiltedIsing.Impl.RG
