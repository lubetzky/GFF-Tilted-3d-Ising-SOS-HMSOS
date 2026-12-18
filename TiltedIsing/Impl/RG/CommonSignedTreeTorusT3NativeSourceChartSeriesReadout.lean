-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrderPolynomial
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach

/-! # Readout of a convergent sourced chart series -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

local instance sourcedSeriesReadoutRing (j : ℕ) : IsTopologicalRing (Algebra j) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra j) inferInstance

local instance sourcedSeriesReadoutSMul (j : ℕ) : ContinuousSMul ℂ (Algebra j) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra j).norm_smul_le).continuousSMul

/-- A fixed finite grid reads finitely many continuous coordinates of the
complete sourced chart. -/
theorem sourcedJetChartPolynomial_continuous
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m j : ℕ}
    (pos : Fin m → Q[Γ]) (κ ρ s : ℝ) (cap : ℕ) (ψ : JetLeg → Q[Γ] → GeneratorSpace j) :
    Continuous (sourcedJetChartPolynomial Γ pos κ ρ s cap ψ) := by
  classical
  let hOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hEval (i : SourcedJetIndex Γ) :
      Continuous (fun u : SourcedJetChart Γ => u i) :=
    (lp.evalCLM ℂ (fun _ : SourcedJetIndex Γ => ℂ) 1 i).continuous
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk]
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun x _ => ?_
  unfold sourcedJetChartDecode
  exact (((hEval ⟨n.val, a, x⟩).div_const _).div_const _).smul continuous_const

/-- Normal convergence in the complete chart justifies summing its fixed
retained readouts in the physical exterior algebra. -/
theorem sourcedJetChartPolynomial_tsum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m j : ℕ} {I : Type*}
    (pos : Fin m → Q[Γ]) (κ ρ s : ℝ) (cap : ℕ) (ψ : JetLeg → Q[Γ] → GeneratorSpace j)
    (u : I → SourcedJetChart Γ) (hu : Summable u) :
    (∑' i, sourcedJetChartPolynomial Γ pos κ ρ s cap ψ (u i)) =
      sourcedJetChartPolynomial Γ pos κ ρ s cap ψ (∑' i, u i) := by
  let L : SourcedJetChart Γ →L[ℂ] Algebra j :=
    ⟨sourcedJetChartPolynomial Γ pos κ ρ s cap ψ,
      sourcedJetChartPolynomial_continuous Γ pos κ ρ s cap ψ⟩
  exact (L.hasSum hu.hasSum).tsum_eq

/-- Sum the retained centered orders in the chart once the chart series
converges. The scalar orders can be treated with their own vacuum bound. -/
theorem sourcedJetChartPolynomial_hasSum_centeredOrders_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m j : ℕ} {I : Type*}
    (pos : Fin m → Q[Γ]) (κ ρ s : ℝ) (cap : ℕ) (ψ : JetLeg → Q[Γ] → GeneratorSpace j)
    (u : I → SourcedJetChart Γ) (hu : Summable u) (value : I → Algebra j)
    (h : ∀ i, value i = sourcedJetChartPolynomial Γ pos κ ρ s cap ψ (u i) +
      grassmannScalarPart j (value i) • 1) :
    HasSum (fun i => value i - grassmannScalarPart j (value i) • 1)
      (sourcedJetChartPolynomial Γ pos κ ρ s cap ψ (∑' i, u i)) := by
  let L : SourcedJetChart Γ →L[ℂ] Algebra j :=
    ⟨sourcedJetChartPolynomial Γ pos κ ρ s cap ψ,
      sourcedJetChartPolynomial_continuous Γ pos κ ρ s cap ψ⟩
  refine (L.hasSum hu.hasSum).congr_fun ?_
  intro i
  change _ = sourcedJetChartPolynomial Γ pos κ ρ s cap ψ (u i)
  exact sub_eq_of_eq_add (h i)

end TiltedIsing.Impl.RG
