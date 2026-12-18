-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.Transfer.SosCoefficientRgObligations
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.External.RootedPolymerConvergence
public import TiltedIsing.Frozen.Defs.HmsosLaw
public import TiltedIsing.Frozen.Defs.SosLaw
public import TiltedIsing.Frozen.Defs.InterfaceLaw
public import TiltedIsing.Frozen.Defs.IsingLaw
import TiltedIsing.Impl.Transfer.PhysicalRgHmsosReduction
import TiltedIsing.Impl.Transfer.PhysicalRgSosReduction
import TiltedIsing.Impl.Transfer.PhysicalRgInterfaceReduction
import TiltedIsing.Impl.Transfer.PhysicalRgIsingReduction

import TiltedIsing.Impl.Transfer.HmsosCoefficientRgApplication
import TiltedIsing.Impl.Transfer.SosCoefficientRgApplication
import TiltedIsing.Impl.Transfer.InterfaceCoefficientRgApplication
import TiltedIsing.Impl.Transfer.IsingCoefficientRgApplication

/-! # The four Theorem 1 conclusions from the general coefficient-RG proposition -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology RGExternalDraft RG.Weak51 Interface

/-- The HMSOS conclusion of Theorem 1 from the general coefficient-RG proposition (Theorem 1 [`thm:gff-limits`]). -/
theorem hmsos_gff_limits_of_coefficientRgTheorem (g : CoefficientRgTheorem) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  PhysicalRg.hmsos_gff_limits_of_diagonal_and_witnessTail (hmsosApplication_of_coefficientRgTheorem g) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The SOS conclusion of Theorem 1 with the SOS application obligations (Theorem 1 [`thm:gff-limits`]). -/
theorem sos_gff_limits_of_coefficientRgTheorem_and_sosApplications (g : CoefficientRgTheorem) (s : SosApplications) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ sosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  PhysicalRg.sos_gff_limits_of_diagonal_and_witnessTail (sosApplication_of_coefficientRgTheorem_and_sosApplications g s) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The interface conclusion of Theorem 1 using the lift-first family at empty contact (§1 [`sec:intro`]). -/
theorem interface_gff_limits_of_coefficientRgTheorem (g : CoefficientRgTheorem) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∀ M : ℕ+ → ℕ, Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  PhysicalRg.interface_gff_limits_of_imageClauses (interfaceApplication_of_coefficientRgTheorem g emptyInterfacePerturbation) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The Ising conclusion of Theorem 1 using the effective-contact family and rooted polymer convergence (Theorem 1 [`thm:gff-limits`]; §6.6.4 [`sec:ising-rg-application`]). -/
theorem ising_gff_limits_of_coefficientRgTheorem_and_polymer (g : CoefficientRgTheorem) (p : RootedPolymerConvergenceInput) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ isingLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  PhysicalRg.ising_gff_limits_of_imageClauses_and_polymer (isingBubbleApplication_of_coefficientRgTheorem_and_polymer g p) p θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The four conclusions of Theorem 1 from the general coefficient-RG proposition, the SOS application obligations, and rooted polymer convergence. -/
theorem gff_limits_of_coefficientRgTheorem (g : CoefficientRgTheorem) (s : SosApplications)
    (p : RootedPolymerConvergenceInput) :
    (∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ → ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L) ∧
    (∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ → ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally (fun n ↦ sosLaw β n (Θ n).1 (Θ n).2) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L) ∧
    (∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ → ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
        ∀ M : ℕ+ → ℕ, Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally (fun n ↦ interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L) ∧
    (∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ → ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally (fun n ↦ isingLaw β n (Θ n).1 (Θ n).2) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧ ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L) :=
  ⟨hmsos_gff_limits_of_coefficientRgTheorem g, sos_gff_limits_of_coefficientRgTheorem_and_sosApplications g s, interface_gff_limits_of_coefficientRgTheorem g, ising_gff_limits_of_coefficientRgTheorem_and_polymer g p⟩

end TiltedIsing.Impl.Transfer

end
