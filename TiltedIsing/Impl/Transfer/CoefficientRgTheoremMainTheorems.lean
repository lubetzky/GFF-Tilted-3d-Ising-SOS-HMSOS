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
import TiltedIsing.Impl.Transfer.CoefficientRgTheoremReduction
import TiltedIsing.Impl.Transfer.SosCoefficientRgMarked
import TiltedIsing.Impl.Transfer.SosSectorIdentification
import TiltedIsing.Impl.Transfer.SosEventTransfer

/-! # Theorem 1 reductions with the SOS application proved -/

public section

namespace TiltedIsing.Impl.RG.Weak51

/-- The marked SOS family gives both sector identification and event transfer. -/
theorem sosApplications : SosApplications := by
  intro K hK
  obtain ⟨P⟩ := sosMarked_nonempty K hK
  exact ⟨P, sosSectorIdentification K hK P, sosEventTransfer K hK P⟩

end TiltedIsing.Impl.RG.Weak51

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter RGExternalDraft RG.Weak51

/-- The SOS conclusion of Theorem 1 from the general coefficient-RG proposition
(Theorem 1 [`thm:gff-limits`]). -/
theorem sos_gff_limits_of_coefficientRgTheorem (g : CoefficientRgTheorem)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ sosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  sos_gff_limits_of_coefficientRgTheorem_and_sosApplications g sosApplications θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The four conclusions of Theorem 1 from the general coefficient-RG proposition and
rooted polymer convergence (§1 [`sec:intro`]). -/
theorem gff_limits_of_coefficientRgTheorem_and_polymer (g : CoefficientRgTheorem)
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
  gff_limits_of_coefficientRgTheorem g sosApplications p

end TiltedIsing.Impl.Transfer

end
