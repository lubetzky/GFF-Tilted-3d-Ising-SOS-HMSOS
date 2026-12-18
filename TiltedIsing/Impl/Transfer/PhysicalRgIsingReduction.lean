-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.External.RootedPolymerConvergence
public import TiltedIsing.Frozen.Defs.IsingLaw
import TiltedIsing.Impl.Transfer.PhysicalRgInterfaceRootedHeightReduction
import all TiltedIsing.Impl.Transfer.IsingTheoremConditionalProvidedNormalization
import all TiltedIsing.Impl.Transfer.IsingTheoremConditionalAssembly
import TiltedIsing.Impl.Transfer.PhysicalInterfaceEnergyMoment
import TiltedIsing.Impl.Transfer.IsingTheoremConditional
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalPerturbation
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalCutoffAssembly
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalNormalizationAssembly
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationInstance
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationRealization

/-! # Ising from the effective-contact image and rooted polymer convergence -/

public section

namespace TiltedIsing.Impl.Transfer.PhysicalRg

open Lozenge Sos Interface Ising MeasureTheory Filter Topology
open scoped Classical ENNReal InterfaceDiscreteMeasurable
open RGExternalDraft

private theorem isingSingleSurfaceHeightLimit_of_imageClauses (p : RootedPolymerConvergenceInput)
    (h : (AtImage (interfaceImageMeasure (isingEffectiveInterfacePerturbation p)))) : IsingSingleSurfaceHeightLimitStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂ Θ hΘ
  let U := isingEffectiveInterfacePerturbation p
  obtain ⟨d,hContactβ⟩ := interfacePerturbedRootedHeightLaw_eq_isingSingleSurfaceHeightLaw (isingContactRealization p)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (interfaceRootedHeightGff_of_imageClauses U h θ₁ θ₂ hθ₁ hθ₂ Θ hΘ)
  refine ⟨max d t, fun β _ hb => ?_⟩
  have hContactLe := (le_max_left _ _).trans hb
  obtain ⟨μ,hRootLocal,hi,hg⟩ := ht β ((le_max_right _ _).trans hb)
  have hEq : ∀ᶠ n : ℕ+ in atTop,
      interfaceCanonicalRootedHeightLawSequence U β Θ n =
        isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2 := by
    filter_upwards [eventually_atTop.2 ⟨3, fun n hn => hn⟩] with n hn
    have hn' : 3 ≤ (n : ℕ) := hn
    have heq := hContactβ β hContactLe
      n (Θ n).1 (Θ n).2 hn' _ (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2)
    simpa only [interfaceCanonicalRootedHeightLawSequence, dite_eq_left hn'] using heq
  have hLocal : ConvergesLocally
      (fun n => isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) μ :=
    fun A η => (hRootLocal A η).congr' (hEq.mono (fun _ heq =>
      congrArg (fun law : Measure (ℤ × ℤ → ℤ) => law {h | ∀ x ∈ A, h x = η x}) heq))
  exact ⟨μ,hLocal,hi,hg⟩

private theorem isingFullHeightGff_of_imageClauses_and_polymer (p : RootedPolymerConvergenceInput)
    (h : (AtImage (interfaceImageMeasure (isingEffectiveInterfacePerturbation p))))
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ isingLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  ising_gff_limits_of_singleSurfaceHeight_and_cutoff (isingSingleSurfaceHeightLimit_of_imageClauses p h)
    (isingJointCutoffHeight_of_rootedInterface (isingJointCutoffRootedInterface_of_normalization
      (isingJointCutoffNormalization_of_polymerConvergence p))) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The frozen Ising conclusion (Theorem 1 [`thm:gff-limits`]; §6.6.4 [`sec:ising-rg-application`]) from the effective-contact image
clause of Theorem 5.1 and the rooted polymer input. -/
theorem ising_gff_limits_of_imageClauses_and_polymer
    (h : AtImage bubbleImage) (p : RootedPolymerConvergenceInput)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ isingLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  isingFullHeightGff_of_imageClauses_and_polymer p
    (show AtImage (interfaceImageMeasure (isingEffectiveInterfacePerturbation p)) from h)
    θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

end TiltedIsing.Impl.Transfer.PhysicalRg

end
