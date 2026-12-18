-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Frozen.Defs.InterfaceLaw
import TiltedIsing.Impl.Transfer.PhysicalRgInterfaceRootedHeightReduction
import TiltedIsing.Impl.Transfer.InterfaceHeightCutoffTVProof
import TiltedIsing.Impl.Transfer.InterfaceTheoremReconstructionSteps
import TiltedIsing.Impl.Transfer.InterfaceTheoremApplicationAssembly
import TiltedIsing.Impl.Transfer.PhysicalInterfaceCutoffLimit
import TiltedIsing.Impl.Lozenge.TorusBounds

/-! # The unperturbed interface from the physical coefficient RG conclusion -/

public section

namespace TiltedIsing.Impl.Transfer.PhysicalRg

open Lozenge Sos Interface Ising MeasureTheory Filter Topology
open scoped Classical ENNReal InterfaceDiscreteMeasurable
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped ENNReal
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
open TiltedIsing MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge

/-- The frozen interface conclusion (Theorem 1 [`thm:gff-limits`]) from Theorem 5.1 at the empty
perturbation. The cutoff comparison holds after the inverse-temperature threshold. -/
theorem interface_gff_limits_of_imageClauses
    (h : AtImage (interfaceImageMeasure emptyInterfacePerturbation))
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∀ M : ℕ+ → ℕ,
        Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally
            (fun n ↦ TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
            (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧
            ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
              TiltedIsing.HasGFFScalingLimit μ s L := by
  let U := TiltedIsing.Impl.Interface.emptyInterfacePerturbation
  let Kcut : Set (ℝ × ℝ) :=
    Set.Icc (θ₁ / 2) (2 * θ₁) ×ˢ Set.Icc (θ₂ / 2) (2 * θ₂)
  have hKcut : CompactPositiveSlopes Kcut := by
    refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
    intro p hp
    rcases Set.mem_prod.mp hp with ⟨hp₁, hp₂⟩
    exact ⟨lt_of_lt_of_le (by linarith) hp₁.1,
      lt_of_lt_of_le (by linarith) hp₂.1⟩
  have hθ₁open : Set.Ioo (θ₁ / 2) (2 * θ₁) ∈ 𝓝 θ₁ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hθ₂open : Set.Ioo (θ₂ / 2) (2 * θ₂) ∈ 𝓝 θ₂ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hSlopeEventually : ∀ᶠ n : ℕ+ in atTop,
      ((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ),
        (((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ)) ∈ Kcut := by
    filter_upwards [hΘ.1 hθ₁open, hΘ.2 hθ₂open] with n h₁ h₂
    exact Set.mem_prod.mpr
      ⟨⟨le_of_lt h₁.1, le_of_lt h₁.2⟩,
        ⟨le_of_lt h₂.1, le_of_lt h₂.2⟩⟩
  obtain ⟨Ccut, βCut, hCcut, _, hCutoffAtBeta⟩ := interfaceHeightCutoffTV_proof U Kcut hKcut
  obtain ⟨t,ht⟩ := eventually_atTop.mp (interfaceRootedHeightGff_of_imageClauses U h θ₁ θ₂ hθ₁ hθ₂ Θ hΘ)
  refine ⟨max t βCut, fun β _ hb M hM => ?_⟩
  obtain ⟨μ,hr,hμInt,hg⟩ := ht β ((le_max_left _ _).trans hb)
  have hCutoffAtChosenBeta := hCutoffAtBeta β ((le_max_right _ _).trans hb)
  let Mpositive : ℕ+ → ℕ+ := fun n => ⟨max 1 (M n), by omega⟩
  have hMpositiveEq : ∀ᶠ n : ℕ+ in atTop,
      ((Mpositive n : ℕ+) : ℕ) = M n := by
    have hMlarge : ∀ᶠ n : ℕ+ in atTop, 1 ≤ M n := by
      filter_upwards [hM.eventually_gt_atTop (1 : ℝ)] with n hn
      by_contra hnot
      have hzero : M n = 0 := by omega
      have hratio : 1 < (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2 := by
        simpa only [Set.mem_preimage, Set.mem_Ioi] using hn
      rw [hzero] at hratio
      norm_num at hratio
    filter_upwards [hMlarge] with n hn
    simp [Mpositive, max_eq_right hn]
  have hNlarge : ∀ᶠ n : ℕ+ in atTop, 3 ≤ (n : ℕ) := by
    filter_upwards [eventually_atTop.2 ⟨3, fun n hn => hn⟩] with n hn
    exact hn
  have hCutTV : ∀ A : Finset (ℤ × ℤ), ∀ η : ℤ × ℤ → ℤ,
      ∀ᶠ n : ℕ+ in atTop,
        |((TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n))
              (interfaceHeightCylinder A η)).toReal -
          ((interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2)
              (interfaceHeightCylinder A η)).toReal| ≤
          interfaceHeightCutoffError Ccut Θ M n := by
    intro A η
    filter_upwards [hNlarge, hSlopeEventually, hMpositiveEq]
        with n hn hSlope hMpos
    let φ := interfaceCanonicalReference n (Θ n).1 (Θ n).2
    have hφ := interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2
    obtain ⟨_hBandProbability, _hRootProbability, hTV⟩ :=
      hCutoffAtChosenBeta n (Θ n).1 (Θ n).2 hSlope hn φ hφ (Mpositive n)
    have hCylinder := hTV (interfaceHeightCylinder A η)
      (interfaceHeightCylinder_measurable A η)
    rw [interfacePerturbedBandHeightLaw_empty_eq β hn φ hφ (Mpositive n),
      interfacePerturbedRootedHeightLaw_empty_eq β hn φ hφ] at hCylinder
    rw [hMpos] at hCylinder
    simpa [interfaceHeightCutoffError] using hCylinder
  have hε : Tendsto (interfaceHeightCutoffError Ccut Θ M) atTop (𝓝 0) :=
    interfaceHeightCutoffError_tendsto_zero Ccut θ₁ θ₂ hθ₁ hθ₂ Θ hΘ M hM
      (le_of_lt hCcut)
  change ConvergesLocally (fun n => interfaceCanonicalRootedHeightLawSequence emptyInterfacePerturbation β Θ n) (μ : Measure Height) at hr
  rw [interfaceCanonicalRootedHeightLawSequence_empty_eq β Θ] at hr
  have hRootLocalUnperturbed := hr
  have hCutLocal : ConvergesLocally
      (fun n => TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ :=
    interfaceConvergesLocally_of_eventTV
      (fun n => TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n))
      (fun n => interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2) μ
      (interfaceHeightCutoffError Ccut Θ M)
      (fun n => TiltedIsing.interfaceLaw_isProbabilityMeasure β n
        (Θ n).1 (Θ n).2 (M n)) μ.property
      hRootLocalUnperturbed hCutTV hε
  exact ⟨μ,hCutLocal,hμInt,hg⟩

end TiltedIsing.Impl.Transfer.PhysicalRg

end
