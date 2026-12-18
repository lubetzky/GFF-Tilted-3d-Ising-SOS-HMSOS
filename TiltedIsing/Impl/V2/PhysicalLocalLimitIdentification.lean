-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.PhysicalLocalLimitStatement
import TiltedIsing.Impl.V2.LocalFieldLimit
import TiltedIsing.Impl.V2.PinnedModeFidi

/-! # Identification of the physical local field limit -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory TiltedIsing.V2
open scoped ENNReal NNReal

/-- Tight window laws give tight joint laws in the closed local field carrier. -/
private theorem isTightMeasureSet_of_windows {Ω : Type*} [MeasurableSpace Ω]
    {s : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ+ → Ω → LocalField s χ) (hXm : ∀ k, Measurable (X k))
    (hwindow : letI : MeasurableSpace (lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2) := borel _
      ∀ j : ℕ, IsTightMeasureSet (Set.range fun k => μ.map (fun h => (X k h).val j))) :
    IsTightMeasureSet {((P : ProbabilityMeasure (LocalField s χ)) :
      Measure (LocalField s χ)) | P ∈ Set.range (fun k =>
        (⟨μ.map (X k), inferInstance⟩ : ProbabilityMeasure (LocalField s χ)))} := by
  classical
  suffices h : IsTightMeasureSet (Set.range fun k => μ.map (X k)) by
    apply h.subset
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Set.mem_range_self k
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose B hBc hB using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hwindow j)
      (δ j : ℝ≥0∞) (by exact_mod_cast hδ j)
  let K : Set (LocalField s χ) := Subtype.val ⁻¹' Set.univ.pi B
  have hK : IsCompact K :=
    IsClosed.isClosedEmbedding_subtypeVal isClosed_closure |>.isCompact_preimage
      (isCompact_univ_pi hBc)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hcompl : Kᶜ = ⋃ j : ℕ, (fun z : LocalField s χ => z.val j) ⁻¹' (B j)ᶜ := by
    ext z
    change ((z.val : WindowArrays) ∉ Set.univ.pi B) ↔ _
    simp only [Set.mem_univ_pi, not_forall, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff]
  rw [hcompl]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => ?_).trans hsum.le)
  let : MeasurableSpace (lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2) := ⟨rfl⟩
  have hc : Continuous (fun z : LocalField s χ => z.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hj := hc.measurable
  have hmeas : MeasurableSet (B j)ᶜ := (hBc j).isClosed.measurableSet.compl
  rw [← Measure.map_apply hj hmeas, Measure.map_map hj (hXm k)]
  exact hB j _ (Set.mem_range_self k)

/-- The finite-test GFF limit identifies the limit in every local Sobolev carrier
once the individual windows have tight laws. -/
theorem localGffLimitOfWindowTightness : LocalGffLimitOfWindowTightnessStatement := by
  unfold LocalGffLimitOfWindowTightnessStatement
  intro μ σ B htight hgff
  unfold PinnedLocalFieldWindowsAreTight at htight
  unfold LocalGffLimit
  intro ψ hψ hψc hψ1 hψ₀ χ hχ s hs
  obtain ⟨X, hX, hXm, hwindow⟩ := htight ψ hψ hψc hψ1 hψ₀ χ hχ s hs
  let G (m : ℕ) (ji : Fin m → ℕ × ((ℤ × ℤ) × Bool)) : Measure (EuclideanSpace ℝ (Fin m)) :=
    multivariateGaussian 0 (Matrix.of fun a b ↦ gffCovariance σ B
      (pinnedMode s ψ χ (ji a).1 (ji a).2) (pinnedMode s ψ χ (ji b).1 (ji b).2))
  have hT := isTightMeasureSet_of_windows (μ : Measure (ℤ × ℤ → ℤ)) X hXm hwindow
  obtain ⟨γ, hγ, hG⟩ :=
    exists_tendstoInDistribution_of_tight_of_fidi (μ : Measure (ℤ × ℤ → ℤ)) X hXm hT G
      (fun m ji ↦ ⟨by dsimp [G]; infer_instance,
        pinnedFidi_tendstoInDistribution μ hgff hψ hψc hψ1 hχ X hX m ji⟩)
  exact ⟨X, γ, hX, hγ, hG⟩

end TiltedIsing.Impl.Transfer

end
