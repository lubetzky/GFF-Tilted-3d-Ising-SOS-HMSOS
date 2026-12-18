-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.FlatIsingLaw
public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalRootedCutoff
public import TiltedIsing.Impl.Lozenge.TorusBounds
public import TiltedIsing.Impl.V2.OneSheetPinning
import TiltedIsing.Impl.Ising.ClusterExpansionTheorem
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationRealization
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalCutoffAssembly
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalProvidedNormalization
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalPerturbation
import all TiltedIsing.Impl.Models.Basic

/-! # Flat Ising comparison through the four-functions bridge -/

@[expose] public section

namespace TiltedIsing.V2

open MeasureTheory Filter Topology
open TiltedIsing.Impl.ClusterExpansion TiltedIsing.Impl.Ising TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
open scoped ENNReal

/-- Uniform comparison of the flat and tilted finite-cylinder height laws,
as in the four-functions bridge. -/
def FlatIsingTvStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ : ℝ × ℝ, θ ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ.1 θ.2 Θ →
          ∃ ε : ℕ+ → ℝ, Tendsto ε atTop (𝓝 0) ∧
            ∀ᶠ n in atTop,
              InterfaceEventTotalVariationBound
                (flatIsingLaw β n (Θ n).1 (Θ n).2)
                (TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2) (ε n)

/-- Transfer the full flat-to-tilted event comparison through the rooted
single-surface cutoff estimate and the Ising contact realization. -/
theorem uniformFlatIsingComparison_of_tv
    (hFlatTv : FlatIsingTvStatement) : UniformFlatIsingComparisonStatement := by
  intro δ hδ hδ₁
  let K : Set (ℝ × ℝ) := Set.Icc δ δ⁻¹ ×ˢ Set.Icc δ δ⁻¹
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_Icc.prod isCompact_Icc, ?_⟩
    rintro ⟨θ₁, θ₂⟩ ⟨hθ₁, hθ₂⟩
    exact ⟨lt_of_lt_of_le hδ hθ₁.1, lt_of_lt_of_le hδ hθ₂.1⟩
  obtain ⟨βF, hβF, hFlat⟩ := hFlatTv K hK
  let p := TiltedIsing.Impl.ClusterExpansion.rootedPolymerConvergenceInput
  obtain ⟨βContact, hContact⟩ :=
    interfacePerturbedRootedHeightLaw_eq_isingSingleSurfaceHeightLaw
      (isingContactRealization p)
  let hCutoff : IsingJointCutoffHeightStatement :=
    isingJointCutoffHeight_of_rootedInterface
      (isingJointCutoffRootedInterface_of_normalization
        (isingJointCutoffNormalization_of_polymerConvergence p))
  obtain ⟨βCutoff, hβCutoff, hCutoff⟩ := hCutoff K hK
  refine ⟨max βF (max βCutoff βContact), ?_⟩
  intro β hβ hβ₀ θ₁ θ₂ hθ₁ hθ₂
  have hβF' : βF ≤ β := (le_max_left _ _).trans hβ₀
  have hβCutoff' : βCutoff ≤ β :=
    (le_max_of_le_right (le_max_left _ _)).trans hβ₀
  have hβContact' : βContact ≤ β :=
    (le_max_of_le_right (le_max_right _ _)).trans hβ₀
  have hθ : (θ₁, θ₂) ∈ K := ⟨hθ₁, hθ₂⟩
  intro Θ hΘ A η
  obtain ⟨εF, hεF, hEventuallyF⟩ := hFlat β hβF' (θ₁, θ₂) hθ Θ hΘ
  obtain ⟨εC, hεC, hEventuallyC⟩ :=
    hCutoff β hβCutoff' θ₁ θ₂ hθ Θ hΘ
  let U := isingEffectiveInterfacePerturbation p
  have hEventuallyEq : ∀ᶠ n : ℕ+ in atTop,
      interfaceCanonicalRootedHeightLawSequence U β Θ n =
        isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2 := by
    filter_upwards [eventually_atTop.2 ⟨3, fun n hn => hn⟩] with n hn
    have hn' : 3 ≤ (n : ℕ) := hn
    have heq := hContact β hβContact' n (Θ n).1 (Θ n).2 hn' _
      (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2)
    simpa only [interfaceCanonicalRootedHeightLawSequence, dite_eq_left hn'] using heq
  refine ⟨?_, ?_⟩
  · filter_upwards with n
    have hfinite :
        flatIsingLaw β n (Θ n).1 (Θ n).2 (interfaceHeightCylinder A η) ≠ ⊤ := by
      classical
      let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
      let S : Set (tiltedConfigs n (Θ n).1 (Θ n).2
          (flatEnvelope (Θ n).1 (Θ n).2 M)) :=
        flatConfigs n (Θ n).1 (Θ n).2 M
      have hbase : Finite (tiltedConfigs n (Θ n).1 (Θ n).2
          (flatEnvelope (Θ n).1 (Θ n).2 M)) :=
        tiltedConfigs_finite n (Θ n).1 (Θ n).2
          (flatEnvelope (Θ n).1 (Θ n).2 M)
      letI : Finite (tiltedConfigs n (Θ n).1 (Θ n).2
          (flatEnvelope (Θ n).1 (Θ n).2 M)) := hbase
      letI : Fintype S := Fintype.ofFinite S
      let w (σ : S) : ℝ≥0∞ :=
        ENNReal.ofReal (Real.exp (-β * (isingEnergy n σ.1.1 : ℝ)))
      let Z := ∑' σ : S, w σ
      have hZtop : Z ≠ ⊤ := by simp [Z, w]
      have htotal :
          flatIsingLaw β n (Θ n).1 (Θ n).2 Set.univ = Z⁻¹ * Z := by
        simp [flatIsingLaw, TiltedIsing.gibbsLaw, S, M, w, Z,
          Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
      have htotal_le : flatIsingLaw β n (Θ n).1 (Θ n).2 Set.univ ≤ 1 := by
        rw [htotal]
        by_cases hZ : Z = 0
        · simp [hZ]
        · rw [ENNReal.inv_mul_cancel hZ hZtop]
      have hle := MeasureTheory.measure_mono (μ := flatIsingLaw β n (Θ n).1 (Θ n).2)
        (Set.subset_univ (interfaceHeightCylinder A η))
      exact ne_top_of_le_ne_top (by simp) (hle.trans htotal_le)
    exact hfinite
  · have hBound : ∀ᶠ n : ℕ+ in atTop,
        |(flatIsingLaw β n (Θ n).1 (Θ n).2 (interfaceHeightCylinder A η)).toReal -
          (interfaceCanonicalRootedHeightLawSequence U β Θ n
            (interfaceHeightCylinder A η)).toReal| ≤ εF n + εC n := by
      filter_upwards [hEventuallyF, hEventuallyC, hEventuallyEq] with n hF hC hEq
      have hmeas := interfaceHeightCylinder_measurable A η
      have hF' := hF (interfaceHeightCylinder A η) hmeas
      have hC' := hC.2 (interfaceHeightCylinder A η) hmeas
      rw [hEq]
      calc
        |(flatIsingLaw β n (Θ n).1 (Θ n).2 (interfaceHeightCylinder A η)).toReal -
            (isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2
              (interfaceHeightCylinder A η)).toReal|
            = |((flatIsingLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal -
                (TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal) +
                ((TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal -
                (isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal)| := by ring_nf
        _ ≤ εF n + εC n := by
          calc
            _ ≤ |(flatIsingLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal -
                (TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal| +
                |(TiltedIsing.isingLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal -
                (isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2
                  (interfaceHeightCylinder A η)).toReal| := abs_add_le _ _
            _ ≤ εF n + εC n := add_le_add hF' hC'
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hε : Tendsto (fun n : ℕ+ => εF n + εC n) atTop (𝓝 0) := by
      simpa using hεF.add hεC
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hBound hε

end TiltedIsing.V2

end
