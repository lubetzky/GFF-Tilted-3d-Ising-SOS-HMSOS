-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementHeightAtoms
import TiltedIsing.Impl.Transfer.InterfacePalmHistoryExplicit
import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientFibers

/-! # Graph support under the finite-volume physical law

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. Vertical sorting produces a graph.
The two successive horizontal sorts preserve vertical monotonicity
and the tilted slab ends. These shapes therefore hold under the
actual Palm sampling law.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

private theorem interfaceTetrisHistory_lowerGraphs_of_tilted
    {n Θ₁ Θ₂ : ℕ+} {L : ℕ} {I : Cube → Bool}
    (hI : I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ L) :
    InterfacePhysicalLowerGraphs (interfaceTetrisHistory I) := by
  let S := tetris 2 I
  let H := tetris 1 S
  have hS : S ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ L :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ L _ hI 2
  have hH : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ L :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ L _ hS 1
  have hφ : tetris 0 H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ L :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ L _ hH 0
  have hSm : AntitoneIn 2 S :=
    tetris_antitone_in 2 I (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L _ hI 2)
  have hHm : AntitoneIn 2 H := tetris_preserves_monotone 1 2 (by decide) S
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L _ hS 1) hSm
  have hφm : AntitoneIn 2 (tetris 0 H) := tetris_preserves_monotone 0 2 (by decide) H
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L _ hH 0) hHm
  exact ⟨graphConfiguration_of_verticalAntitone S
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L _ hS 2) hSm,
    graphConfiguration_of_verticalAntitone H
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L _ hH 2) hHm,
    graphConfiguration_of_verticalAntitone (tetris 0 H)
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ L _ hφ 2) hφm⟩

theorem measurableSet_interfacePhysicalLowerGraphs :
    MeasurableSet {h : InterfacePhysicalHistory | InterfacePhysicalLowerGraphs h} := by
  have hgraph (f : InterfacePhysicalHistory → Cube → Bool) (hf : Measurable f) :
      MeasurableSet {h | IsGraphConfiguration (f h)} := by
    have he : {h | IsGraphConfiguration (f h)} =
        ⋂ x : ℤ × ℤ, ⋂ k : ℤ, {h | f h (x.1, x.2, k) =
          decide (k < TiltedIsing.columnHeight (f h) x)} := by
      ext h
      simp [IsGraphConfiguration]
    rw [he]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun k => ?_
    exact measurableSet_eq_fun ((measurable_pi_apply _).comp hf)
      ((measurable_from_top (f := fun a : ℤ => decide (k < a))).comp
        ((measurable_columnHeight_cube x).comp hf))
  exact (hgraph _ measurable_interfacePhysicalHistory_sorting).inter
    ((hgraph _ measurable_interfacePhysicalHistory_middle).inter
      (hgraph _ measurable_interfacePhysicalHistory_reference))

/-- The actual common-rooted finite-volume physical laws are supported on
graph configurations in all three lower fields. -/
theorem interfacePhysicalLowerGraphs_eventually_actual {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, ∀ Θ : ℕ+ → ℕ+ × ℕ+,
        ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n),
          InterfacePhysicalLowerGraphs h := by
  obtain ⟨β₀, hβ₀, hPalm⟩ := interface_palm_conditional_actual U
  refine ⟨β₀, hβ₀, fun β hβ θ₁ θ₂ Θ => ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ+)] with n hn'
  have hn : 3 ≤ (n : ℕ) := by exact_mod_cast hn'
  obtain ⟨_, hPalmAt⟩ := hPalm β hβ θ₁ θ₂ Θ n hn
  let F := interfaceJointHorizontalFace
  let B := {h : InterfacePhysicalHistory | InterfacePhysicalLowerGraphs h}ᶜ
  let ρ := interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) interfacePalmHistory U β hn
  have hF : MeasurableSet F := measurableSet_interfaceJointHorizontalFace
  have hB : MeasurableSet B := measurableSet_interfacePhysicalLowerGraphs.compl
  have hzero : ρ (F ×ˢ B) = 0 := by
    refine interfaceCouplingOf_null interfacePalmHistory U β hn _ (hF.prod hB) ?_
    intro M X h
    obtain ⟨a, ha⟩ := (baseOrient_eq_two_iff M).mp h.1
    apply h.2
    change InterfacePhysicalLowerGraphs (interfacePalmHistory ⟨M, X⟩)
    rw [interfacePalmHistory_eq_translate ⟨M, X⟩ a ha, interfaceHistoryRead_eq_tetrisHistory,
      ← interfaceTetrisHistory_cubeTranslate ⟨X.interface, X.interfaceAdmissible⟩]
    obtain ⟨L, hL, _⟩ :=
      (physicalInterfaceCubeTranslateAction (-a, -a, -a) ⟨X.interface, X.interfaceAdmissible⟩).2
    exact interfaceTetrisHistory_lowerGraphs_of_tilted hL
  have he := hPalmAt B hB
  change ProbabilityTheory.cond ρ (F ×ˢ Set.univ) (Set.univ ×ˢ B) = _ at he
  rw [ProbabilityTheory.cond_apply (hF.prod MeasurableSet.univ)] at he
  have hInter : (F ×ˢ (Set.univ : Set InterfacePhysicalHistory)) ∩ (Set.univ ×ˢ B) = F ×ˢ B := by
    ext p
    simp
  rw [hInter, hzero, mul_zero] at he
  exact ae_iff.mpr he.symm

/-- Horizontal conditioning fixes the origin height of the reference
in the actual finite-volume physical history laws. -/
theorem interfacePhysicalRooted_eventually_actual {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, ∀ Θ : ℕ+ → ℕ+ × ℕ+,
        ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n),
          InterfacePhysicalHistoryRooted h := by
  obtain ⟨β₀, hβ₀, hPalm⟩ := interface_palm_conditional_actual U
  refine ⟨β₀, hβ₀, fun β hβ θ₁ θ₂ Θ => ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ+)] with n hn'
  have hn : 3 ≤ (n : ℕ) := by exact_mod_cast hn'
  obtain ⟨_, hPalmAt⟩ := hPalm β hβ θ₁ θ₂ Θ n hn
  let F := interfaceJointHorizontalFace
  let B := {h : InterfacePhysicalHistory | InterfacePhysicalHistoryRooted h}ᶜ
  let ρ := interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) interfacePalmHistory U β hn
  have hF : MeasurableSet F := measurableSet_interfaceJointHorizontalFace
  have hB : MeasurableSet B :=
    ((measurable_columnHeight_cube (0, 0)).comp measurable_interfacePhysicalHistory_reference
      (measurableSet_singleton 0)).compl
  have hzero : ρ (F ×ˢ B) = 0 := by
    refine interfaceCouplingOf_null interfacePalmHistory U β hn _ (hF.prod hB) ?_
    intro M X h
    obtain ⟨a, ha⟩ := (baseOrient_eq_two_iff M).mp h.1
    apply h.2
    change InterfacePhysicalHistoryRooted (interfacePalmHistory ⟨M, X⟩)
    rw [interfacePalmHistory_eq_translate ⟨M, X⟩ a ha]
    let φ := interfaceReferenceSurface M
    obtain ⟨L, hL⟩ := φ.2
    have hEnds := hasFiberEnds_of_tiltedConfigs n (Θ n).1 (Θ n).2 L φ.1 hL 2
    change TiltedIsing.columnHeight (fun c : Cube => φ.1 (c - (-a, -a, -a))) (0, 0) = 0
    rw [physicalInterface_columnHeight_cubeTranslate φ.1 hEnds (-a, -a, -a)]
    have hspin : φ.1 =
        occupiedCubeConfiguration (diagonalTilingVolumeLift n (Θ n).1 (Θ n).2 M.1 M.2) :=
      diagonalTilingVolumeLift_rootingT1Config_occupied n (Θ n).1 (Θ n).2 M.1 M.2
    simp [physicalHmsosTranslate, hspin, physicalHmsos_columnHeight_occupied, ha]
  have he := hPalmAt B hB
  change ProbabilityTheory.cond ρ (F ×ˢ Set.univ) (Set.univ ×ˢ B) = _ at he
  rw [ProbabilityTheory.cond_apply (hF.prod MeasurableSet.univ)] at he
  have hInter : (F ×ˢ (Set.univ : Set InterfacePhysicalHistory)) ∩ (Set.univ ×ˢ B) = F ×ˢ B := by
    ext p
    simp
  rw [hInter, hzero, mul_zero] at he
  exact ae_iff.mpr he.symm

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The theorem
`interfacePhysicalLowerGraphs_eventually_actual` says that in the
actual reference-rooted physical laws, every column of each lower
field is its column-height graph almost surely, eventually in volume.
The threshold depends on the perturbation and precedes all torus data.
-/

end TiltedIsing.Impl.Transfer
end
