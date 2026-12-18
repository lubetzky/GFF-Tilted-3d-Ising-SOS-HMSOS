-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusDiracTrim
public import TiltedIsing.Impl.Reference.PositionConnectedContactSeries
import Mathlib.Tactic
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.PositionPlaneIrrelevantCarry

/-! # Exact large-period comparison of the carried contacts -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Relevant coincidence atoms have identical carry contacts in both
geometries at large period. Irrelevant labels contribute zero. -/
theorem nativePositionCarryContacts_eq_plane_of_relevant_atoms
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (U : NativePositionWords labels) (m : Fin 2)
    (hAtoms : ∀ i : I m, ¬ NativePositionIrrelevantLabel labels m i →
      ∃ c, U m i = VectorMeasure.dirac 0 c)
    (T R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)]
    (hR : 0 < R) (hRT : 1 < R*T) (d ζ : ℂ) (lab : NativePositionLocalLabel m) :
    (∑' i : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      (nativePositionTrimGeometryT T R hR) (labels.colors m i) ζ
        (d ^ (labels.degree m i/2) • U m i) lab) =
    ∑' i : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      nativePositionTrimGeometryP (labels.colors m i) ζ
        (d ^ (labels.degree m i/2) • U m i) lab := by
  classical
  apply tsum_congr
  intro i
  by_cases hi : NativePositionIrrelevantLabel labels m i
  · rw [nativePositionCarryTrim_eq_keep labels m i hi]
    by_cases hd : labels.degree m i = nativePositionLocalWordLabels.degree m lab <;>
      simp [nativePositionContactAmplitude, hd, NativePositionTrim.contactAmplitudes]
  · obtain ⟨c, hc⟩ := hAtoms i hi
    rw [hc, vectorMeasure_smul_dirac]
    exact nativePositionContactAmplitude_torus_dirac (nativePositionCarryTrim labels i)
      T R hR hRT (labels.colors m i) ζ _ lab

/-- On a plane family with coincident relevant rows, the full signed Taylor
contact has the period limit given by the exact carry and the Wick limit. -/
theorem nativePositionShellTaylorContacts_tendsto_of_relevant_atoms_and_wick
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels)
    (m : Fin 2) (lab : NativePositionLocalLabel m) (v : ℂ)
    (hAtoms : ∀ i : I m, ¬ NativePositionIrrelevantLabel labels m i →
      ∃ c, U m i = VectorMeasure.dirac 0 c) :
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let T (L : ℝ) := packet7InitialRadius D / 2 * L
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
    let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
        ∑' r : ℕ, ∑' p : NativePositionShellTuple I m r, ∑' K,
          nativePositionConnectedContactRowT labels D g j L.val lab U p K)
      l (𝓝 v) →
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (T L.val) R hR) (nativeDivisor D g j)
          (nativeDivisor D g (j+1)) U m lab)
      l (𝓝 ((∑' i : I m, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        nativePositionTrimGeometryP (labels.colors m i) ζ
          (d ^ (labels.degree m i/2) • U m i) lab) + v)) := by
  intro R hR T d ζ l hWick
  have hT : Tendsto (fun L : {L : ℝ // 0 < L} => R * T L.val) l atTop :=
    (tendsto_const_mul_atTop_of_pos hR).mpr
      ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_comap)
  refine (hWick.const_add _).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 1)] with L hL
  haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
  exact congrArg (fun x : ℂ => x +
    ∑' r : ℕ, ∑' p : NativePositionShellTuple I m r, ∑' K,
      nativePositionConnectedContactRowT labels D g j L.val lab U p K)
    (nativePositionCarryContacts_eq_plane_of_relevant_atoms labels U m hAtoms
      (T L.val) R hR hL d ζ lab).symm

end TiltedIsing.Impl.Reference.Packet7R1
