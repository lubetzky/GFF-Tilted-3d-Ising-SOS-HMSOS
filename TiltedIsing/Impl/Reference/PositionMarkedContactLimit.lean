-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionFirstContactLimit
import Mathlib.Tactic

/-! # Signed bare contacts of fixed retained one-source words -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem markedContact_tendsto_of_firstContact
    {ι : Type*} {l : Filter ι} {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (GT : ι → NativePositionTrimGeometry)
    (GP : NativePositionTrimGeometry) (VT : ι → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (VP : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (lab : NativePositionLocalLabel 1)
    (h : Tendsto (fun L => nativePositionTrimFirstContact (GT L) (.inr 0) (VT L))
      l (𝓝 (nativePositionTrimFirstContact GP (.inr 0) VP))) :
    Tendsto (fun L => nativePositionContactAmplitude trim (GT L) β ζ (VT L) lab)
      l (𝓝 (nativePositionContactAmplitude trim GP β ζ VP lab)) := by
  classical
  cases trim with
  | keep =>
    unfold nativePositionContactAmplitude
    split <;> simpa [NativePositionTrim.contactAmplitudes] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic _ hm _ => omega
  | marked hf hm horder =>
    subst f
    have hread (G : NativePositionTrimGeometry)
        (U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :
        nativePositionContactAmplitude (.marked rfl hm horder) G β ζ U lab =
          ζ⁻¹ * (nativePositionQuadraticContactSign β (nativePositionLocalWordLabels.colors 1 lab)
              (fun _ => []) (nativePositionLocalWordLabels.directions 1 lab) *
            nativePositionTrimFirstContact G (.inr 0) U) := by
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 lab from rfl)]
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [show (2 : ℕ) / 2 = 1 by decide, pow_one]
      simp only [dite_true, Fin.cast_eq_self]
      rfl
    simpa only [hread] using (h.const_mul
      (nativePositionQuadraticContactSign β (nativePositionLocalWordLabels.colors 1 lab)
        (fun _ => []) (nativePositionLocalWordLabels.directions 1 lab))).const_mul ζ⁻¹

/-- The signed bare contact of a fixed retained one-source row converges
with the source slot as its pin. -/
theorem selectedPositionRetainedSubset_markedContact_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin 1 → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ)
      (lab : NativePositionLocalLabel 1),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        Tendsto (fun L : {L : ℝ // 0 < L} =>
          haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
            ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
          haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
            ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
          nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 1))
            (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.1) R
              (inv_pos.mpr (pow_pos zero_lt_two _))) K.colors ζ
            (K.coefficient (nativePositionShellGeometryT D g j L.1) root dirs keepSource
              U inputScale orderFactor) lab)
          (comap Subtype.val atTop)
          (𝓝 (nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 1))
            nativePositionTrimGeometryP K.colors ζ
            (K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource
              U inputScale orderFactor) lab)) := by
  obtain ⟨κ₀, hκ₀, hContact⟩ := selectedPositionRetainedSubset_firstContact_tendsto P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j hz r f src β K root dirs hDirs keepSource hSlots U _ inputScale orderFactor ζ
    lab D R κ hκ hCap hMass
  exact markedContact_tendsto_of_firstContact (K.trim dirs (nativePositionSourceDegree_le 1))
    _ _ _ _ K.colors ζ lab
    (hContact i g j hz K root dirs hDirs keepSource (.inr 0) hSlots U
      inputScale orderFactor κ hκ hCap hMass)

end TiltedIsing.Impl.Reference.Packet7R1
