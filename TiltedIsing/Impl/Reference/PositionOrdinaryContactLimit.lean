-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticContactLimit
public import TiltedIsing.Impl.Reference.PositionRowContactLimit
import Mathlib.Tactic

/-! # Signed limits of all local contact labels on an ordinary Wick row -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Applying the outgoing field divisor commutes with taking a single
signed Taylor contact. -/
theorem nativePositionContactAmplitude_eq_mul_undivided
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (lab : NativePositionLocalLabel m) :
    nativePositionContactAmplitude trim geometry β ζ U lab =
      ζ⁻¹ ^ (f/2) * nativePositionContactAmplitude trim geometry β 1 U lab := by
  classical
  by_cases h : f = nativePositionLocalWordLabels.degree m lab
  · simp only [nativePositionContactAmplitude, dite_eq_left h, inv_one, one_pow, one_mul]
  · simp only [nativePositionContactAmplitude, dite_eq_right h, mul_zero]

/-- Every signed ordinary contact on a fixed retained subset converges with
the same outgoing field divisor on the torus and on the plane. -/
theorem selectedPositionRetainedSubset_ordinaryContact_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (hEven : ∀ i, Even (f i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (keepSource : Fin 0 → Σ i, Fin (src i))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ)
      (lab : NativePositionLocalLabel 0),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        Tendsto (fun L : {L : ℝ // 0 < L} =>
          haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
            ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
          haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
            ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
          nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
            (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.1) R
              (inv_pos.mpr (pow_pos zero_lt_two _))) K.colors ζ
            (K.coefficient (nativePositionShellGeometryT D g j L.1) root dirs keepSource
              U inputScale orderFactor) lab)
          (comap Subtype.val atTop)
          (𝓝 (nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
            nativePositionTrimGeometryP K.colors ζ
            (K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource
              U inputScale orderFactor) lab)) := by
  classical
  obtain ⟨κ₀, hκ₀, hQuartic⟩ := selectedPositionRetainedSubset_quarticContact_tendsto P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j hz r f src β K root dirs hDirs hEven hSlots keepSource U _ inputScale orderFactor
    ζ lab D R κ hκ hCap hMass
  by_cases hl : nativePositionLocalWordLabels.degree 0 lab = 2
  · simp_rw [nativePositionContactAmplitude_eq_mul_undivided (ζ := ζ)]
    exact (selectedPositionRetainedSubset_contactAmplitude_tendsto P i g j hz K root dirs hDirs
      hEven hSlots keepSource U inputScale orderFactor hκ hMass lab hl).const_mul _
  by_cases hDegree : K.degree = nativePositionLocalWordLabels.degree 0 lab
  swap
  · simp only [nativePositionContactAmplitude, dite_eq_right hDegree]
    exact tendsto_const_nhds
  have hf : K.degree = 4 := by
    cases lab with
    | inl _ => exact (hl rfl).elim
    | inr _ => exact hDegree
  by_cases hOrder : ordinaryJetOrder (K.directions dirs) = 0
  · exact hQuartic i g j hz K root dirs hDirs keepSource hSlots U inputScale orderFactor
      ζ lab hf hOrder κ hκ hCap hMass
  have hTrim : ∃ h, K.trim dirs (nativePositionSourceDegree_le 0) = NativePositionTrim.keep h := by
    generalize K.trim dirs (nativePositionSourceDegree_le 0) = tr
    cases tr with
    | keep h => exact ⟨h, rfl⟩
    | quadratic h _ _ => omega
    | slope h _ _ => omega
    | quartic _ _ h => exact (hOrder h).elim
    | marked _ h _ => omega
  obtain ⟨h, hTrim⟩ := hTrim
  have hZero (G : NativePositionTrimGeometry)
      (V : VectorMeasure ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
        G K.colors ζ V lab = 0 := by
    rw [hTrim]
    simp only [nativePositionContactAmplitude, dite_eq_left hDegree,
      NativePositionTrim.contactAmplitudes, List.map_nil, List.sum_nil, mul_zero]
  simp only [hZero]
  exact tendsto_const_nhds

end TiltedIsing.Impl.Reference.Packet7R1
