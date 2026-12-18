-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionFirstContactLimit
public import TiltedIsing.Impl.Reference.PositionShellContacts
import Mathlib.Tactic

/-! # Signed quartic contact limits on a fixed Wick tuple -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The oriented quartic amplitude uses the coherent contact of the
same signed retained coefficient, multiplied by a fixed colour sign. -/
theorem nativePositionQuarticContact_tendsto_of_firstContact
    {ι : Type*} {l : Filter ι} {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (hf : f = 4) (hOrder : ordinaryJetOrder dirs = 0)
    (G : ι → NativePositionTrimGeometry) (H : NativePositionTrimGeometry)
    (U : ι → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (lab : NativePositionLocalLabel 0)
    (h : Tendsto (fun i => nativePositionTrimFirstContact (G i) (.inl (Fin.cast hf.symm 0)) (U i))
      l (𝓝 (nativePositionTrimFirstContact H (.inl (Fin.cast hf.symm 0)) V))) :
    Tendsto (fun i => nativePositionContactAmplitude
      (NativePositionTrim.quartic hf rfl hOrder) (G i) β ζ (U i) lab) l
      (𝓝 (nativePositionContactAmplitude
        (NativePositionTrim.quartic hf rfl hOrder) H β ζ V lab)) := by
  classical
  subst f
  by_cases hl : 4 = nativePositionLocalWordLabels.degree 0 lab
  · let γ (k : Fin 4) := nativePositionLocalWordLabels.colors 0 lab (Fin.cast hl k)
    have h' := (tendsto_const_nhds (x := ζ⁻¹ ^ (4/2))).mul
      ((tendsto_const_nhds (x := nativePositionQuarticContactSign β γ)).mul h)
    simpa only [nativePositionContactAmplitude, dite_eq_left hl, show ¬ (4 : ℕ) = 2 by omega,
      dite_false, dite_true, NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, γ, Fin.cast_refl, Function.comp_id] using h'
  · simp only [nativePositionContactAmplitude, dite_eq_right hl]
    exact tendsto_const_nhds

/-- Each retained quartic Wick coefficient has its signed large-period
contact limit, with the outgoing divisor kept fixed. -/
theorem selectedPositionRetainedSubset_quarticContact_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin 0 → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ)
      (lab : NativePositionLocalLabel 0) (hf : K.degree = 4)
      (hOrder : ordinaryJetOrder (K.directions dirs) = 0),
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
  obtain ⟨κ₀, hκ₀, hContact⟩ := selectedPositionRetainedSubset_firstContact_tendsto P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j hz r f src β K root dirs hDirs keepSource hSlots U _ inputScale orderFactor ζ
    lab hf hOrder D R κ hκ hCap hMass
  have hTrim : K.trim dirs (nativePositionSourceDegree_le 0) =
      NativePositionTrim.quartic hf rfl hOrder := by
    generalize K.trim dirs (nativePositionSourceDegree_le 0) = tr
    cases tr with
    | keep h => omega
    | quadratic h _ _ => omega
    | slope h _ _ => omega
    | quartic => rfl
    | marked _ h _ => omega
  rw [hTrim]
  exact nativePositionQuarticContact_tendsto_of_firstContact hf hOrder _ _ _ _ K.colors ζ lab
    (hContact i g j hz K root dirs hDirs keepSource (.inl (Fin.cast hf.symm 0)) hSlots U
      inputScale orderFactor κ hκ hCap hMass)

end TiltedIsing.Impl.Reference.Packet7R1
