-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingCut

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The carry branch divides the same signed word by the same divisor on
the torus and plane. This preserves the moving weighted variation limit. -/
theorem earlierJoinChild_carry_weightedVariation_tendsto
    {I : Type} (ordinary : I → NativeEarlierJoinWord 0)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ : ℝ)
    (a : NativeEarlierJoinWord 2) (A : {L : ℝ // 0 < L} → VM a.degree 2) :
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := comap Subtype.val atTop
    let T (L : Side) := packet7InitialRadius D / 2 * L.val
    let R := ((2 : ℝ)^j)⁻¹
    let mass (L : Side) (μ : VM a.degree 2) :=
      letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
    Tendsto (fun L => mass L (A L - a.measure)) l (𝓝 0) →
    Tendsto (fun L =>
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let carry : VM a.degree 2 :=
        (earlierJoinChild D g L.val j ordinary { a with measure := A L } (.inl (.inl ()))).measure
      mass L (carry - (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure)) l (𝓝 0) := by
  intro Side l T R mass hLimit
  let c : ℂ := (nativeDivisor D g j)⁻¹^(a.degree/2)
  have hScaled := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) hLimit (Or.inr enorm_ne_top)
  rw [mul_zero] at hScaled
  refine hScaled.congr fun L => ?_
  change ‖c‖ₑ * mass L (A L - a.measure) = mass L (c • A L - c • a.measure)
  rw [← smul_sub]
  dsimp [mass]
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  rfl

/-- Proper unary branches retain the two source slots of the same divided
root when passing from the finite torus coefficient to its plane limit. -/
theorem earlierJoinChild_unary_weightedVariation_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ < 1/4 →
      ∀ {I : Type} (ordinary : I → NativeEarlierJoinWord 0)
        (a : NativeEarlierJoinWord 2) (K : NativePositionProperUnarySubset a.colors),
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := packet7InitialRadius D / 2 * L.val
      let R := ((2 : ℝ)^j)⁻¹
      let mass (L : Side) {f : ℕ} (μ : VM f 2) :=
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
      ∀ (A : Side → VM a.degree 2),
      let c := (nativeDivisor D g j)⁻¹^(a.degree/2)
      let V := c • a.measure
      ∀ [IsFiniteMeasure V.variation] (cap : ℝ≥0∞), cap ≠ ⊤ →
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation) < ⊤ →
      (∀ᶠ L in l, mass L (c • A L) ≤ cap ∧ mass L V ≤ cap) →
      Tendsto (fun L => mass L (c • A L - V)) l (𝓝 0) →
      Tendsto (fun L =>
        letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let cut : VM K.val.degree 2 :=
          (earlierJoinChild D g L.val j ordinary { a with measure := A L } (.inl (.inr K))).measure
        mass L (cut - K.val.coefficient (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
          0 (fun _ => a.dirs) (fun l => ⟨0, l⟩) (fun _ => V) (fun _ => 1) 1)) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hCut⟩ :=
    selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j κ hκ hκ₀ D hz I ordinary a K Side l T R mass A c V hFinite cap hcap
    hPlane hBounds hLimit
  letI : ∀ _ : Fin 1, IsFiniteMeasure V.variation := fun _ => hFinite
  have h :=
    hCut i j (fun _ => nativeStepRatio D g j) (nativeStepRatio D g j) hz tendsto_const_nhds
      κ hκ hκ₀ K.val 0 (fun _ => a.dirs) (fun _ => a.dirs_length)
      (fun _ => a.positive) (fun l : Fin 2 => ⟨0, l⟩) 1
      (fun L _ => c • A L) (fun _ => V) cap hcap
      (fun _ => hPlane) (hBounds.mono fun _ h _ => h) (fun _ => hLimit)
  simpa only [earlierJoinChild, selectedTorusGeometryAtRatio_native, D] using h

/-- At a fixed branch of the two-source track, the divided incoming words
converge to the signed planar retained coefficient with both source slots
at the root. The word labels are fixed as the period varies. -/
theorem earlierJoinConnectedWord_weightedVariation_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ < 1/4 →
      ∀ {I : Type} (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
        {n : ℕ} (p : Fin n → I)
        (K : NativePositionRetainedSubset
          (fun k => (earlierJoinWords a ordinary p k).degree)
          (fun k => (earlierJoinWords a ordinary p k).colors)),
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := packet7InitialRadius D / 2 * L.val
      let R := ((2 : ℝ)^j)⁻¹
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
      let Word (k : Fin (n+1)) := VM (earlierJoinWords a ordinary p k).degree
        (Fin.cases 2 (fun _ => 0) k)
      ∀ (U : Side → ∀ k, Word k) (V : ∀ k, Word k),
      ∀ [∀ k, IsFiniteMeasure (V k).variation] (cap : ℝ≥0∞), cap ≠ ⊤ →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V k).variation) < ⊤) →
      (∀ᶠ L in l, ∀ k, mass L (U L k) ≤ cap ∧ mass L (V k) ≤ cap) →
      (∀ k, Tendsto (fun L => mass L (U L k - V k)) l (𝓝 0)) →
      let dirs (k : Fin (n+1)) := (earlierJoinWords a ordinary p k).dirs
      let keep := twoSourceTransferRootSlots n
      Tendsto (fun L =>
        letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        mass L (K.coefficient (nativePositionShellGeometryT D g j L.val) 0 dirs keep
          (U L) (fun _ => 1) 1 -
          K.coefficient (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) 0 dirs keep
            V (fun _ => 1) 1)) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hCut⟩ :=
    selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j κ hκ hκ₀ D hz I a ordinary n p K Side l T R mass Word U V hFinite cap hcap
    hPlane hBounds hLimit dirs keep
  have h :=
    hCut i j (fun _ => nativeStepRatio D g j) (nativeStepRatio D g j) hz tendsto_const_nhds
      κ hκ hκ₀ K 0 dirs
      (fun k => (earlierJoinWords a ordinary p k).dirs_length)
      (fun k => (earlierJoinWords a ordinary p k).positive) keep
      1 U V cap hcap hPlane hBounds hLimit
  simpa only [selectedTorusGeometryAtRatio_native, D] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
