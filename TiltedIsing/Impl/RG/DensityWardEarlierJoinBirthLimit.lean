-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthFamily
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinOutgoingWord
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingCut

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The plane counterpart of a retained two-source birth coefficient keeps
both source slots and the ordinary-order normalization. The incoming
words carry their field divisors. -/
@[expose] noncomputable def earlierJoinPlaneBirthCoefficient
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {r : ℕ} {f : Fin (r+2) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
    (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (V : ∀ k, VM (f k) (earlierJoinBirthArity r k)) (K : NativePositionRetainedSubset f β) :
    VM K.degree 2 :=
  K.coefficient (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
    0 dirs (earlierJoinBirthSlots r) V (fun _ => 1) ((r+1 : ℕ) : ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The actual retained birth has a signed plane limit at the next scale.
A finite eventual torus price bounds the plane word's outgoing mass. -/
theorem selectedEarlierJoinBirthCoefficient_tendsto_plane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ < 1/4 →
      ∀ {r : ℕ} {f : Fin (r+2) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
      (∀ k a, (dirs k a).length ≤ 2) → (∀ k, 0 < f k) →
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := packet7InitialRadius D / 2 * L.val
      let R := ((2 : ℝ)^j)⁻¹
      let mass (q : ℝ) (hq : 0 < q) (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < q*T L) := ⟨mul_pos hq
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (q*T L) κ (q • x) ∂μ.variation
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
      let hHalf := half_pos hR
      let Word := ∀ k, VM (f k) (earlierJoinBirthArity r k)
      ∀ (U : Side → Word) (V : Word) (B : ℝ≥0∞), B < ⊤ →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V k).variation) < ⊤) →
      (∀ k, Tendsto (fun L => mass R hR L (U L k - V k)) l (𝓝 0)) →
      let birth (L : Side) :=
        letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        earlierJoinBirthCoefficient D g L.val j 0 dirs (earlierJoinBirthSlots r)
          (U L) (fun _ => 1) K
      let plane := earlierJoinPlaneBirthCoefficient D g j dirs V K
      (∀ᶠ L in l, mass (R/2) hHalf L (birth L) ≤ B) →
      Tendsto (fun L => mass (R/2) hHalf L (birth L - plane)) l (𝓝 0) ∧
        (∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂plane.variation) < ⊤ ∧
        ∀ᶠ L in l, mass (R/2) hHalf L (birth L) ≤ B ∧ mass (R/2) hHalf L plane ≤ B := by
  obtain ⟨κ₀, hκ₀, hCut⟩ := selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j κ hκ hk D hz r f β K dirs hd hf Side l T R mass hR hHalf Word U V B hB
    hPlane hLim birth plane hPrice
  let : ∀ k, Nonempty (Fin (f k) ⊕ Fin (earlierJoinBirthArity r k)) :=
    fun k => ⟨.inl ⟨0, hf k⟩⟩
  let : ∀ k, IsFiniteMeasure (V k).variation := fun k => ⟨by
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt (hPlane k)⟩
  let pMass (k : Fin (r+2)) := ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V k).variation
  let cap := (∑ k, pMass k) + 1
  have hCap : cap ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.sum_ne_top.2 (fun k _ => (hPlane k).ne), ENNReal.one_ne_top⟩
  have hBounds : ∀ᶠ L in l, ∀ k, mass R hR L (U L k) ≤ cap ∧ mass R hR L (V k) ≤ cap := by
    have hSmall (k : Fin (r+2)) : ∀ᶠ L in l, mass R hR L (U L k - V k) < 1 :=
      (hLim k).eventually (gt_mem_nhds (by simp))
    filter_upwards [Filter.eventually_all.2 hSmall] with L hL k
    let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    have hV : mass R hR L (V k) ≤ ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V k).variation :=
      lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ (R • x)
    have hSum : pMass k ≤ ∑ k, pMass k :=
      Finset.single_le_sum (f := pMass) (fun k _ => bot_le) (Finset.mem_univ k)
    have hU : mass R hR L (U L k) ≤ mass R hR L (V k) + mass R hR L (U L k - V k) := by
      have hv : (U L k).variation ≤ (V k).variation + (U L k - V k).variation := by
        calc
          (U L k).variation = (V k + (U L k - V k)).variation := by rw [add_comm, sub_add_cancel]
          _ ≤ _ := VectorMeasure.variation_add_le
      exact (lintegral_mono' hv le_rfl).trans_eq (lintegral_add_measure ..)
    exact ⟨hU.trans (add_le_add (hV.trans hSum) (hL k).le), (hV.trans hSum).trans le_self_add⟩
  have hBirth : Tendsto (fun L => mass R hR L (birth L - plane)) l (𝓝 0) := by
    have h := hCut i j (fun _ => nativeStepRatio D g j) (nativeStepRatio D g j) hz tendsto_const_nhds
      κ hκ hk K 0 dirs hd hf (earlierJoinBirthSlots r) ((r+1 : ℕ) : ℂ) U V cap hCap hPlane hBounds hLim
    refine h.congr fun L => ?_
    letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    change mass R hR L (K.coefficient (selectedTorusGeometryAtRatio D (nativeStepRatio D g j) j L.val)
      0 dirs (earlierJoinBirthSlots r) (U L) (fun _ => 1) ((r+1 : ℕ) : ℂ) - plane) = _
    simp only [birth, earlierJoinBirthCoefficient, selectedTorusGeometryAtRatio_native, one_pow, one_smul]
  have hCofinal : map (Subtype.val : Side → ℝ) l = atTop := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact eventually_gt_atTop 0
  let : l.NeBot := Filter.NeBot.of_map (by rw [hCofinal]; infer_instance)
  let : l.IsCountablyGenerated := inferInstanceAs ((comap (Subtype.val : Side → ℝ) atTop).IsCountablyGenerated)
  let Tpos (L : Side) : Ioi (0 : ℝ) := ⟨T L, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  have hT : Tendsto (fun L => (Tpos L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
      (show Tendsto (Subtype.val : Side → ℝ) l atTop from hCofinal.le)
  let : Nonempty (Fin K.degree ⊕ Fin 2) := ⟨.inr 0⟩
  exact earlierJoinPlaneWord_at_halfScale Tpos hT R κ hR hκ birth plane B hB hBirth hPrice

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
