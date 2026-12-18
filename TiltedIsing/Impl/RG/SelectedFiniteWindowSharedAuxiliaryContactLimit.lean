-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import TiltedIsing.Impl.Reference.PositionUniformContactAmplitude
import TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference

/-! # Signed ordinary contacts at the auxiliary period of a fixed window -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Each grouped cut has its signed plane contact limit at the fixed
window's incoming ratio. The same constant field divisor is used in
both contact reads and may be set to one for the undivided quartic. -/
theorem selected_auxiliaryGroupedContact_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ)
      (hL : 0 < L) (M j : ℕ) (κ κ' : ℝ), 0 ≤ κ → κ < κ' → κ' ≤ κ₀ →
      ∀ (p : Σ r, FiniteWindowGroupedCutIndex r) (ζ : ℂ), ‖ζ⁻¹‖ ≤ 2 →
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let z := zAt w g j
      let R := ((2 : ℝ)^j)⁻¹
      let Rpos : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let T (S : Side) := packet7InitialRadius D / 2 * S.val
      let Tpos (S : Side) : 0 < T S := mul_pos (packet7InitialRadius_half_pos D) S.property
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
      let mass (S : Side) {f : ℕ} (μ : VM f 0) :=
        letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T S) κ (R • x) ∂μ.variation
      let row (Y : SelectedPlaneWords) (k : Fin (p.1+1)) :=
        Y (p.2.1 k).1.val 0 (p.2.1 k).2 Fin.elim0
      let torus (S : Side) (Y : SelectedPlaneWords) :=
        letI : Fact (0 < T S) := ⟨Tpos S⟩
        finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j S.val) Y p.2
      let plane (Y : SelectedPlaneWords) :=
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) Y p.2
      ‖z‖ < 1/4 →
      ∀ (U : Side → SelectedPlaneWords) (V : SelectedPlaneWords) (cap : ℝ≥0∞), cap ≠ ⊤ →
      (∀ S, IsFiniteMeasure (torus S (U S)).variation) →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(row V k).variation) < ⊤) →
      (∀ᶠ S in l, ∀ k, mass S (row (U S) k) ≤ cap ∧ mass S (row V k) ≤ cap) →
      (∀ k, Tendsto (fun S => mass S (row (U S) k - row V k)) l (𝓝 0)) →
      ∀ lab : NativePositionLocalLabel 0,
      Tendsto (fun S =>
        letI : Fact (0 < T S) := ⟨Tpos S⟩
        letI : Fact (0 < R*T S) := ⟨mul_pos Rpos (Tpos S)⟩
        nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
          (nativePositionTrimGeometryT (T S) R Rpos) K.colors ζ (torus S (U S)) lab) l
        (𝓝 (nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.colors ζ (plane V) lab)) := by
  obtain ⟨κ₁, hκ₁, hCut⟩ := selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  obtain ⟨κ₂, hκ₂, hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g L hL M j κ κ' hκ hReserve hκ₀ p ζ hζ D w z R Rpos Side l T Tpos K dirs mass row torus plane
    hz U V cap hcap hU hV hBounds hDiff lab
  let slots (k : Fin (p.1+1)) : Nonempty (Slots (p.2.1 k).1.val 0) :=
    ⟨.inl ⟨0, (p.2.1 k).1.property.2⟩⟩
  let keep : Fin 0 → Σ k : Fin (p.1+1), Fin 0 := Fin.elim0
  have hDirs (k : Fin (p.1+1)) (a : Fin (p.2.1 k).1.val) : (dirs k a).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hκ' := hκ.trans hReserve.le
  letI (k : Fin (p.1+1)) : IsFiniteMeasure (row V k).variation := ⟨by
    letI := slots k
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ' hκ' (R • x)).trans_lt (hV k)⟩
  have hVweak (k : Fin (p.1+1)) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(row V k).variation) < ⊤ :=
    (lintegral_mono (fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hReserve.le (R • x))).trans_lt
      (hV k)
  have hVar : Tendsto (fun S => mass S (torus S (U S) - plane V)) l (𝓝 0) :=
    hCut i j (fun _ => z) z hz tendsto_const_nhds κ hκ (hReserve.le.trans (hκ₀.trans (min_le_left _ _)))
      K 0 dirs hDirs (fun k => (p.2.1 k).1.property.2) keep ((p.1+1 : ℂ)⁻¹)
      (fun S => row (U S)) (row V) cap hcap hVweak hBounds hDiff
  have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h,norm_zero]
    norm_num
  let price := ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(plane V).variation
  have hPrice : price < ⊤ :=
    hPlane i 0 j z hFree hz.le κ' hκ' (hκ₀.trans (min_le_right _ _)) K 0 dirs hDirs slots keep
      (row V) (fun _ => 1) ((p.1+1 : ℂ)⁻¹) hV
  letI (S : Side) : IsFiniteMeasure (torus S (U S)).variation := hU S
  letI : IsFiniteMeasure (plane V).variation := ⟨by
    letI : Nonempty (Slots K.degree 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
    rw [← lintegral_one]
    exact (lintegral_mono (fun x => referencePlanar_steinerWeight_one_le κ' hκ' (R • x))).trans_lt hPrice⟩
  have hT : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have h := nativePositionContactAmplitude_sub_tendsto_of_spatialReserve
    (K.trim dirs (nativePositionSourceDegree_le 0)) K.colors lab
    (fun _ : Side => ζ) (fun _ => hζ) (fun S => ⟨T S,Tpos S⟩) hT R κ κ' Rpos hκ hReserve
    (fun S => torus S (U S)) (fun _ => plane V) price hPrice.ne (.of_forall fun _ => le_rfl) hVar
  simpa only [sub_add_cancel, zero_add] using h.add
    (tendsto_const_nhds (x := nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
      nativePositionTrimGeometryP K.colors ζ (plane V) lab))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
