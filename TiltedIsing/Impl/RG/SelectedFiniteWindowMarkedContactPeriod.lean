-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingCut
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import TiltedIsing.Impl.Reference.PositionUniformFirstContact
import TiltedIsing.Impl.Reference.PositionOrdinaryContactLimit
import all TiltedIsing.Impl.Reference.PositionMarkedContactLimit

/-! # Signed large-period limit of a moving one-mark contact -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1
open PlaneContract

/-- A moving one-mark cut has the signed Taylor limit at every ordered
label under total variation convergence and a stronger plane moment.
The one source slot is the contact pin on both sides. -/
theorem finiteWindowMarkedContact_tendsto_of_spatialReserve
    {ι : Type*} {l : Filter ι} {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (β : Fin f → Bool × Bool) (ζ : ℂ)
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (R κ κ' : ℝ) (hR : 0 < R) (hκ : 0 ≤ κ) (hReserve : κ < κ')
    (U : ι → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) < ⊤)
    (hVar : Tendsto (fun i => (U i - V).variation univ) l (𝓝 0))
    (lab : NativePositionLocalLabel 1) :
    let geom (i : ι) :=
      letI : Fact (0 < (T i).val) := ⟨(T i).property⟩
      letI : Fact (0 < R*(T i).val) := ⟨mul_pos hR (T i).property⟩
      nativePositionTrimGeometryT (T i).val R hR
    Tendsto (fun i => nativePositionContactAmplitude trim (geom i) β ζ (U i) lab) l
      (𝓝 (nativePositionContactAmplitude trim nativePositionTrimGeometryP β ζ V lab)) := by
  intro geom
  let pin : Fin f ⊕ Fin 1 := .inr 0
  have hDiff : Tendsto (fun i => nativePositionTrimFirstContact (geom i) pin (U i) -
      nativePositionTrimFirstContact nativePositionTrimGeometryP pin V) l (𝓝 0) :=
    nativePositionFirstContact_sub_tendsto_of_spatialReserve pin hR T hT U (fun _ => V)
      κ κ' hκ hReserve _ hStrong.ne (Eventually.of_forall fun _ => le_rfl) hVar
  have hFirst := hDiff.add_const (nativePositionTrimFirstContact nativePositionTrimGeometryP pin V)
  rw [zero_add] at hFirst
  exact markedContact_tendsto_of_firstContact trim geom nativePositionTrimGeometryP U V β ζ lab
    (hFirst.congr fun _ => sub_add_cancel _ _)

/-- The allocated one-mark contact on a moving grouped table has the
signed plane limit with the limiting incoming ratio and outgoing divisor.
Both sides retain the same ordered allocation. -/
theorem finiteWindowGroupedMarkedContact_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ κ' : ℝ), 0 ≤ κ → κ < κ' → κ' ≤ κ₀ →
      ∀ (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
      {r : ℕ} (p : FiniteWindowGroupedCutIndex r) (col : Fin 1 → Fin 3)
      (alloc : Fin 1 → Fin (r+1)) (cap : ℝ≥0∞), cap ≠ ⊤ →
      ∀ (z : ℝ → ℂ) (z₀ : ℂ), ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let K := finiteWindowGroupedCut p.1 p.2
      let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
      let keep := finiteWindowAllocationSlots alloc
      let word (Y : SelectedPlaneWords) (k : Fin (r+1)) :=
        Y (p.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.1 k).2
          (fun l => col (keep.symm ⟨k,l⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        let : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let trim := K.trim dirs (nativePositionSourceDegree_le 1)
      let torus (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        K.coefficient (selectedTorusGeometryAtRatio D (z L.val) j L.val)
          0 dirs keep (word (U L)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
      let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z₀)
        0 dirs keep (word V) (fun _ => 1) ((r+1 : ℂ)⁻¹)
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V k).variation) < ⊤) →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(word V k).variation) < ⊤) →
      (∀ᶠ L in l, ∀ k, mass L (word (U L) k) ≤ cap ∧ mass L (word V k) ≤ cap) →
      (∀ k, Tendsto (fun L => mass L (word (U L) k - word V k)) l (𝓝 0)) →
      ∀ (ζ : Side → ℂ) (ζ₀ : ℂ), ζ₀ ≠ 0 → Tendsto ζ l (𝓝 ζ₀) →
      ∀ lab : NativePositionLocalLabel 1,
        Tendsto (fun L =>
          letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
          letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
          nativePositionContactAmplitude trim (nativePositionTrimGeometryT (T L).val R hR)
            K.colors (ζ L) (torus L) lab) l
          (𝓝 (nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors ζ₀ plane lab)) := by
  obtain ⟨κ₁,hκ₁,hVar⟩ := selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  obtain ⟨κ₂,hκ₂,hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j κ κ' hκ hReserve hκcap U V r p col alloc cap hcap z z₀ hz hzLim
    D Side l T R hR K dirs keep word mass trim torus plane hg hV hVStrong hBounds hDiff ζ ζ₀ hζ₀ hζ lab
  have hPos (k : Fin (r+1)) := (p.1 k).1.property.2
  have hd (k : Fin (r+1)) (a : Fin (p.1 k).1.val) : (dirs k a).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hSlots (k : Fin (r+1)) : Nonempty (Slots (p.1 k).1.val (finiteWindowAllocationDegree alloc k)) :=
    ⟨.inl ⟨0,hPos k⟩⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (word V k).variation := ⟨by
    letI := hSlots k
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt
      (hV k)⟩
  have hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂plane.variation) < ⊤ :=
    hPlane i g j z₀ hg hz.le κ' (hκ.trans hReserve.le) (hκcap.trans (min_le_right _ _))
      K 0 dirs hd hSlots keep (word V) (fun _ => 1) ((r+1 : ℂ)⁻¹) hVStrong
  have hVariation : Tendsto (fun L => mass L (torus L - plane)) l (𝓝 0) :=
    hVar i j z z₀ hz hzLim κ hκ (hReserve.le.trans (hκcap.trans (min_le_left _ _)))
      K 0 dirs hd hPos keep ((r+1 : ℂ)⁻¹) (fun L => word (U L)) (word V)
      cap hcap hV hBounds hDiff
  have hUnweighted : Tendsto (fun L => (torus L - plane).variation univ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hVariation
      (fun _ => zero_le) fun L => ?_
    letI : Nonempty (Slots K.degree 1) := ⟨.inr 0⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    rw [← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le _ κ hκ (R • x)
  have hT : Tendsto (fun L => (T L).val) l atTop :=
    (tendsto_comap : Tendsto (Subtype.val : Side → ℝ) l atTop).const_mul_atTop
      (packet7InitialRadius_half_pos D)
  have hUnit := finiteWindowMarkedContact_tendsto_of_spatialReserve trim K.colors 1
    T hT R κ κ' hR hκ hReserve torus plane hStrong hUnweighted lab
  have hField := ((hζ.inv₀ hζ₀).pow (K.degree/2)).mul hUnit
  simpa only [nativePositionContactAmplitude_eq_mul_undivided (ζ := ζ₀)] using
    hField.congr (fun L => (nativePositionContactAmplitude_eq_mul_undivided
      trim _ K.colors (ζ L) (torus L) lab).symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
