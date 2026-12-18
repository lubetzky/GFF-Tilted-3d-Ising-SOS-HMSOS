-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Reference.PositionUniformSubsetVariation
import TiltedIsing.Impl.Reference.PositionUniformTrimBranch

public import TiltedIsing.Impl.Reference.PositionSubsetVariation
public import TiltedIsing.Impl.Reference.PositionTrimVariation
import TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # Comparison of each trimmed Wick row of a fixed plane tuple -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The outgoing weighted Wick difference for fixed words tends to zero uniformly
over the guarded incoming ratio and bounded outgoing field division. -/
theorem selectedPositionRetainedSubset_trimmedVariation_tendsto_of_varyingCoupling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin m → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (hEven : ∀ i, Even (f i)) (hm : m ≤ 1)
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ)
      (orderFactor : ℂ) (branch : (K.trim dirs hm).Branch),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ κ', 0 < κ → κ < κ' → κ' ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(U i).variation) < ⊤) →
        ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
          (side : ι → Ioi (0 : ℝ)) (g ζ : ι → ℂ),
        Tendsto (fun a => (side a).val) l atTop →
        (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
        (∀ a, ‖(ζ a)⁻¹‖ ≤ 2) →
        Tendsto (fun a : ι =>
          let L := side a
          let T := (packet7InitialRadius D / 2) * L.val
          have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
          have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
          haveI : Fact (0 < T) := ⟨hT⟩
          haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
          haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
          ∫⁻ z, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • z)
            ∂(K.trimmedCoefficient (nativePositionShellGeometryT D (g a) j L.val)
                  (nativePositionTrimGeometryT T R hR) root dirs keepSource hm U inputScale
                  orderFactor (ζ a) branch -
                K.trimmedCoefficient (nativePositionShellGeometryP D (g a) j) nativePositionTrimGeometryP
                  root dirs keepSource hm U inputScale orderFactor (ζ a) branch).variation)
          l (𝓝 0) := by
  obtain ⟨κ₁, hκ₁, hVariation⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto_of_varyingCoupling P
  obtain ⟨B, κ₂, hB, hκ₂, hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  obtain ⟨κ₃, hκ₃, hTorus⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨min κ₁ (min κ₂ κ₃), lt_min hκ₁ (lt_min hκ₂ hκ₃), ?_⟩
  intro i j r m f src β K root dirs hDirs keepSource hSlots hEven hm U _ inputScale
    orderFactor branch D R κ κ' hκ hReserve hCap hInput ι l _ _ side g ζ hSide hz hζ
  have h₁ := hReserve.le.trans (hCap.trans (min_le_left _ _))
  have h₂ := hCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ := hReserve.le.trans (hCap.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let t (a : ι) : Ioi (0 : ℝ) := ⟨(packet7InitialRadius D / 2)*(side a).val,
    mul_pos (packet7InitialRadius_half_pos D) (side a).property⟩
  let A (a : ι) :=
    haveI : Fact (0 < (t a).val) := ⟨(t a).property⟩
    K.coefficient (nativePositionShellGeometryT D (g a) j (side a).val) root dirs keepSource
      U inputScale orderFactor
  let V (a : ι) := K.coefficient (nativePositionShellGeometryP D (g a) j) root dirs keepSource
      U inputScale orderFactor
  have ht : Tendsto (fun a : ι => (t a).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 hSide
  have hTa (a : ι) :
      haveI : Fact (0 < R*(t a).val) := ⟨mul_pos hR (t a).property⟩
      IsFiniteMeasure (A a).variation ∧
      (∫⁻ x, referenceUV_torusSteinerWeight (R*(t a).val) κ (R • x) ∂(A a).variation) < ⊤ := by
    letI : Fact (0 < (t a).val) := ⟨(t a).property⟩
    letI : Fact (0 < R*(t a).val) := ⟨mul_pos hR (t a).property⟩
    letI (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin (src k)) := hSlots k
    exact hTorus i (g a) j (hz a) (side a).property κ hκ.le h₃ K root dirs hDirs hEven keepSource
      inputScale orderFactor U (fun k =>
        ((lintegral_mono (fun x => referencePlanar_torusSteinerWeight_le_planar
          (R*(t a).val) κ hκ.le (R • x))).trans
          (lintegral_mono (fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hReserve.le
            (R • x)))).trans_lt (hInput k))
  letI : ∀ a, IsFiniteMeasure (A a).variation := fun a => (hTa a).1
  have hP (a : ι) := hPlane i (g a) j (hz a) κ' (hκ.le.trans hReserve.le) h₂
    K root dirs hDirs hSlots keepSource U inputScale orderFactor hInput
  letI : ∀ a, IsFiniteMeasure (V a).variation := fun a => (hP a).1
  have hMass : (∏ k, ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(U k).variation) < ⊤ :=
    ENNReal.prod_lt_top fun k _ => hInput k
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨.inl ⟨0, K.degree_pos⟩⟩
  have hTrim := (K.trim dirs hm).weightedVariation_tendsto_of_input_and_spatialReserve t ht R κ hR hκ
    A V κ' hReserve _ (by finiteness) (Eventually.of_forall fun a => (hP a).2)
    (Eventually.of_forall fun a => (hTa a).2)
    (hVariation i j K root dirs hDirs keepSource hSlots U inputScale orderFactor κ hκ.le h₁
      (fun k => (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ
        hReserve.le (R • x)).trans_lt (hInput k)) side g hSide hz) branch
  let C := ENNReal.ofReal ((2 : ℝ)^(K.degree / 2))
  have hUpper := ENNReal.Tendsto.const_mul (a := C) hTrim (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le) ?_
  intro a
  simp only [NativePositionRetainedSubset.trimmedCoefficient, ← smul_sub, VectorMeasure.variation_smul,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, t, A, V]
  refine mul_le_mul' ?_ le_rfl
  change ‖(ζ a)⁻¹ ^ (K.degree / 2)‖ₑ ≤ C
  rw [← ofReal_norm, norm_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hζ a) _)

end TiltedIsing.Impl.Reference.Packet7R1
