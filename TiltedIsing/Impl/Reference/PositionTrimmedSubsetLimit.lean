-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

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

/-- The actual post-trim signed Wick rows for a fixed plane tuple
converge in outgoing weighted variation, with the same field divisor
on both sides. The order-zero case includes the unary contractions. -/
theorem selectedPositionRetainedSubset_trimmedVariation_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin m → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (hEven : ∀ i, Even (f i)) (hm : m ≤ 1)
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ)
      (orderFactor ζ : ℂ) (branch : (K.trim dirs hm).Branch),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 < κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        Tendsto (fun L : Ioi (0 : ℝ) =>
          let T := (packet7InitialRadius D / 2) * L.val
          have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
          have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
          haveI : Fact (0 < T) := ⟨hT⟩
          haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
          haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
          ∫⁻ z, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • z)
            ∂(K.trimmedCoefficient (nativePositionShellGeometryT D g j L.val)
                  (nativePositionTrimGeometryT T R hR) root dirs keepSource hm U inputScale
                  orderFactor ζ branch -
                K.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
                  root dirs keepSource hm U inputScale orderFactor ζ branch).variation)
          (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨κ₁, hκ₁, hVariation⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto P
  obtain ⟨B, κ₂, hB, hκ₂, hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  obtain ⟨κ₃, hκ₃, hTorus⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨min κ₁ (min κ₂ κ₃), lt_min hκ₁ (lt_min hκ₂ hκ₃), ?_⟩
  intro i g j hz r m f src β K root dirs hDirs keepSource hSlots hEven hm U _ inputScale
    orderFactor ζ branch D R κ hκ hCap hInput
  have h₁ := hCap.trans (min_le_left _ _)
  have h₂ := hCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ := hCap.trans ((min_le_right _ _).trans (min_le_right _ _))
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let Side := Ioi (0 : ℝ)
  let t (L : Side) : Side := ⟨(packet7InitialRadius D / 2)*L.val,
    mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  let A (L : Side) :=
    haveI : Fact (0 < (t L).val) := ⟨(t L).property⟩
    K.coefficient (nativePositionShellGeometryT D g j L.val) root dirs keepSource
      U inputScale orderFactor
  let V := K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource
      U inputScale orderFactor
  have ht : Tendsto (fun L : Side => (t L).val) (comap Subtype.val atTop) atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have hTa (L : Side) :
      haveI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
      IsFiniteMeasure (A L).variation ∧
      (∫⁻ x, referenceUV_torusSteinerWeight (R*(t L).val) κ (R • x) ∂(A L).variation) < ⊤ := by
    letI : Fact (0 < (t L).val) := ⟨(t L).property⟩
    letI : Fact (0 < R*(t L).val) := ⟨mul_pos hR (t L).property⟩
    letI (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin (src k)) := hSlots k
    exact hTorus i g j hz L.property κ hκ.le h₃ K root dirs hDirs hEven keepSource inputScale
      orderFactor U (fun k =>
        (lintegral_mono (fun x => referencePlanar_torusSteinerWeight_le_planar
          (R*(t L).val) κ hκ.le (R • x))).trans_lt (hInput k))
  letI : ∀ L, IsFiniteMeasure (A L).variation := fun L => (hTa L).1
  have hP := hPlane i g j hz κ hκ.le h₂ K root dirs hDirs hSlots keepSource U inputScale
    orderFactor hInput
  letI : IsFiniteMeasure V.variation := hP.1
  have hPv : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation) < ⊤ := by
    refine hP.2.trans_lt ?_
    dsimp only
    have hMass : (∏ k, ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U k).variation) < ⊤ :=
      ENNReal.prod_lt_top fun k _ => hInput k
    finiteness
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨.inl ⟨0, K.degree_pos⟩⟩
  have hTrim := (K.trim dirs hm).weightedVariation_tendsto_of_input t ht R κ hR hκ A V hPv
    (Eventually.of_forall fun L => (hTa L).2)
    (hVariation i g j hz K root dirs hDirs keepSource hSlots U inputScale orderFactor κ hκ.le h₁
      hInput) branch
  let a := ζ⁻¹ ^ (K.degree / 2)
  have hScale := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) hTrim (Or.inr enorm_lt_top.ne)
  simp only [mul_zero] at hScale
  convert hScale using 1
  funext L
  simp only [NativePositionRetainedSubset.trimmedCoefficient, ← smul_sub, VectorMeasure.variation_smul,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, t, A, V, a]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
