-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformWickContacts
import TiltedIsing.Impl.Reference.PositionUniformCarryContacts

/-! # Uniform comparison of the complete signed ordinary Taylor sum -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Every signed ordinary Taylor sum has a uniform large-period comparison
on the same frozen plane words, including the nonlocal UV carry contacts. -/
theorem selectedPositionOrdinaryTaylorContacts_sub_tendsto_of_varyingCoupling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ∀ κ κ', 0 < κ → κ < κ' → κ' ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
        (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
        (a A : ℝ), 0 < a → 0 < A →
        a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let price (n : Fin 2) (l : I n) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation
      (∑' l, price 0 l) < ⊤ → ENNReal.ofReal θ * (∑' l, price 0 l) ≤ 1/2 →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(U 0 l).variation) < ⊤) →
      ∀ (lab : NativePositionLocalLabel 0)
        {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
        (side : ι → Ioi (0 : ℝ)) (g : ι → ℂ),
      Tendsto (fun a => (side a).val) l atTop →
      (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
      (∀ a, ‖(nativeDivisor D (g a) (j+1))⁻¹‖ ≤ 2) →
      Tendsto (fun a : ι =>
        let L := side a
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D (g a) j L.val)
          (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.val) R
            (inv_pos.mpr (pow_pos zero_lt_two _))) (nativeDivisor D (g a) j)
          (nativeDivisor D (g a) (j+1)) U 0 lab -
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D (g a) j)
          nativePositionTrimGeometryP (nativeDivisor D (g a) j)
          (nativeDivisor D (g a) (j+1)) U 0 lab) l (𝓝 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hWick⟩ :=
    selectedPositionOrdinaryWickContacts_sub_tendsto_of_varyingCoupling P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i j D R κ κ' hκ hReserve hcap I labels hDirs U _ a A ha hA hRes hRes' hGram
    price hFin hSmall hStrong lab ι l _ _ side g hSide hz hζ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let T (a : ι) : Ioi (0 : ℝ) :=
    ⟨packet7InitialRadius D / 2 * (side a).val,
      mul_pos (packet7InitialRadius_half_pos D) (side a).property⟩
  have hT : Tendsto (fun a => (T a).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hSide
  have hMass : nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0) < ⊤ := by
    simpa only [nativeJetPlaneFamilyMass, price, Fin.val_zero, add_zero] using hFin
  letI : ∀ a, IsFiniteMeasure (U 0 a).variation := fun _ => inferInstance
  have hCarry := nativePositionOrdinaryCarryContacts_sub_tendsto_of_boundedDivisor labels U R κ A
    hR hκ hA T hT (fun a => nativeDivisor D (g a) (j+1)) hζ lab hMass
  have hLim := hWick i j κ κ' hκ hReserve hcap labels hDirs U a A ha hA hRes hRes' hGram hFin
    hSmall hStrong lab side g hSide hz hζ
  have hZero (r : ℕ) (k : Fin (r+1)) : nativePositionTupleSector 0 k = 0 := by
    cases k using Fin.cases <;> rfl
  simpa only [nativePositionShellTaylorContacts, nativePositionConnectedContactRowT, hZero,
    ite_true, one_pow, one_smul, add_sub_add_comm, add_zero, T] using hCarry.add hLim

end TiltedIsing.Impl.Reference.Packet7R1
