-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryWickSeriesLimit
public import TiltedIsing.Impl.Reference.PositionOrdinaryCarrySeries
import Mathlib.Tactic

/-! # Fixed-input ordinary Taylor contacts, including the UV seed -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- All signed ordinary contacts of fixed plane words converge to the
plane extraction. The uncontracted input may have nonlocal relevant
words, as occurs at the prepared UV seed. -/
theorem selectedPositionOrdinaryTaylorContacts_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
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
      ∀ lab : NativePositionLocalLabel 0,
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.val) R
            (inv_pos.mpr (pow_pos zero_lt_two _))) (nativeDivisor D g j)
          (nativeDivisor D g (j+1)) U 0 lab)
        (comap Subtype.val atTop)
        (𝓝 (nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 0 lab)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hWick⟩ := selectedPositionOrdinaryWickContacts_tendsto P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U _ a A ha hA hRes hRes' hGram price hFin hSmall lab
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let T (L : {L : ℝ // 0 < L}) : {T : ℝ // 0 < T} :=
    ⟨packet7InitialRadius D / 2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  have hT : Tendsto (fun L => (T L).val) (comap Subtype.val atTop) atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_comap
  have hMass : nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0) < ⊤ := by
    simpa only [nativeJetPlaneFamilyMass, price, Fin.val_zero, add_zero] using hFin
  letI : ∀ l, IsFiniteMeasure (U 0 l).variation := fun l => inferInstance
  have hCarry := nativePositionOrdinaryCarryContacts_tendsto labels U R κ A hR hκ hA
    T hT (nativeDivisor D g (j+1)) lab hMass
  have hLim := hWick i g j hz κ hκ hcap labels hDirs U a A ha hA hRes hRes' hGram hFin hSmall lab
  have hZero (r : ℕ) (k : Fin (r+1)) : nativePositionTupleSector 0 k = 0 := by
    cases k using Fin.cases <;> rfl
  simpa only [nativePositionShellTaylorContacts, nativePositionConnectedContactRowT, hZero,
    ite_true, one_pow, one_smul] using hCarry.add hLim

end TiltedIsing.Impl.Reference.Packet7R1
