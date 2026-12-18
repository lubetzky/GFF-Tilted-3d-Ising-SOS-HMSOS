-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryTaylorLimit
public import TiltedIsing.Impl.Reference.PositionShellConsistency
import Mathlib.Tactic

/-! # Ordinary shell convergence for the prepared UV input and later inputs -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On fixed plane words, the whole ordinary torus shell converges in the
comparison mass to the plane shell with its own signed Taylor contacts
and the same outgoing kinetic subtraction. The plane contacts here are
the actual extracted amplitudes, including the contacts of nonlocal UV words. -/
theorem selectedPositionOrdinaryShellRows_fixedInput_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let ζ := nativeDivisor D g (j+1)
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (V : NativePositionWords labels)
        [∀ n l, IsFiniteMeasure (V n l).variation] (κ ρ a A : ℝ),
        0 < κ → κ ≤ κ₀ → 0 ≤ ρ → 0 < a → 0 < A →
      ‖ζ⁻¹‖ ≤ 2 → ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
      a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (V 0) < ⊤ →
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n l).variation) < ⊤) →
      let price (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V 0 l).variation
      (∑' l, price l) < ⊤ → ENNReal.ofReal θ * (∑' l, price l) ≤ 1/2 →
      let aP n l := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) ζ V n l -
          nativePositionKineticContacts D g (j+1) n l
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        let T := (packet7InitialRadius D/2)*L.val
        have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T) := ⟨hT⟩
        haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
        haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
          (nativePositionShellRowsT_withContacts labels D g j L.val V 0 -
            nativePositionShellRowsP labels nativePositionLocalWordLabels D g j V aP 0))
        (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hShell⟩ :=
    selectedPositionShellRows_fixedInput_tendsto_of_contacts P
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hContact⟩ :=
    selectedPositionOrdinaryTaylorContacts_tendsto P
  refine ⟨max θc θs, max Γc Γs, min κc κs, hθc.trans_le (le_max_left _ _),
    hΓc.trans (le_max_left _ _), lt_min hκc hκs, ?_⟩
  intro i g j D R ζ hz I labels V _ κ ρ a A hκ hcap hρ ha hA hDiv hReserve hGram
    hTree hTree' haA hMass hDirs hWin price hFin hSmall aP
  have hSmall' (θ : ℝ) (hθ : θ ≤ max θc θs) :
      ENNReal.ofReal θ * (∑' l, price l) ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) (show (∑' l, price l) ≤ _ from le_rfl)).trans hSmall
  let T (L : ℝ) := (packet7InitialRadius D/2)*L
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let aT (L : {L : ℝ // 0 < L}) n l :=
    haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
      (nativePositionTrimGeometryT (T L.val) R hR) (nativeDivisor D g j) ζ V n l -
        nativePositionKineticContacts D g (j+1) n l
  have hContacts (l : NativePositionLocalLabel 0) :
      Tendsto (fun L => aT L 0 l) (comap Subtype.val atTop) (𝓝 (aP 0 l)) :=
    (hContact i g j hz κ hκ (hcap.trans (min_le_right _ _)) labels hDirs V a A ha hA
      (le_trans (by gcongr; apply le_max_right) hTree') haA
      ((le_max_right Γc Γs).trans hGram) hFin (hSmall' θs (le_max_right _ _)) l).sub_const _
  have hPrice : (∑' l : I 0, ENNReal.ofReal (A^(labels.degree 0 l) *
        (Real.sqrt R)^(labels.degree 0 l) * R^(ordinaryJetOrder (labels.directions 0 l) +
          (0 : Fin 2).val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
          ∂(((if (0 : Fin 2) = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) ^
            (labels.degree 0 l/2)) • V 0 l).variation) = ∑' l, price l := by
    simp only [price, Fin.val_zero, add_zero, ite_true, one_pow, one_smul]
  have hTreeC : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γc ≤ A := by
    have hRoot : Real.sqrt Γc ≤ Real.sqrt (max Γc Γs) :=
      Real.sqrt_le_sqrt (le_max_left _ _)
    have hFour : 4 * Real.sqrt Γc ≤ 4 * Real.sqrt (max Γc Γs) :=
      mul_le_mul_of_nonneg_left hRoot (by norm_num)
    exact (add_le_add (show ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ _ from le_rfl) hFour).trans hTree
  refine hShell i g j hz labels nativePositionLocalWordLabels V aT aP 0 κ ρ A hκ
    (hcap.trans (min_le_left _ _)) hρ hA ?_ hReserve
    ((le_max_left Γc Γs).trans hGram) ?_ hMass hDirs hWin ?_ ?_ ?_ hContacts
  · simpa only [ite_true, mul_one] using hDiv
  · simpa only [ite_true] using hTreeC
  · rwa [hPrice]
  · rwa [hPrice]
  · rw [hPrice]
    exact hSmall' θc (le_max_left _ _)

end TiltedIsing.Impl.Reference.Packet7R1
