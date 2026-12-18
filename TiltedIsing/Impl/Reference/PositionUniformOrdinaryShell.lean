-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformShellEnvelope
public import TiltedIsing.Impl.Reference.PositionUniformTaylorContacts
import Mathlib.Tactic

/-! # Uniform comparison of complete ordinary shells on a frozen input -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the same frozen plane words, the full torus shell converges to the
full plane shell in outgoing weighted mass along the guarded period
filter. Both shells subtract the same kinetic contact on the common labels. -/
theorem selectedPositionOrdinaryShellRows_fixedInput_tendsto_of_varyingCoupling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (V : NativePositionWords labels) [∀ n a, IsFiniteMeasure (V n a).variation]
      (κ κ' ρ a A : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 0 ≤ ρ → 0 < a → 0 < A →
      a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let e (n : Fin 2) (a : I n) :=
        ENNReal.ofReal (A^(labels.degree n a) * (Real.sqrt R)^(labels.degree n a) *
          R^(ordinaryJetOrder (labels.directions n a) + n.val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation
      Γ ≤ (A/4)^2 →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (V 0) < ⊤ →
      (∀ n a k, (labels.directions n a k).length ≤ 2) →
      (∀ n a, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(V n a).variation) < ⊤) →
      (∑' a, e 0 a) < ⊤ → ENNReal.ofReal θ * (∑' a, e 0 a) ≤ 1/2 →
      ∀ {Side : Type} {l : Filter Side} [l.IsCountablyGenerated] [l.NeBot]
        (side : Side → Ioi (0 : ℝ)) (g : Side → ℂ),
      Tendsto (fun L => (side L).val) l atTop →
      (∀ L, ‖nativeStepRatio D (g L) j‖ ≤ 1/2) →
      (∀ L, ‖(nativeDivisor D (g L) (j+1))⁻¹‖ ≤ 2) →
      (∀ L, let z := ‖(nativeDivisor D (g L) (j+1))⁻¹‖
        ρ * Real.sqrt (z/2) + A/4 ≤ A ∧ ρ * Real.sqrt (z/2) + 4 * Real.sqrt Γ ≤ A) →
      Tendsto (fun L : Side =>
        let T := (packet7InitialRadius D/2)*(side L).val
        have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) (side L).property
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T) := ⟨hT⟩
        haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
        haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let aP := fun n l =>
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D (g L) j)
            nativePositionTrimGeometryP (nativeDivisor D (g L) j) (nativeDivisor D (g L) (j+1)) V n l -
          nativePositionKineticContacts D (g L) (j+1) n l
        nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
          (nativePositionShellRowsT_withContacts labels D (g L) j (side L).val V 0 -
            nativePositionShellRowsP labels nativePositionLocalWordLabels D (g L) j V aP 0)) l (𝓝 0) := by
  obtain ⟨θe, Γe, κe, hθe, hΓe, hκe, hShell⟩ :=
    selectedPositionOrdinaryShellRows_fixedInput_tendsto_of_varyingCoupling_and_contacts P
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hContact⟩ :=
    selectedPositionOrdinaryTaylorContacts_sub_tendsto_of_varyingCoupling P
  refine ⟨max θe θc, max Γe Γc, min κe κc, hθe.trans_le (le_max_left _ _),
    hΓe.trans (le_max_left _ _), lt_min hκe hκc, ?_⟩
  intro i j I labels V _ κ κ' ρ a A hκ hReserve hCap hρ ha hA hTree hDegree D R e
    hGram hPlaneMass hDirs hStrong hFin hSmall Side l _ _ side g hSide hz hDiv hGuard
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let aP (L : Side) n lab :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D (g L) j)
      nativePositionTrimGeometryP (nativeDivisor D (g L) j) (nativeDivisor D (g L) (j+1)) V n lab -
      nativePositionKineticContacts D (g L) (j+1) n lab
  let aT (L : Side) n lab :=
    let T := (packet7InitialRadius D/2)*(side L).val
    haveI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) (side L).property⟩
    haveI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D (g L) j (side L).val)
      (nativePositionTrimGeometryT T R hR) (nativeDivisor D (g L) j) (nativeDivisor D (g L) (j+1)) V n lab -
      nativePositionKineticContacts D (g L) (j+1) n lab
  have hPrice :
      (∑' l, ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
        R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V 0 l).variation) = ∑' l, e 0 l := by
    simp only [e, Fin.val_zero, add_zero]
  have hsmall (θ : ℝ) (hθ : θ ≤ max θe θc) :
      ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) (show (∑' l, e 0 l) ≤ _ from le_rfl)).trans hSmall
  have hCt (lab : NativePositionLocalLabel 0) :
      Tendsto (fun L => aT L 0 lab - aP L 0 lab) l (𝓝 0) := by
    have h := hContact i j κ κ' hκ hReserve (hCap.trans (min_le_right _ _))
      labels hDirs V a A ha hA (le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γe Γc)) (by norm_num))) hTree)
      hDegree ((le_max_right Γe Γc).trans hGram) (hPrice.trans_lt hFin)
      (by rw [hPrice]; exact hsmall θc (le_max_right _ _)) (hStrong 0)
      lab side g hSide hz hDiv
    simpa only [aT, aP, sub_sub_sub_cancel_right] using h
  have hSg (L : Side) :
      let z := ‖(nativeDivisor D (g L) (j+1))⁻¹‖
      ρ * Real.sqrt (z/2) + A/4 ≤ A ∧ ρ * Real.sqrt (z/2) + 4 * Real.sqrt Γe ≤ A := by
    refine ⟨(hGuard L).1, le_trans ?_ (hGuard L).2⟩
    gcongr
    exact le_max_left Γe Γc
  exact hShell i j labels nativePositionLocalWordLabels V κ κ' ρ A hκ hReserve
    (hCap.trans (min_le_left _ _)) hρ hA ((le_max_left Γe Γc).trans hGram) hPlaneMass hDirs hStrong
    hFin (hsmall θe (le_max_left _ _)) side g aT aP hSide hz hDiv hSg hCt

end TiltedIsing.Impl.Reference.Packet7R1
