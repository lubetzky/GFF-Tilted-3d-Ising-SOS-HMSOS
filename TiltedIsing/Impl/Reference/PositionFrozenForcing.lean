-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformOrdinaryShell
import Mathlib.Order.Filter.Prod

/-! # Uniform period thresholds for a frozen ordinary input -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For one frozen plane input, the full signed shell comparison gives one
period threshold for all couplings satisfying the two divisor guards. -/
theorem selectedPositionOrdinaryShellRows_fixedInput_eventually_uniform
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
      ∀ (K : Set ℂ),
      (∀ g ∈ K, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ g ∈ K, ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 2) →
      (∀ g ∈ K, let z := ‖(nativeDivisor D g (j+1))⁻¹‖
        ρ * Real.sqrt (z/2) + A/4 ≤ A ∧ ρ * Real.sqrt (z/2) + 4 * Real.sqrt Γ ≤ A) →
      let forcing (L : Ioi (0 : ℝ)) (g : ℂ) :=
        let T := (packet7InitialRadius D/2)*L.val
        have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T) := ⟨hT⟩
        haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
        haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let aP := fun n l =>
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) V n l -
          nativePositionKineticContacts D g (j+1) n l
        nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
          (nativePositionShellRowsT_withContacts labels D g j L.val V 0 -
            nativePositionShellRowsP labels nativePositionLocalWordLabels D g j V aP 0)
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g ∈ K, ∀ hL : 0 < L,
        forcing ⟨L, hL⟩ g ≤ ε := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hComparison⟩ :=
    selectedPositionOrdinaryShellRows_fixedInput_tendsto_of_varyingCoupling P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i j I labels V _ κ κ' ρ a A hκ hκ' hCap hρ ha hA hTree hDegree D R e
    hGram hMass hDirs hSpatial hFin hSmall K hz hDiv hGuard forcing ε hε
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · exact Eventually.of_forall fun L g hg => False.elim (by simpa [hEmpty] using hg)
  haveI : Nonempty K := hNonempty.to_subtype
  let side (x : ℝ × K) : Ioi (0 : ℝ) :=
    ⟨max 1 x.1, zero_lt_one.trans_le (le_max_left _ _)⟩
  let g (x : ℝ × K) : ℂ := x.2
  let l : Filter (ℝ × K) := (atTop : Filter ℝ) ×ˢ ⊤
  have hSide : Tendsto (fun x => (side x).val) l atTop :=
    tendsto_atTop_mono (fun x => le_max_right _ _) tendsto_fst
  have hLimit : Tendsto (fun x => forcing (side x) (g x)) l (𝓝 0) :=
    hComparison i j labels V κ κ' ρ a A hκ hκ' hCap hρ ha hA hTree hDegree
    hGram hMass hDirs hSpatial hFin hSmall side g hSide
    (fun x => hz _ x.2.property) (fun x => hDiv _ x.2.property) (fun x => hGuard _ x.2.property)
  have hEventually := hLimit.eventually (Iio_mem_nhds hε)
  obtain ⟨p, hp, q, hq, hAll⟩ := eventually_prod_iff.mp hEventually
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with L hL hOne
  intro z hzK hLpos
  let x : ℝ × K := (L, ⟨z, hzK⟩)
  have h : forcing (side x) (g x) < ε :=
    hAll hL (show q x.2 from eventually_top.mp hq _)
  have hs : side x = ⟨L, hLpos⟩ := Subtype.ext (max_eq_right hOne)
  rw [hs] at h
  exact h.le

end TiltedIsing.Impl.Reference.Packet7R1
