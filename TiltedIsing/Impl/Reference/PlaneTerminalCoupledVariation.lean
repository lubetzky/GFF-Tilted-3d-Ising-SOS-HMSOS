-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalOrdinaryVariation
import TiltedIsing.Impl.Reference.PlaneMarkedContactLinear
import Mathlib.Tactic

/-! # The terminal observation of the two propagated differences -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a shared terminal calendar, the normalized signed row difference
is bounded by the changed marked mass and by the changed ordinary mass
times the price of the common source in the latter comparison. -/
theorem selectedPositionPlaneMarkedContactRow_normalized_difference_enorm_tsum_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {I : Fin 2 → Type} (L : NativePositionWordLabels I)
        (U V : NativePositionWords L) (a A : ℝ), 0 < a → 0 < A →
      a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m l).variation) < ⊤) →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V m l).variation) < ⊤) →
      let price (m : Fin 2) (p : I m) :=
        nativePositionPlaneLabelMass (m := m.val) κ A R (L.directions m p)
      let d := (nativeDivisor D g j)⁻¹
      let E := ∑' p : I 0, max (price 0 p (U 0 p)) (price 0 p (V 0 p))
      let Δ₀ := ∑' p : I 0, price 0 p (U 0 p - V 0 p)
      let Δ₁ := ∑' p : I 1, price 1 p (d^(L.degree 1 p/2) • (U 1 p - V 1 p))
      let M := ∑' p : I 1, price 1 p (d^(L.degree 1 p/2) • V 1 p)
      ENNReal.ofReal θ * E ≤ 1/2 →
      ∀ (l : NativePositionLocalLabel 1) (out : ℂ),
      let row Y := nativePositionPlaneMarkedContactRow L
        (nativePositionShellGeometryP D g j) (nativeDivisor D g j) Y l
      (∑' τ, ‖row U τ / out - row V τ / out‖ₑ) ≤
        ‖out⁻¹‖ₑ * ENNReal.ofReal ((a^2)⁻¹) * (3*Δ₁ + 32*ENNReal.ofReal θ*M*Δ₀) := by
  obtain ⟨θo, Γo, capO, hθo, hΓo, hcapO, hOrd⟩ :=
    selectedPositionPlaneMarkedContactRow_difference_enorm_tsum_le_of_commonMarked P
  obtain ⟨θm, Γm, capM, hθm, _, hcapM, hMarked⟩ :=
    selectedPositionPlaneMarkedContactRow_difference_enorm_tsum_le_of_commonOrdinary P
  refine ⟨max θo θm, max Γo Γm, min capO capM, hθo.trans_le (le_max_left ..),
    hΓo.trans (le_max_left ..), lt_min hcapO hcapM, ?_⟩
  intro i g j D R hz κ hκ hcap I L U V a A ha hA hReserve hGram hTrees hDirs hU hV price d E Δ₀ Δ₁ M hSmall l out row
  let Z : NativePositionWords L := fun q p => if q = 0 then U q p else V q p
  have hZ (q : Fin 2) (p : I q) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Z q p).variation) < ⊤ := by
    by_cases h : q = 0
    · simpa only [Z, ite_eq_left h] using hU q p
    · simpa only [Z, ite_eq_right h] using hV q p
  have hTrees' (Γ : ℝ) (hΓ : Γ ≤ max Γo Γm) : a + 4*Real.sqrt Γ ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ)
      (by norm_num : (0 : ℝ) ≤ 4))).trans hTrees
  have hAct (θ : ℝ) (hθ : θ ≤ max θo θm) : ENNReal.ofReal θ * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) le_rfl).trans hSmall
  have hOrdAct : ENNReal.ofReal θm *
      nativeJetPlaneFamilyMass (L.degree 0) κ A R R (L.directions 0) (U 0) ≤ 1/2 := by
    refine (mul_le_mul' le_rfl ?_).trans (hAct θm (le_max_right ..))
    exact ENNReal.tsum_le_tsum fun p => le_max_left (price 0 p (U 0 p)) _
  have hZ₀ : U 0 = Z 0 := by funext p; simp only [Z, ite_true]
  have hZ₁ : Z 1 = V 1 := by funext p; simp only [Z, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  have hm := hMarked i g j hz κ hκ (hcap.trans (min_le_right ..))
    L U Z a A ha hA hReserve ((le_max_right ..).trans hGram) (hTrees' Γm (le_max_right ..))
    hDirs hU hZ hZ₀ hOrdAct l
  have ho := hOrd i g j (hz.trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..)) L Z V
    (nativeDivisor D g j) a A ha (hTrees' Γo (le_max_left ..)) hDirs hZ hV hZ₁
    (by simpa only [Z, ite_true] using hAct θo (le_max_left ..)) l
  have hm' : (∑' τ, ‖row U τ - row Z τ‖ₑ) ≤ 3 * ENNReal.ofReal ((a^2)⁻¹) * Δ₁ := by
    simpa only [nativeJetPlaneFamilyMass, price, Δ₁, hZ₁, nativePositionPlaneLabelMass] using hm
  have ho' : (∑' τ, ‖row Z τ - row V τ‖ₑ) ≤
      ENNReal.ofReal ((a^2)⁻¹) * (32*ENNReal.ofReal (max θo θm)*M*Δ₀) := by
    refine ho.trans ?_
    simp only [← hZ₀, hZ₁]
    exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (le_max_left ..))) le_rfl) le_rfl)
  calc
    _ = ‖out⁻¹‖ₑ * ∑' τ, ‖row U τ - row V τ‖ₑ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro τ
      rw [← sub_div, div_eq_mul_inv, enorm_mul, mul_comm]
    _ ≤ ‖out⁻¹‖ₑ * ((∑' τ, ‖row U τ - row Z τ‖ₑ) + ∑' τ, ‖row Z τ - row V τ‖ₑ) := by
      refine mul_le_mul' le_rfl ?_
      rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro τ
      calc
        ‖row U τ - row V τ‖ₑ = ‖(row U τ - row Z τ) + (row Z τ - row V τ)‖ₑ := by
          rw [sub_add_sub_cancel]
        _ ≤ _ := enorm_add_le _ _
    _ ≤ ‖out⁻¹‖ₑ * (3 * ENNReal.ofReal ((a^2)⁻¹) * Δ₁ +
        ENNReal.ofReal ((a^2)⁻¹) * (32*ENNReal.ofReal (max θo θm)*M*Δ₀)) :=
      mul_le_mul' le_rfl (add_le_add hm' ho')
    _ = _ := by
      rw [mul_assoc ‖out⁻¹‖ₑ, mul_add (ENNReal.ofReal ((a^2)⁻¹))]
      congr 2
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
