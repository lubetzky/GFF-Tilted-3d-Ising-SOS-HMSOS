-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUndividedQuarticLimit
import TiltedIsing.Impl.Reference.PositionQuarticContactPrice
import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # Uniform variation of the raw plane quartic rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a common incoming ratio, the signed quartic difference of the two
plane tuple rows has an absolute sum bounded by the input difference mass. -/
theorem selectedPositionPlaneQuarticRows_difference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
        (∀ n l k, (labels.directions n l k).length ≤ 2) →
        ∀ (U V : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
          [∀ n l, IsFiniteMeasure (V n l).variation] (a A : ℝ),
          0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
        let mass (Y : ∀ l : I 0, VectorMeasure ((Fin (labels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
          nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) Y
        ENNReal.ofReal θ * (mass (U 0) + mass (V 0)) ≤ 1/2 →
        let contact (Y : NativePositionWords labels) (x : Σ r, NativePositionShellTuple I 0 r) :=
          ((x.1+1 : ℕ) : ℂ)⁻¹ *
            ∑ k, nativePositionUndividedRowQuarticContactP labels D g j Y x.2 k
        (∑' x, ‖contact U x - contact V x‖ₑ) ≤
          24 * ENNReal.ofReal ((a^4)⁻¹) * (ENNReal.ofReal N + 20) * mass (U 0 - V 0) := by
  classical
  obtain ⟨θ, Γ, N, κ₁, hθ, hΓ, hN, hκ₁, hDiff⟩ :=
    selectedPositionUndividedRows_quarticContact_difference_le P
  obtain ⟨κ₂, hκ₂, hLimit⟩ := selectedPositionUndividedRow_quarticContact_tendsto P
  refine ⟨θ, Γ, N, min κ₁ κ₂, hθ, hΓ, hN, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U V _ _ a A ha hA hRes4 hRes hGram mass hSmall
    contact
  let E := mass (U 0) + mass (V 0)
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSlots (n : Fin 2) (l : I n) : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) :=
    ⟨.inl ⟨0, labels.positive n l⟩⟩
  have hFiniteE : E ≠ ⊤ := by
    intro h
    change ENNReal.ofReal θ * E ≤ 1/2 at hSmall
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hSmall
  let period := {L : ℝ // 0 < L}
  let l : Filter period := comap Subtype.val atTop
  have : l.NeBot := comap_val_atTop_neBot
  let ct (Y : NativePositionWords labels) (L : period) (x : Σ r, NativePositionShellTuple I 0 r) :=
    haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) := ⟨mul_pos hR Fact.out⟩
    ((x.1+1 : ℕ) : ℂ)⁻¹ *
      ∑ k, nativePositionUndividedRowQuarticContact labels D g j Y x.2 k L.val
  have hConv (Y : NativePositionWords labels) [∀ n l, IsFiniteMeasure (Y n l).variation]
      (hY : mass (Y 0) ≤ E) (x : Σ r, NativePositionShellTuple I 0 r) :
      Tendsto (fun L => ct Y L x) l (𝓝 (contact Y x)) := by
    have hFin : mass (Y 0) ≠ ⊤ := ne_top_of_le_ne_top hFiniteE hY
    have hWord (t : I 0) :
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) < ⊤ := by
      have ht := ENNReal.ne_top_of_tsum_ne_top hFin t
      have hc : ENNReal.ofReal (A^(labels.degree 0 t) * (Real.sqrt R)^(labels.degree 0 t) *
        R^(ordinaryJetOrder (labels.directions 0 t) + (0 : Fin 2).val) / R^2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      refine lt_top_iff_ne_top.mpr fun htop => ht ?_
      change _ * (∫⁻ y : (Fin (labels.degree 0 t) ⊕ Fin 0) → ℝ × ℝ,
        referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) = ⊤
      rw [show (∫⁻ y : (Fin (labels.degree 0 t) ⊕ Fin 0) → ℝ × ℝ,
        referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) = ⊤ from htop]
      exact ENNReal.mul_top hc
    refine (tendsto_finsetSum _ fun k _ => ?_).const_mul _
    exact hLimit i g j hz labels hDirs hSlots Y (fun _ _ => inferInstance) κ hκ.le
      (hcap.trans (min_le_right ..)) x.1 x.2
      (nativePositionTuple_wordMass_lt_top
        (fun n t => ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y n t).variation)
        hWord x.2) k
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_of_tendsto (tendsto_finsetSum s fun x _ =>
    ((hConv U le_self_add x).sub (hConv V le_add_self x)).enorm) ?_
  refine Eventually.of_forall fun L => (ENNReal.sum_le_tsum s).trans ?_
  let T := (packet7InitialRadius D / 2) * L.val
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let tmass (Y : ∀ l : I 0, VectorMeasure ((Fin (labels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    nativeJetFamilyMass (labels.degree 0) T κ A R R (labels.directions 0) Y
  have hTP (Y) : tmass Y ≤ mass Y := by
    unfold tmass mass nativeJetFamilyMass nativeJetPlaneFamilyMass
    apply ENNReal.tsum_le_tsum
    intro t
    have : Nonempty (Fin (labels.degree 0 t) ⊕ Fin 0) := hSlots 0 t
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • x))
  have hHalf := (mul_le_mul' (le_refl (ENNReal.ofReal θ)) (add_le_add (hTP (U 0))
    (hTP (V 0)))).trans hSmall
  have hBound := hDiff i g j hz L.property κ hκ (hcap.trans (min_le_left ..)) labels hDirs U V
    a A ha hA hRes4 hRes hGram (by exact hHalf)
  change (∑' x, ‖ct U L x - ct V L x‖ₑ) ≤ _ at hBound
  refine hBound.trans ?_
  have hRfactor : ENNReal.ofReal ((a^4 * R^2)⁻¹) * ENNReal.ofReal (R^2) =
      ENNReal.ofReal ((a^4)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  change (24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)) * (ENNReal.ofReal (R^2) *
    (ENNReal.ofReal N * tmass (U 0 - V 0) +
      (32 * ENNReal.ofReal θ * (tmass (U 0) + tmass (V 0)) * tmass (U 0 - V 0) +
        8 * ENNReal.ofReal θ * (tmass (U 0) + tmass (V 0)) * tmass (U 0 - V 0)))) ≤ _
  rw [← mul_assoc, mul_assoc 24, hRfactor, mul_assoc (24 * ENNReal.ofReal ((a^4)⁻¹))]
  apply mul_le_mul' le_rfl
  calc
    _ = (ENNReal.ofReal N + 40 * (ENNReal.ofReal θ * (tmass (U 0) + tmass (V 0)))) *
        tmass (U 0 - V 0) := by ring
    _ ≤ _ := by
      have hActivity : 40 * (ENNReal.ofReal θ * (tmass (U 0) + tmass (V 0))) ≤ 20 :=
        (mul_le_mul' (show (40 : ℝ≥0∞) ≤ 40 from le_rfl) hHalf).trans_eq (by
          rw [show (40 : ℝ≥0∞) = 20 * 2 by norm_num, div_eq_mul_inv, one_mul, mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness), mul_one])
      exact mul_le_mul' (add_le_add le_rfl hActivity) (hTP _)

end TiltedIsing.Impl.Reference.Packet7R1
