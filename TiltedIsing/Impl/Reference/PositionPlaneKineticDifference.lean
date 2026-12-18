-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticTestLimit
import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # Uniform readout of a signed ordinary plane difference -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the same prescribed ratio, the difference of two signed plane
kinetic reads costs a depth-independent constant times the input
difference. Pass the sharp finite-period comparison to the limit. -/
theorem selectedPositionPlaneKineticContactSeries_difference_le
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
        ‖nativePositionKineticContactSeriesP labels D g j U -
            nativePositionKineticContactSeriesP labels D g j V‖ₑ ≤
          72 * ENNReal.ofReal ((a^2)⁻¹) * (ENNReal.ofReal N + 20) * mass (U 0 - V 0) := by
  classical
  obtain ⟨θ₁, Γ₁, N, κ₁, hθ₁, hΓ₁, hN, hκ₁, hDiff⟩ :=
    selectedPositionUndividedRows_kineticContact_difference_le P
  obtain ⟨θ₂, Γ₂, κ₂, hθ₂, hΓ₂, hκ₂, hLimit⟩ := selectedPositionUndividedRows_kineticContact_tendsto P
  obtain ⟨θ₃, Γ₃, N₃, κ₃, hθ₃, hΓ₃, _, hκ₃, hEnv⟩ :=
    selectedPositionUndividedRows_kineticContact_planeEnvelope P
  let θ := max θ₁ (max θ₂ θ₃)
  let Γ := max Γ₁ (max Γ₂ Γ₃)
  refine ⟨θ, Γ, N, min κ₁ (min κ₂ κ₃), hθ₁.trans_le (le_max_left ..),
    hΓ₁.trans (le_max_left ..), hN, lt_min hκ₁ (lt_min hκ₂ hκ₃), ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U V _ _ a A ha hA hRes4 hRes hGram mass hSmall
  let E := mass (U 0) + mass (V 0)
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSlots (n : Fin 2) (l : I n) : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) :=
    ⟨.inl ⟨0, labels.positive n l⟩⟩
  have hReserve (B : ℝ) (hB : B ≤ Γ) : a + 4 * Real.sqrt B ≤ A := by
    nlinarith [Real.sqrt_le_sqrt hB]
  have hSmall' (t : ℝ) (ht : t ≤ θ) : ENNReal.ofReal t * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl).trans hSmall
  have hθ : 0 < θ := hθ₁.trans_le (le_max_left ..)
  have hFiniteE : E ≠ ⊤ := by
    intro h
    have ht := hSmall' θ le_rfl
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at ht
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) ht
  have hU : mass (U 0) ≤ E := le_self_add
  have hV : mass (V 0) ≤ E := le_add_self
  let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
  have : l.NeBot := comap_val_atTop_neBot
  have hConv (Y : NativePositionWords labels) [∀ n l, IsFiniteMeasure (Y n l).variation]
      (hY : mass (Y 0) ≤ E) :
      Tendsto (fun L : {L : ℝ // 0 < L} => nativePositionKineticContactSeries labels D g j Y L.val) l
        (𝓝 (nativePositionKineticContactSeriesP labels D g j Y)) := by
    have hΓ₂' : Γ₂ ≤ Γ := (le_max_left ..).trans (le_max_right ..)
    have h := hLimit i g j hz κ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..)))
      labels hDirs hSlots Y a A ha hA (hReserve Γ₂ hΓ₂') hRes (hΓ₂'.trans hGram)
      (ne_top_of_le_ne_top hFiniteE hY)
      ((mul_le_mul' le_rfl hY).trans (hSmall' θ₂ ((le_max_left ..).trans (le_max_right ..))))
    apply h.congr
    intro L
    simp only [nativePositionKineticContactSeries, dite_eq_left L.property]
    rfl
  apply le_of_tendsto ((hConv U hU).sub (hConv V hV)).enorm
  refine Eventually.of_forall fun L => ?_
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
    intro l
    have : Nonempty (Fin (labels.degree 0 l) ⊕ Fin 0) := hSlots 0 l
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • x))
  have hE : tmass (U 0) + tmass (V 0) ≤ E := add_le_add (hTP _) (hTP _)
  have hΓ₁' : Γ₁ ≤ Γ := le_max_left ..
  have hΓ₃' : Γ₃ ≤ Γ := (le_max_right ..).trans (le_max_right ..)
  let ct (Y : NativePositionWords labels) (x : Σ r, NativePositionShellTuple I 0 r) :=
    ((x.1+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativePositionUndividedRowKineticContact labels D g j L.val Y x.2 k
  have hS (Y : NativePositionWords labels) [∀ n l, IsFiniteMeasure (Y n l).variation]
      (hY : mass (Y 0) ≤ E) : Summable (ct Y) := by
    let e (n : Fin 2) (k : I n) :=
      ENNReal.ofReal (A^(labels.degree n k) * (Real.sqrt R)^(labels.degree n k) *
        R^(ordinaryJetOrder (labels.directions n k)) / R^2) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y n k).variation
    let env (x : Σ r, NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
      if x.1 = 0 then ENNReal.ofReal N₃ * (ENNReal.ofReal (R^2) * e _ (x.2 0))
      else ENNReal.ofReal (R^2) * ENNReal.ofReal θ₃ ^ x.1 * ∏ k, e _ (x.2 k)
    let K := 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)
    obtain ⟨hB, hSum⟩ := hEnv i g j hz κ hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
      labels hDirs hSlots Y a A ha hA (hReserve Γ₃ hΓ₃') hRes (hΓ₃'.trans hGram)
    have hYfin := ne_top_of_le_ne_top hFiniteE hY
    have hYsmall := (mul_le_mul' (show ENNReal.ofReal θ₃ ≤ ENNReal.ofReal θ₃ from le_rfl) hY).trans
      (hSmall' θ₃ ((le_max_right ..).trans (le_max_right ..)))
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have hPoint (x) : ‖ct Y x‖ₑ ≤ K * env x := hB L.property x
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPoint)
    rw [ENNReal.tsum_mul_left]
    have hEnvSum : (∑' x, env x) ≤ ENNReal.ofReal (R^2) * (ENNReal.ofReal N₃ * mass (Y 0) +
      8 * ENNReal.ofReal θ₃ * mass (Y 0) * mass (Y 0)) := hSum hYsmall
    refine ENNReal.mul_ne_top (by dsimp [K]; finiteness) (ne_top_of_le_ne_top ?_ hEnvSum)
    finiteness
  have hBound := hDiff i g j hz L.property κ hκ (hcap.trans (min_le_left ..)) labels hDirs U V
    a A ha hA (hReserve Γ₁ hΓ₁') hRes (hΓ₁'.trans hGram)
    ((mul_le_mul' (show ENNReal.ofReal θ₁ ≤ ENNReal.ofReal θ₁ from le_rfl) hE).trans
      (hSmall' θ₁ (le_max_left ..)))
  change (∑' x, ‖ct U x - ct V x‖ₑ) ≤ _ at hBound
  simp only [nativePositionKineticContactSeries, dite_eq_left L.property]
  change ‖(∑' x, ct U x) - ∑' x, ct V x‖ₑ ≤ _
  rw [← (hS U hU).tsum_sub (hS V hV)]
  refine enorm_tsum_le_tsum_enorm.trans (hBound.trans ?_)
  have hHalf := (mul_le_mul' (show ENNReal.ofReal θ₁ ≤ ENNReal.ofReal θ₁ from le_rfl) hE).trans
    (hSmall' θ₁ (le_max_left ..))
  have hRfactor : ENNReal.ofReal ((a^2 * R^2)⁻¹) * ENNReal.ofReal (R^2) =
      ENNReal.ofReal ((a^2)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  change (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * (ENNReal.ofReal (R^2) *
    (ENNReal.ofReal N * tmass (U 0 - V 0) +
      (32 * ENNReal.ofReal θ₁ * (tmass (U 0) + tmass (V 0)) * tmass (U 0 - V 0) +
        8 * ENNReal.ofReal θ₁ * (tmass (U 0) + tmass (V 0)) * tmass (U 0 - V 0)))) ≤ _
  rw [← mul_assoc, mul_assoc 72, hRfactor, mul_assoc (72 * ENNReal.ofReal ((a^2)⁻¹))]
  apply mul_le_mul' le_rfl
  calc
    _ = (ENNReal.ofReal N + 40 * (ENNReal.ofReal θ₁ * (tmass (U 0) + tmass (V 0)))) *
        tmass (U 0 - V 0) := by
      rw [add_mul, show (40 : ℝ≥0∞) = 32 + 8 by norm_num, add_mul, add_mul]
      congr 1 <;> ac_rfl
    _ ≤ _ := by
      have hActivity : 40 * (ENNReal.ofReal θ₁ * (tmass (U 0) + tmass (V 0))) ≤ 20 :=
        (mul_le_mul' (show (40 : ℝ≥0∞) ≤ 40 from le_rfl) hHalf).trans_eq (by
          rw [show (40 : ℝ≥0∞) = 20 * 2 by norm_num, div_eq_mul_inv, one_mul, mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness), mul_one])
      exact mul_le_mul' (add_le_add le_rfl hActivity) (hTP _)

end TiltedIsing.Impl.Reference.Packet7R1
