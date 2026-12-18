-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticEndpointDecay
public import TiltedIsing.Impl.Reference.PositionPlaneQuarticContactDifference

/-! # Guarded endpoint decay of the ordinary plane quartic contact -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On a guarded common prefix, the initial difference bounds the signed
raw quartic readout difference at the three-quarter rate. The activity
ceiling and the initial difference can be chosen independently. -/
theorem selectedPositionPlaneTrack_quarticContact_difference_le_of_prefixGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
    ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 →
    ∀ M : ℝ≥0∞, M < ⊤ → ENNReal.ofReal θ * M ≤ 1/2 →
    320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * M ≤ 1/25 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed pure : NativePositionWords base.2) (J : ℕ),
      let D := packet7C3SelectedChart P i
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let U := nativePositionPlaneTrack base D g w 0 seed
      let V := nativePositionPlaneTrack base D g w 0 pure
      let mass (j : ℕ) (Y : NativePositionWords (labels j)) :=
        nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
          ((labels j).directions 0) (Y 0)
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ j ≤ J, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j ≤ J, ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 201/200) →
      (∀ j ≤ J, mass j (U j) + mass j (V j) ≤ M) →
      (∀ j ≤ J, ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(U j 1 l).variation) < ⊤) →
      (∀ j ≤ J, ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(V j 1 l).variation) < ⊤) →
      ∀ B : ℝ≥0∞, mass 0 (U 0 - V 0) ≤ B → mass 1 (U 1 - V 1) ≤ B →
      ∀ j ≤ J,
      let contact (Y : NativePositionWords (labels j)) :=
        nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) 1 Y 0 (.inr nativePositionLocalQuarticColors)
      ‖contact (U j) - contact (V j)‖ₑ ≤
        (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) * (ENNReal.ofReal N + 20)) *
          (B * ENNReal.ofReal (decay (3/4)) ^ (j-1)) := by
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, hDecay⟩ :=
    selectedPositionPlaneTrack_differenceMass_le_of_prefixGuards P
  obtain ⟨θ₂, Γ₂, N, κ₂, hθ₂, hΓ₂, hN, hκ₂, hRead⟩ :=
    selectedPositionPlaneQuarticContact_difference_le P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  refine ⟨θ, Γ, N, min κ₁ κ₂, hθ₁.trans_le (le_max_left ..), hΓ₁.trans (le_max_left ..),
    hN, lt_min hκ₁ hκ₂, ?_⟩
  intro κ hκ hcap ρ hρ hρΓ hu M hM hSmall hc i g w base seed pure J D labels R U V mass
    hBase hz hDiv hMass hU₁ hV₁ B hB₀ hB₁ j hj contact
  have hR (k : ℕ) : 0 < R k := inv_pos.mpr (pow_pos zero_lt_two _)
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  have hWeighted (k : ℕ) (Y : NativePositionWords (labels k)) (hY : mass k Y ≤ M)
      (hMarked : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R k • x) ∂(Y 1 l).variation) < ⊤)
      (m : Fin 2) (l : (nativePositionTrackLabels base k).1 m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R k • x) ∂(Y m l).variation) < ⊤ := by
    refine Fin.cases (motive := fun m => ∀ l : (nativePositionTrackLabels base k).1 m,
      (∫⁻ x, referencePlanar_steinerWeight κ (R k • x) ∂(Y m l).variation) < ⊤) ?_ ?_ m l
    · apply nativePositionPlane_integral_lt_top_of_mass (labels k) κ ρ (R k) hρ (hR k) 0 Y
      rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
      exact hY.trans_lt hM
    · intro m
      have hm : m = 0 := Fin.eq_zero m
      subst m
      exact hMarked
  have hθ' (t : ℝ) (ht : t ≤ θ) : ENNReal.ofReal t ≤ ENNReal.ofReal θ :=
    ENNReal.ofReal_le_ofReal ht
  have hΓ' : 16 * Real.sqrt Γ₁ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γ₁ Γ₂)) (by norm_num)).trans hρΓ
  have hTrim : ENNReal.ofReal (512*Γ₁/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hu
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Γ₁ Γ₂)
        (by norm_num)) (sq_nonneg ρ)) (nativePositionPlaneTrimConstant_nonneg κ)
  have hRate : mass j (U j - V j) ≤ B * ENNReal.ofReal (decay (3/4))^(j-1) := by
    cases j with
    | zero => simpa using hB₀
    | succ k =>
      exact hDecay κ hκ (hcap.trans (min_le_left ..)) ρ hρ hΓ' hTrim M hM
        ((mul_le_mul' (hθ' θ₁ (le_max_left ..)) le_rfl).trans hSmall)
        ((mul_le_mul' (mul_le_mul' le_rfl (hθ' θ₁ (le_max_left ..))) le_rfl).trans hc)
        i g w base seed pure J hBase hz hDiv hMass hU₁ hV₁ B hB₁ k ((Nat.le_succ _).trans hj)
  have hFinite (Y : NativePositionWords (labels j))
      (hY : ∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(Y m l).variation) < ⊤)
      (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) : IsFiniteMeasure (Y m l).variation := by
    let _ : Nonempty (Fin ((labels j).degree m l) ⊕ Fin m.val) :=
      ⟨.inl ⟨0, (labels j).positive m l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R j • x)).trans_lt (hY m l)
  let : ∀ m l, IsFiniteMeasure (U j m l).variation := hFinite (U j) (hWeighted j (U j) (le_self_add.trans (hMass j hj)) (hU₁ j hj))
  let : ∀ m l, IsFiniteMeasure (V j m l).variation := hFinite (V j) (hWeighted j (V j) (le_add_self.trans (hMass j hj)) (hV₁ j hj))
  have hReserve := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γ₁ Γ₂))
    (by norm_num : (0 : ℝ) ≤ 16)).trans hρΓ
  have hReserve' : Real.sqrt Γ₂ ≤ ρ/4 := by linarith [Real.sqrt_nonneg Γ₂]
  have hGram : Γ₂ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ₂)]
    gcongr
  have hActivity : ENNReal.ofReal θ₂ * (mass j (U j) + mass j (V j)) ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) (hMass j hj)).trans hSmall
  exact (hRead i g j (hz j hj) κ hκ (hcap.trans (min_le_right ..)) (labels j) (hDirs j)
      (U j) (V j) (ρ/2) ρ (half_pos hρ) hρ (by linarith [Real.sqrt_nonneg Γ₂])
      (by linarith) hGram hActivity).trans (mul_le_mul' le_rfl hRate)

end TiltedIsing.Impl.Reference.Packet7R1
