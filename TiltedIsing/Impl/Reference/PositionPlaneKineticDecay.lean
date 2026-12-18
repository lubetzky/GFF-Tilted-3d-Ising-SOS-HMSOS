-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneKineticDifference
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryDifferenceStep
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # Signed kinetic readout of a prepared endpoint difference -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem planeLabelMass_sub_le {f m : ℕ} (κ ρ R : ℝ)
    (dirs : Fin f → List (Fin 2)) (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativePositionPlaneLabelMass κ ρ R dirs (U - V) ≤
      nativePositionPlaneLabelMass κ ρ R dirs U + nativePositionPlaneLabelMass κ ρ R dirs V := by
  unfold nativePositionPlaneLabelMass
  rw [← mul_add, ← lintegral_add_measure]
  exact mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)

/-- The kinetic difference of two ordinary plane tracks on a common history
decays at the three-quarter rate. The size bound pays for the UV readout
and the first prepared output, where relevant input labels can differ.
Beyond the first output the prescribed relevant labels agree. -/
theorem selectedPositionPlaneTrack_kineticDifference_le_of_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
    ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 →
    ∀ M : ℝ≥0∞, M < ⊤ → ENNReal.ofReal θ * M ≤ 1/2 →
    320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * M ≤ 1/25 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed other : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let U := nativePositionPlaneTrack base D g w 0 seed
      let V := nativePositionPlaneTrack base D g w 0 other
      let mass (j : ℕ) (Y : NativePositionWords (labels j)) :=
        nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
          ((labels j).directions 0) (Y 0)
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j, ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 201/200) →
      (∀ j, mass j (U j) + mass j (V j) ≤ M) →
      (∀ j l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(U j 1 l).variation) < ⊤) →
      (∀ j l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(V j 1 l).variation) < ⊤) →
      ∀ j, ‖nativePositionKineticContactSeriesP (labels j) D g j (U j) -
             nativePositionKineticContactSeriesP (labels j) D g j (V j)‖ₑ ≤
        (72 * ENNReal.ofReal (((ρ/2)^2)⁻¹) * (ENNReal.ofReal N + 20)) *
          (M * ENNReal.ofReal (decay (3/4)) ^ (j-1)) := by
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, hStep⟩ :=
    selectedPositionPlaneOrdinaryShell_differenceMass_le.{0} P
  obtain ⟨θ₂, Γ₂, N, κ₂, hθ₂, hΓ₂, hN, hκ₂, hRead⟩ :=
    selectedPositionPlaneKineticContactSeries_difference_le P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  refine ⟨θ, Γ, N, min κ₁ κ₂, hθ₁.trans_le (le_max_left ..), hΓ₁.trans (le_max_left ..),
    hN, lt_min hκ₁ hκ₂, ?_⟩
  intro κ hκ hcap ρ hρ hρΓ hu M hM hSmall hc i g w base seed other D labels R U V mass
    hBase hz hDiv hMass hU₁ hV₁ j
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
  have hUW (k : ℕ) := hWeighted k (U k) (le_self_add.trans (hMass k)) (hU₁ k)
  have hVW (k : ℕ) := hWeighted k (V k) (le_add_self.trans (hMass k)) (hV₁ k)
  let Δ (k : ℕ) := mass k (U k - V k)
  have hTriangle (k : ℕ) : Δ k ≤ M := by
    apply le_trans _ (hMass k)
    simp only [Δ, mass, nativeJetPlaneFamilyMass, ← ENNReal.tsum_add, Pi.sub_apply]
    exact ENNReal.tsum_le_tsum fun l =>
      planeLabelMass_sub_le κ ρ (R k) ((labels k).directions 0 l) (U k 0 l) (V k 0 l)
  have hDecay (k : ℕ) : Δ (k+1) ≤ M * ENNReal.ofReal (decay (3/4)) ^ k := by
    induction k with
    | zero => simpa using hTriangle 1
    | succ k ih =>
      let t := k+1
      let E := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R t) ((labels t).directions 0 l) (U t 0 l))
        (nativePositionPlaneLabelMass κ ρ (R t) ((labels t).directions 0 l) (V t 0 l))
      have hE : E ≤ M := by
        apply le_trans _ (hMass t)
        simp only [E, mass, nativeJetPlaneFamilyMass, ← ENNReal.tsum_add]
        exact ENNReal.tsum_le_tsum fun _ => max_le le_self_add le_add_self
      have hθE : ENNReal.ofReal θ₁ * E ≤ ENNReal.ofReal θ * M :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left ..)) hE
      have hRelevant (l : (nativePositionTrackLabels base (k+1)).1 0)
          (hl : ¬ NativePositionIrrelevantLabel (labels (k+1)) 0 l) :
          U (k+1) 0 l = V (k+1) 0 l := by
        simp only [U, V, nativePositionPlaneTrack, zero_add]
        exact nativePositionShellRowsP_eq_on_relevant (labels k) nativePositionLocalWordLabels
          D g k (U k) (V k) (nativePositionPrescribedContacts D g w (k+1)) 0 l hl
      have hShell := hStep i g t (hz t) (hDiv t) κ hκ (hcap.trans (min_le_left ..)) ρ hρ
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γ₁ Γ₂)) (by norm_num)).trans hρΓ)
        (labels t) nativePositionLocalWordLabels (U t) (V t)
        (nativePositionPrescribedContacts D g w (t+1)) (hDirs t) (hUW t) (hVW t)
        hRelevant (hθE.trans hSmall)
      have hu' : ENNReal.ofReal (512*Γ₁/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 :=
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left Γ₁ Γ₂) (by norm_num)) (sq_nonneg ρ))
          (nativePositionPlaneTrimConstant_nonneg κ))).trans hu
      have hc' : 320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
          ENNReal.ofReal θ₁ * E ≤ 1/25 := by
        rw [mul_assoc (320 * _)] at hc ⊢
        exact (mul_le_mul' le_rfl hθE).trans hc
      have hRate : (51/100 : ℝ≥0∞) + 1/25 + 1/25 ≤ ENNReal.ofReal (decay (3/4)) := by
        calc
          _ = 51/100 + 2/25 := by rw [add_assoc, ← two_mul]; simp [div_eq_mul_inv]
          _ = ENNReal.ofReal ((51/100 : ℝ) + 2/25) := by
            rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
              ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100),
              ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 25)]
            norm_num
          _ ≤ _ := ENNReal.ofReal_le_ofReal smallDisc_carry_add_margin_le_decay
      have hR' : R (t+1) = R t/2 := by simp [R, pow_succ, div_eq_mul_inv, mul_comm]
      have hContract : Δ (t+1) ≤ ENNReal.ofReal (decay (3/4)) * Δ t := by
        have hbound := hShell.trans (mul_le_mul'
          ((add_le_add (add_le_add le_rfl hu') hc').trans hRate) le_rfl)
        simp only [Δ, mass, hR', labels, U, V, nativePositionPlaneTrack,
          nativePositionTrackLabels, zero_add] at hbound ⊢
        simp only [D, R, nativeJetPlaneFamilyMass, Pi.sub_apply] at hbound ⊢
        exact hbound
      exact hContract.trans ((mul_le_mul' le_rfl ih).trans_eq (by rw [pow_succ]; ac_rfl))
  have hΔ : Δ j ≤ M * ENNReal.ofReal (decay (3/4)) ^ (j-1) := by
    cases j with
    | zero => simpa using hTriangle 0
    | succ k => simpa using hDecay k
  have hFinite (Y : NativePositionWords (labels j))
      (hY : ∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(Y m l).variation) < ⊤)
      (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) : IsFiniteMeasure (Y m l).variation := by
    let _ : Nonempty (Fin ((labels j).degree m l) ⊕ Fin m.val) :=
      ⟨.inl ⟨0, (labels j).positive m l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R j • x)).trans_lt (hY m l)
  let : ∀ m l, IsFiniteMeasure (U j m l).variation := hFinite (U j) (hUW j)
  let : ∀ m l, IsFiniteMeasure (V j m l).variation := hFinite (V j) (hVW j)
  have hReserve := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γ₁ Γ₂))
    (by norm_num : (0 : ℝ) ≤ 16)).trans hρΓ
  have hReserve' : Real.sqrt Γ₂ ≤ ρ/4 := by linarith [Real.sqrt_nonneg Γ₂]
  have hGram : Γ₂ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ₂)]
    gcongr
  have hActivity : ENNReal.ofReal θ₂ * (mass j (U j) + mass j (V j)) ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) (hMass j)).trans hSmall
  exact (hRead i g j (hz j) κ hκ (hcap.trans (min_le_right ..)) (labels j) (hDirs j)
      (U j) (V j) (ρ/2) ρ (half_pos hρ) hρ (by linarith [Real.sqrt_nonneg Γ₂])
      (by linarith) hGram hActivity).trans (mul_le_mul' le_rfl hΔ)

end TiltedIsing.Impl.Reference.Packet7R1
