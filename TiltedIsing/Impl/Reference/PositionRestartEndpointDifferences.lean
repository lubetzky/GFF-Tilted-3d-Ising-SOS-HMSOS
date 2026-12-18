-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticEndpointReadout
public import TiltedIsing.Impl.Reference.PositionQuarticEndpointReadout
public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
import TiltedIsing.Impl.Reference.PositionQuarticEndpointSeed
import TiltedIsing.Impl.Reference.PositionPlaneMarkedFinite
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.PositionPlaneCarrySeries
import Mathlib.Tactic

/-! # Signed endpoint differences on a finite guarded restart prefix -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A fixed ceiling for the two incoming tracks controls the contraction.
The coefficient of the endpoint error uses the seed size, so it can be
chosen before the running quartic budget. -/
theorem selectedPositionRestartEndpointDifferences_of_seedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
    ENNReal.ofReal (512*Γ/ρ^2*nativePositionPlaneTrimConstant κ) ≤ 1/25 →
    ∀ A ≥ (0 : ℝ), ∃ F ≥ (0 : ℝ),
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (J : ℕ)
      (seed pure : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (M : ℝ≥0∞),
    let D := packet7C3SelectedChart P i
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels j := (nativePositionTrackLabels base j).2
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let U := nativePositionPlaneTrack base D g 1 0 seed
    let V := nativePositionPlaneTrack base D g 1 0 pure
    let mass j (Y : NativePositionWords (labels j)) :=
      nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j) ((labels j).directions 0) (Y 0)
    let K (Y : NativePositionWords (labels J)) := nativePositionKineticContactSeriesP (labels J) D g J Y
    let Q (Y : NativePositionWords (labels J)) :=
      nativePositionShellTaylorContacts (labels J) (nativePositionShellGeometryP D g J)
        nativePositionTrimGeometryP (nativeDivisor D g J) 1 Y 0 (.inr nativePositionLocalQuarticColors)
    M < ⊤ → ENNReal.ofReal θ*M ≤ 1/2 →
    320*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ*M ≤ 1/25 →
    ENNReal.ofReal A * ‖g‖ₑ ≤ M →
    (∀ j ≤ J+1, ‖nativeStepRatio D g j‖ ≤ 1/201) →
    (∀ j ≤ J, mass j (U j) + mass j (V j) ≤ M) →
    mass 0 (U 0) + mass 0 (V 0) ≤ ENNReal.ofReal A * ‖g‖ₑ →
    ‖K (U J) - K (V J)‖ ≤ F * ‖g‖ * decay (3/4)^J ∧
      ‖Q (U J) - Q (V J)‖ ≤ F * ‖g‖ * decay (3/4)^J ∧
      K (V J) = nativePositionShellTaylorContacts (labels J) (nativePositionShellGeometryP D g J)
        nativePositionTrimGeometryP (nativeDivisor D g J) 1 (V J) 0 (nativePositionKineticLabel true 1) := by
  obtain ⟨θs,Γs,κs,hθs,hΓs,hκs,hSeed⟩ := selectedPositionPlaneTrack_firstDifferenceMass_le_of_seedMass P
  obtain ⟨θm,Γm,κm,hθm,hΓm,hκm,hMarked⟩ := selectedPositionPlaneTrack_markedMass_lt_top_of_prefixActivity P
  obtain ⟨θk,Γk,Nk,κk,hθk,hΓk,hNk,hκk,hKinetic⟩ :=
    selectedPositionPlaneTrack_kineticSeries_difference_le_of_prefixGuards P
  obtain ⟨θq,Γq,Nq,κq,hθq,hΓq,hNq,hκq,hQuartic⟩ :=
    selectedPositionPlaneTrack_quarticContact_difference_le_of_prefixGuards P
  obtain ⟨θr,Γr,κr,hθr,hΓr,hκr,hSeries⟩ :=
    selectedPositionPlaneKineticSeries_eq_shellTaylorContacts_of_activity P
  let θ := θs+θm+θk+θq+θr
  let Γ := Γs+Γm+Γk+Γq+Γr
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hΓ : 1 ≤ Γ := by dsimp [Γ]; linarith
  refine ⟨θ,Γ,min κs (min κm (min κk (min κq κr))),hθ,hΓ,lt_min hκs (lt_min hκm (lt_min hκk (lt_min hκq hκr))),?_⟩
  intro κ ρ hκ hκcap hρ hρΓ hTrim A hA
  have hReserve (γ : ℝ) (hγ : γ ≤ Γ) : 16 * Real.sqrt γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) (by norm_num)).trans hρΓ
  have hTrim' (γ : ℝ) (hγ : γ ≤ Γ) :
      ENNReal.ofReal (512*γ/ρ^2*nativePositionPlaneTrimConstant κ) ≤ 1/25 :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγ (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ))).trans hTrim
  obtain ⟨C,hC,hFirst⟩ := hSeed κ hκ (hκcap.trans (by simp)) ρ hρ (hReserve Γs (by dsimp [Γ]; linarith))
  let k₀ : ℝ := 72*((ρ/2)^2)⁻¹*(Nk+20)
  let q₀ : ℝ := 24*((ρ/2)^4)⁻¹*(Nq+20)
  let B := max 1 C * A
  let σ := decay (3/4)
  have hσ : 0 < σ := decay_pos _
  have hσ₁ : σ ≤ 1 := (decay_lt_one (by norm_num)).le
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans (le_max_left ..)) hA
  have hk₀ : 0 ≤ k₀ := by dsimp [k₀]; positivity
  have hq₀ : 0 ≤ q₀ := by dsimp [q₀]; positivity
  refine ⟨max k₀ q₀ * B / σ, by positivity, ?_⟩
  intro i g J seed pure M D base labels R U V mass K Q hM hSmall hTrimSmall hSeedSmall hz hMass hSeedMass
  have hCost (t : ℝ) (ht : t ≤ θ) : ENNReal.ofReal t * M ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl).trans hSmall
  have hCostTrim (t : ℝ) (ht : t ≤ θ) :
      320*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal t*M ≤ 1/25 :=
    (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ht)) le_rfl).trans hTrimSmall
  have hDirs : ∀ m l k, (base.2.directions m l k).length ≤ 2 := fun _ _ _ => Nat.zero_le _
  have hzIn j (hj : j ≤ J) : ‖nativeStepRatio D g j‖ ≤ 1/2 :=
    (hz j (hj.trans (Nat.le_succ _))).trans (by norm_num)
  have hInv (j : ℕ) (hj : j ≤ J) : ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 201/200 :=
    nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) (hz (j+1) (Nat.succ_le_succ hj))
  have hMarkedFinite (v : NativePositionWords base.2)
      (hV : ∀ j ≤ J, mass j (nativePositionPlaneTrack base D g 1 0 v j) ≤ M)
      (j : ℕ) (hj : j ≤ J) (l : (nativePositionTrackLabels base j).1 1) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R j • x)
        ∂(nativePositionPlaneTrack base D g 1 0 v j 1 l).variation) < ⊤ := by
    have hSeed : nativeJetPlaneFamilyMass (base.2.degree 1) κ ρ 1 1 (base.2.directions 1) (v 1) < ⊤ := by
      change (∑' l : PEmpty, _) < ⊤
      simp
    have hθm' : θm ≤ θ := by dsimp [θ]; linarith
    apply nativePositionPlane_integral_lt_top_of_mass (labels j) κ ρ (R j) hρ (by dsimp [R]; positivity)
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact hMarked κ hκ (hκcap.trans (by simp)) ρ hρ (hReserve Γm (by dsimp [Γ]; linarith))
      i g 1 base v hDirs j (fun k hk => hz k ((Nat.le_of_lt hk).trans (hj.trans (Nat.le_succ J))))
      (fun k hk => ⟨(hV k ((Nat.le_of_lt hk).trans hj)).trans_lt hM,
        (mul_le_mul' le_rfl (hV k ((Nat.le_of_lt hk).trans hj))).trans (hCost _ hθm')⟩)
      (by simpa only [nativePositionPlaneTrack, nativePositionTrackLabels, R, pow_zero, inv_one] using hSeed)
  have hU := hMarkedFinite seed fun j hj => le_self_add.trans (hMass j hj)
  have hV := hMarkedFinite pure fun j hj => le_add_self.trans (hMass j hj)
  have hB_eq : ENNReal.ofReal B = ENNReal.ofReal (max 1 C) * ENNReal.ofReal A :=
    ENNReal.ofReal_mul (zero_le_one.trans (le_max_left ..))
  have hB₀ : mass 0 (U 0 - V 0) ≤ ENNReal.ofReal B * ‖g‖ₑ := by
    refine le_trans ?_ (hSeedMass.trans ?_)
    · unfold mass nativeJetPlaneFamilyMass
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun l => by
        rw [← mul_add, ← lintegral_add_measure]
        exact mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
    · rw [hB_eq, mul_assoc]
      exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (le_max_left 1 C))
  have hB₁ : mass 1 (U 1 - V 1) ≤ ENNReal.ofReal B * ‖g‖ₑ := by
    have hDiv : ‖((packet7C3NativeOrdinaryHistory D g).normalization 0)⁻¹‖ ≤ 17/16 := by
      rw [packet7C3NativeOrdinaryHistory_normalization_eq]
      exact (hInv 0 (Nat.zero_le _)).trans (by norm_num)
    have h := hFirst i g 1 base seed pure (ENNReal.ofReal A * ‖g‖ₑ) hDirs
      (hzIn 0 (Nat.zero_le _)) hDiv (hSeedSmall.trans_lt hM)
      ((mul_le_mul' le_rfl hSeedSmall).trans (hCost θs (by dsimp [θ]; linarith)))
      (by simpa only [mass, U, V, nativePositionPlaneTrack, nativePositionTrackLabels, labels, R, pow_zero, inv_one] using le_self_add.trans hSeedMass)
      (by simpa only [mass, U, V, nativePositionPlaneTrack, nativePositionTrackLabels, labels, R, pow_zero, inv_one] using le_add_self.trans hSeedMass)
    have hR : R 1 = 1/2 := by norm_num [R]
    dsimp only [mass]
    rw [hR]
    rw [hB_eq, mul_assoc]
    exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) le_rfl)
  have hθk' : θk ≤ θ := by dsimp [θ]; linarith
  have hθq' : θq ≤ θ := by dsimp [θ]; linarith
  have hK := hKinetic κ hκ (hκcap.trans (by simp)) ρ hρ (hReserve Γk (by dsimp [Γ]; linarith))
    (hTrim' Γk (by dsimp [Γ]; linarith)) M hM (hCost _ hθk') (hCostTrim _ hθk')
    i g 1 base seed pure J hDirs hzIn hInv hMass hU hV _ hB₀ hB₁ J le_rfl
  have hQ := hQuartic κ hκ (hκcap.trans (by simp)) ρ hρ (hReserve Γq (by dsimp [Γ]; linarith))
    (hTrim' Γq (by dsimp [Γ]; linarith)) M hM (hCost _ hθq') (hCostTrim _ hθq')
    i g 1 base seed pure J hDirs hzIn hInv hMass hU hV _ hB₀ hB₁ J le_rfl
  have hConvert {X : ℂ} {p : ℝ} (hp : 0 ≤ p) (hpm : p ≤ max k₀ q₀)
      (hX : ‖X‖ₑ ≤ ENNReal.ofReal p * ((ENNReal.ofReal B * ‖g‖ₑ) * ENNReal.ofReal σ^(J-1))) :
      ‖X‖ ≤ max k₀ q₀ * B / σ * ‖g‖ * σ^J := by
    rw [← ofReal_norm X, ← ofReal_norm g, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_pow hσ.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp] at hX
    have h₁ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hX
    refine h₁.trans ((mul_le_mul_of_nonneg_right hpm (by positivity)).trans ?_)
    cases J with
    | zero =>
      simp only [Nat.zero_sub, pow_zero, mul_one]
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
      nlinarith [mul_le_mul_of_nonneg_left hσ₁ (show 0 ≤ max k₀ q₀ * (B * ‖g‖) by positivity)]
    | succ j =>
      rw [Nat.add_sub_cancel, pow_succ]
      apply le_of_eq
      field_simp [hσ.ne']
  refine ⟨hConvert hk₀ (le_max_left ..) ?_, hConvert hq₀ (le_max_right ..) ?_, ?_⟩
  · convert hK using 1
    dsimp [k₀]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72),
      ENNReal.ofReal_add hNk (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  · convert hQ using 1
    dsimp [q₀]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24),
      ENNReal.ofReal_add hNq (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

  · have hr : 0 < R J := by dsimp [R]; positivity
    have hslots (m : Fin 2) (l : (nativePositionTrackLabels base J).1 m) :
        Nonempty (Fin ((labels J).degree m l) ⊕ Fin m.val) :=
      ⟨.inl ⟨0, (labels J).positive m l⟩⟩
    have hV₀ : mass J (V J) ≤ M := le_add_self.trans (hMass J le_rfl)
    let (m) (l) : IsFiniteMeasure (V J m l).variation := by
      refine Fin.cases (motive := fun m => ∀ l, IsFiniteMeasure (V J m l).variation) ?_ ?_ m l
      · intro l
        have hIntegral := nativePositionPlane_integral_lt_top_of_mass (labels J) κ ρ (R J) hρ hr 0 (V J)
          (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hV₀.trans_lt hM) l
        let := hslots 0 l
        constructor
        rw [← lintegral_one]
        exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R J • x)).trans_lt hIntegral
      · intro n l
        have hn : n = 0 := Fin.eq_zero n
        subst n
        let := hslots 1 l
        constructor
        rw [← lintegral_one]
        exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R J • x)).trans_lt
          (hV J le_rfl l)
    have hρr := hReserve Γr (by dsimp [Γ]; linarith)
    have hgram : Γr ≤ (ρ/4)^2 := by
      rw [← Real.sq_sqrt (zero_le_one.trans hΓr)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
    exact hSeries i g J (hzIn J le_rfl) κ hκ (hκcap.trans (by simp))
      (labels J) (nativePositionTrackLabels_directions_length_le_two base hDirs J)
      hslots (V J) (ρ/2) ρ (half_pos hρ) hρ (by linarith) (by linarith) hgram
      (hV₀.trans_lt hM).ne ((mul_le_mul' le_rfl hV₀).trans (hCost _ (by dsimp [θ]; linarith)))

end TiltedIsing.Impl.Reference.Packet7R1
