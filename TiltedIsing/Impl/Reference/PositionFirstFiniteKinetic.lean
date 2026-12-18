-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
public import TiltedIsing.Impl.Reference.PositionFiniteKineticRows
import Mathlib.Tactic

/-! # A common-disc kinetic bound after the first receiving shell -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual prepared UV words yield the depth-one kinetic bound and
depth-zero receiving vacuum with the period threshold before the coupling. -/
theorem selectedPositionOrdinaryFirstKinetic_bounded_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g : ℂ, ‖g‖ < d →
        ‖nativeKineticTestTwo c L
          (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L)‖ ≤ M ∧
        nativeReceivingVacuum D g L 0 ≠ 0 := by
  obtain ⟨θ, Γ, κ₀, dk, hθ, hΓ, hκ₀, hdk, hK⟩ :=
    selectedPositionOrdinaryKineticTest_le_of_finiteReceivingRows P
  let ρ := 20 * Real.sqrt Γ
  have hρ : 1 ≤ ρ := by
    have h := Real.sqrt_le_sqrt hΓ
    rw [Real.sqrt_one] at h
    dsimp [ρ]
    linarith
  obtain ⟨ds, C, κs, _, hds, hC, hκs, hSeed⟩ :=
    selectedPositionOrdinaryZeroSeed_maskedReads_and_mass P ρ hρ
  let κ := min κ₀ κs
  have hκ : 0 < κ := lt_min hκ₀ hκs
  let d := min ds (min dk (1/(2*θ*C)))
  have hd : 0 < d := lt_min hds (lt_min hdk (by positivity))
  refine ⟨d, hd, ?_⟩
  intro i D c Q
  obtain ⟨M, hM, L₀, hBound⟩ := hK i 0 κ ρ hκ (min_le_left ..) le_rfl
  refine ⟨M, hM, ?_⟩
  have hc : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (1/(c/2)), eventually_gt_atTop 0]
    with L hL₀ hLarge hL g hg
  have hSide : 1 ≤ c/2*L := ((div_le_iff₀ hc).mp hLarge).trans_eq (mul_comm _ _)
  let T := c/2*L
  have hT : 0 < T := zero_lt_one.trans_le hSide
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < ((2 : ℝ)^0)⁻¹*T) := ⟨by simpa only [pow_zero, inv_one, one_mul] using hT⟩
  let : Fact (0 < (((2 : ℝ)^0)⁻¹/2)*T) := ⟨by positivity⟩
  obtain ⟨hz, _, _, _, u, _, _, _, _, _, hReads, hMass, _⟩ := hSeed i g (hg.trans_le (min_le_left ..))
  let base := nativePositionOrdinaryTrackSeedLabels
  let U : NativePositionWords base.2 := Fin.cases (u L) (fun _ e => PEmpty.elim e)
  have hWeight (l : NativeCenteredZeroIndex) (x : (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_torusSteinerWeight T κ x ≤ referenceUV_torusSteinerWeight T κs x := by
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
    apply ENNReal.ofReal_le_ofReal
    gcongr
    · have hn : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) :=
        ⟨.inl ⟨0, base.2.positive 0 l⟩⟩
      exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
    · exact min_le_right _ _
  have hMass' : nativeJetFamilyMass (base.2.degree 0) T κ ρ ((2 : ℝ)^0)⁻¹ ((2 : ℝ)^0)⁻¹
      (base.2.directions 0) (U 0) ≤ ENNReal.ofReal (C*‖g‖) := by
    simp only [nativeJetFamilyMass, nativeJetMass, pow_zero, inv_one, Real.sqrt_one, one_pow,
      one_mul, mul_one, div_one, one_smul, Fin.val_zero, Nat.add_zero]
    exact (ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl (lintegral_mono (hWeight l))).trans
          (hMass L hSide)
  have hSmall : θ * (C*‖g‖) ≤ 1/2 := by
    have h := hg.le.trans ((min_le_right ..).trans (min_le_right ..))
    rw [le_div_iff₀ (by positivity : 0 < 2*θ*C)] at h
    linarith [show ‖g‖ * (2*θ*C) = 2*(θ*(C*‖g‖)) by ring]
  have hBudget : ENNReal.ofReal θ * nativeJetFamilyMass (base.2.degree 0) T κ ρ
      ((2 : ℝ)^0)⁻¹ ((2 : ℝ)^0)⁻¹ (base.2.directions 0) (U 0) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' le_rfl hMass').trans (by
    rw [← ENNReal.ofReal_mul hθ.le]
    exact (ENNReal.ofReal_le_ofReal hSmall).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num [one_div]))
  refine hBound g L hL₀ hL (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) hz
    base.2 U (fun _ _ _ => Nat.zero_le _) ?_ (fun k hk => (Nat.not_lt_zero k hk).elim) hBudget
  intro read hMask
  rw [hMask]
  exact hReads L hL hSide read hMask

end TiltedIsing.Impl.Reference.Packet7R1
