-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly

/-! # Canonical ordinary UV words with the spatial price chosen before the degree price -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The canonical ordinary UV input of the sampled bulk has its
native masked read and weighted comparison at the supplied prices. -/
theorem routeB_selectedCanonicalOrdinarySeed_on_fixedSpatialCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ ρ ≥ (1 : ℝ), ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (t : ℝ) := c/2*t
      let base := nativePositionOrdinaryTrackSeedLabels
      let L := base.2
      let V := selectedOrdinaryUVSeedWords P i g
      ∃ U : ℝ → NativePositionWords L,
        nativeJetPlaneFamilyMass (L.degree 0) κ ρ 1 1 (L.directions 0) (V 0) ≤
          ENNReal.ofReal (C * ‖g‖) ∧
        Tendsto (fun t => nativeJetFamilyMassAt (L.degree 0) (T t) κ ρ 1 1
          (L.directions 0) (U t 0 - V 0)) atTop (𝓝 0) ∧
        ∀ᶠ t in atTop, ∀ (ht : 0 < T t) (read : Alg (irDim c t) →ₗ[ℂ] ℂ),
          let Q := nativeReceivingLowModeProjection c t 0
          (∀ Z, read (Q Z) = read Z) →
          HasSum (fun l => read (nativePositionTorusTrackRow base D 0 t ht 0 (U t) l))
            (read (Q (nativePositionTorusTrackTarget D g 1 0 0 t 0))) := by
  obtain ⟨k, hk, hSeed⟩ := selectedPositionOrdinaryZeroSeed_maskedReads_and_mass_withCutoffLimits P
  refine ⟨k/2, half_pos hk, ?_⟩
  intro ρ hρ
  obtain ⟨d, C, _, hd, hC, hData⟩ := hSeed ρ hρ
  refine ⟨d, C, hd, hC, ?_⟩
  intro i g hg κ hκ hκ₀ D c T base L V
  obtain ⟨_, _, _, _, u, v, ⟨hV, _⟩, _, _, _, hCmp, hRead, _, hMass⟩ := hData i g hg
  change v = V 0 at hV
  subst v
  let U (t : ℝ) : NativePositionWords L := Fin.cases (u t) (fun _ e => PEmpty.elim e)
  have hSide : ∀ᶠ t in atTop, 1 ≤ T t :=
    (tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).eventually_ge_atTop 1
  let slots (l : base.1 0) : Nonempty (Fin (L.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, L.positive 0 l⟩⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · have hBound : nativeJetPlaneFamilyMass (L.degree 0) (k/2) ρ 1 1 (L.directions 0) (V 0) ≤
      ENNReal.ofReal (C * ‖g‖) := by
      apply le_trans ?_ hMass
      apply ENNReal.tsum_le_tsum
      intro l
      simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
      exact mul_le_mul' le_rfl (lintegral_mono fun p =>
        @referencePlanar_steinerWeight_mono_parameter _ inferInstance (slots l)
          _ _ (half_le_self hk.le) p)
    exact (nativeJetPlaneFamilyMass_mono_spatial _ slots hκ₀ ρ 1 1 (L.directions 0) (V 0)).trans hBound
  · have hBound : Tendsto (fun t => nativeJetFamilyMassAt (L.degree 0) (T t) (k/2) ρ 1 1
        (L.directions 0) (U t 0 - V 0)) atTop (𝓝 0) := by
      apply hCmp.congr'
      filter_upwards [hSide] with t ht
      have hT : 0 < (1 : ℝ) * T t := by simpa only [one_mul] using zero_lt_one.trans_le ht
      rw [dite_eq_left (show 1 ≤ packet7InitialRadius (packet7C3SelectedChart P i) / 2 * t from ht)]
      simp only [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass, nativeJetMass,
        Real.sqrt_one, one_pow, one_mul, mul_one, div_one, one_smul, Pi.sub_apply]
      rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound (fun _ => bot_le) ?_
    intro t
    exact nativeJetFamilyMassAt_mono_spatial (L.degree 0) slots (T t) hκ₀ ρ 1 1
      (L.directions 0) (U t 0 - V 0)
  · filter_upwards [hSide] with t ht
    intro hT read Q hMask
    have hpos : 0 < t := (mul_pos_iff_of_pos_left (packet7InitialRadius_half_pos D)).mp hT
    rw [hMask]
    exact hRead t hpos ht read hMask

end TiltedIsing.Impl.Reference.Packet7R1
