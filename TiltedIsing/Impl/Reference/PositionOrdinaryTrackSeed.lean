-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
public import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

/-! # The prepared UV ordinary seed on the recursive position labels -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Ordinary depth-zero labels for a column run. The marked sector starts
empty here and is supplied separately for the particular column. -/
@[expose] def nativePositionOrdinaryTrackSeedLabels :
    Σ I : Fin 2 → Type, NativePositionWordLabels I := by
  let I : Fin 2 → Type := Fin.cases (motive := fun _ => Type)
    NativeCenteredZeroIndex (fun _ => PEmpty)
  let degree : ∀ m, I m → ℕ := Fin.cases (motive := fun m => I m → ℕ)
    nativeCenteredZeroDegree (fun _ e => PEmpty.elim e)
  refine ⟨I, degree, ?_, fun _ _ _ => [], ?_, ?_⟩
  · exact Fin.cases (motive := fun m => (i : I m) → Fin (degree m i) → Bool × Bool)
      nativeCenteredZeroColors (fun _ e => PEmpty.elim e)
  · refine Fin.cases (motive := fun m => ∀ i, Even (degree m i)) ?_ (fun _ e => PEmpty.elim e)
    intro l
    cases l with
    | inl p => exact p.1.property.2
    | inr _ => exact even_two
  · refine Fin.cases (motive := fun m => ∀ i, 0 < degree m i) ?_ (fun _ e => PEmpty.elim e)
    intro l
    cases l with
    | inl p => exact zero_lt_two.trans_le p.1.property.1
    | inr _ => exact zero_lt_two

/-- The prepared ordinary seed gives the initial receiving rows, finite
mass and comparison at a common spatial weight on the recursive labels. -/
theorem selectedPositionOrdinaryTrackSeed_of_uv
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      let base := nativePositionOrdinaryTrackSeedLabels
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c / 2 * L
      ∃ (U : ℝ → NativePositionWords base.2) (V : NativePositionWords base.2),
        Packet7R1LatticeReceivingRows D id (nativePositionTorusTrackRow base D)
          (fun j L m => if m = 0 then nativePositionTorusTrackTarget D g 1 0 j L 0 else 0) 0 U ∧
        (∀ᶠ L : ℝ in atTop,
          nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0) (U L 0) ≤
            ENNReal.ofReal (C * ‖g‖)) ∧
        (nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (V 0) ≤
            ENNReal.ofReal (C * ‖g‖)) ∧
        Tendsto (fun L : ℝ => nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1
          (base.2.directions 0) (U L 0 - V 0)) atTop (𝓝 0) := by
  obtain ⟨d,C,K,_,hd,hC,hK,hs⟩ := selectedPositionOrdinaryZeroSeed_maskedReads_and_mass P ρ hρ
  refine ⟨d,C,K/2,hd,hC,half_pos hK,?_⟩
  intro i g hg κ hκ hκK base D c T
  obtain ⟨_,_,_,_,u,v,_,_,_,hcompare,hread,hmass,hplane⟩ := hs i g hg
  let U (L : ℝ) : NativePositionWords base.2 := Fin.cases (u L) (fun _ e => PEmpty.elim e)
  let V : NativePositionWords base.2 := Fin.cases v (fun _ e => PEmpty.elim e)
  have ht : 0 < c / 2 := (packet7C3_selectedTopCarrier D).1
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L := by
    filter_upwards [eventually_ge_atTop (1 / (c / 2))] with L hL
    exact (div_le_iff₀ ht).mp hL |>.trans_eq (mul_comm _ _)
  have hweight (l : NativeCenteredZeroIndex) {L : ℝ} [Fact (0 < T L)] {a a' : ℝ} (ha : a ≤ a')
      (x : (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_torusSteinerWeight (T L) a x ≤ referenceUV_torusSteinerWeight (T L) a' x := by
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
    apply ENNReal.ofReal_le_ofReal
    gcongr
    have hl : 0 < nativeCenteredZeroDegree l := base.2.positive 0 l
    have : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) := ⟨.inl ⟨0, hl⟩⟩
    exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
  refine ⟨U,V,?_,?_,?_,?_⟩
  · filter_upwards [hSide] with L hL hT m read hmask
    refine Fin.cases (motive := fun m => HasSum
      (fun l => read (nativePositionTorusTrackRow base D 0 L hT m (U L) l)) (read (nativeReceivingLowModeProjection c L
      (id 0) (if m = 0 then nativePositionTorusTrackTarget D g 1 0 0 L 0 else 0)))) ?_ ?_ m
    · have hpos : 0 < L := (mul_pos_iff_of_pos_left ht).mp hT
      rw [ite_eq_left rfl, hmask]
      exact hread L hpos hL read hmask
    · intro k
      have hk : Fin.succ k ≠ (0 : Fin 2) := Fin.succ_ne_zero k
      simp only [ite_eq_right hk, map_zero]
      change HasSum (fun l : PEmpty => _) 0
      exact hasSum_empty (β := PEmpty)
  · filter_upwards [hSide] with L hL
    have hT : 0 < T L := zero_lt_one.trans_le hL
    let : Fact (0 < T L) := ⟨hT⟩
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hT, nativeJetFamilyMass, nativeJetMass,
      Real.sqrt_one, one_pow, mul_one, one_pow, div_one, one_smul]
    exact (ENNReal.tsum_le_tsum fun l =>
      mul_le_mul' le_rfl (lintegral_mono (hweight l (hκK.trans (by linarith))))).trans (hmass L hL)
  · simp only [nativeJetPlaneFamilyMass, Real.sqrt_one, one_pow, mul_one, one_pow, div_one, one_smul]
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans hplane
    have : Nonempty (Fin (base.2.degree 0 l) ⊕ Fin (0 : Fin 2).val) :=
      ⟨.inl ⟨0, base.2.positive 0 l⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        referencePlanar_steinerWeight_mono_parameter K κ (hκK.trans (by linarith)) x)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcompare
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hSide] with L hL
    have hT : 0 < T L := zero_lt_one.trans_le hL
    let : Fact (0 < T L) := ⟨hT⟩
    have hSide' : 1 ≤ packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L := hL
    simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hT, dite_eq_left hSide', nativeJetFamilyMass,
      nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_pow, div_one, one_smul]
    exact ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl (lintegral_mono (hweight l hκK))

end TiltedIsing.Impl.Reference.Packet7R1
