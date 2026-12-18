-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredTrack
public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredSeed
public import TiltedIsing.Impl.Reference.SelectedColumnOrdinaryPrefix
import TiltedIsing.Impl.RG.RouteBReferenceNativeReceivingSymmetry
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows

/-! # The calibrated native marked progression on a single ordinary selection -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite-period word comparison at a fixed depth of the
concrete marked plane track. The read uses the actual native insertion. -/
@[expose] def routeB_nativeRestoredTrackAt
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (κ ρ : ℝ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (j : ℕ) : Prop :=
  let L := (routeB_nativeRestoredTrackLabels D w j).2
  let P := routeB_nativeRestoredPlaneTrack D g w V j 1
  let R := ((2 : ℝ)^j)⁻¹
  let c := packet7InitialRadius D
  let T (L : ℝ) := c/2*L
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  ∃ u : ℝ → ∀ l, VectorMeasure ((Fin (L.degree 1 l) ⊕ Fin (1 : Fin 2).val) → ℝ × ℝ) ℂ,
    (∀ l k, (L.directions 1 l k).length ≤ 2) ∧
    nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) P < ⊤ ∧
    Tendsto (fun t => nativeJetFamilyMassAt (L.degree 1) (T t) κ ρ R R
      (L.directions 1) (u t - P)) atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∀ ht : 0 < t,
      let Q := nativeReceivingLowModeProjection c t j
      haveI : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) ht⟩
      (j = 0 ∨ ∀ l, ¬ NativePositionIrrelevantLabel L 1 l →
        ∃ z, u t l = VectorMeasure.dirac 0 z) ∧
      ∀ read : Alg (irDim c t) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c t (T t) a
          (L.colors 1 l) (L.directions 1 l) (u t l)))
          (read (Q (nativeCalibratedInsertion D g w t j)))

private theorem hasSum_read_of_nativeCoordinates {ι : Type*} {d : ℕ}
    (U : ι → Alg d) (V : Alg d) (read : Alg d →ₗ[ℂ] ℂ)
    (h : ∀ v, HasSum (fun l => (basis _).coord v (U l)) ((basis _).coord v V)) :
    HasSum (fun l => read (U l)) (read V) := by
  classical
  have hRead (Z : Alg d) : read Z = ∑ v, (basis d).coord v Z * read (basis d v) := by
    conv_lhs => rw [← (basis d).sum_repr Z]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [hRead V]
  exact (hasSum_sum (s := Finset.univ) fun v _ => (h v).mul_right _).congr_fun
    (fun l => hRead (U l))

private theorem nativeReceivingLowModeProjection_idempotent_at (c t : ℝ) (j : ℕ)
    (Z : Alg (irDim c t)) :
    nativeReceivingLowModeProjection c t j (nativeReceivingLowModeProjection c t j Z) =
      nativeReceivingLowModeProjection c t j Z := by
  simp only [nativeReceivingLowModeProjection_eq]
  apply torus_apply_idempotent
  intro k
  split_ifs <;> norm_num

/-- The selected UV rows initialize the restored track on its
literal calibrated seed. -/
theorem routeB_nativeRestoredTrackAt_zero_of_uv
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ (w : ℤˣ) (κ : ℝ), κ ≤ κ₀ →
      ∀ V, routeB_nativeRestoredTrackAt (packet7C3SelectedChart P i) g w κ ρ V 0 := by
  obtain ⟨κ₁, d₁, hκ₁, hd₁, hBase⟩ := selectedNativeW4ActualMarkedSeed_of_uv P ρ hρ
  obtain ⟨κ₂, d₂, hκ₂, hd₂, hMass⟩ := routeB_selectedMarkedUVSeed_mass_lt_top P ρ hρ
  refine ⟨min κ₁ κ₂, min d₁ d₂, lt_min hκ₁ hκ₂, lt_min hd₁ hd₂, ?_⟩
  intro i g hg w κ hκ V
  let D := packet7C3SelectedChart P i
  let L := markedUVPositionLabels D w
  let c := packet7InitialRadius D
  let T (t : ℝ) := c/2*t
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  obtain ⟨μ, hCmp, hRows⟩ := hBase i g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_left ..))) w
  let u (t : ℝ) := nativeW4ActualMarkedSeed D g w (μ t)
  let p := selectedMarkedUVPositionSeed D g w 1
  refine ⟨u, fun _ _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · simpa only [routeB_nativeRestoredTrackLabels, routeB_nativeRestoredPlaneTrack, pow_zero, inv_one] using
      hMass i g (hg.le.trans (min_le_right ..)) w κ (hκ.trans (min_le_right ..))
  · have hMono t := nativeJetFamilyMassAt_mono_spatial (L.degree 1)
      (fun l => ⟨.inl ⟨0, L.positive 1 l⟩⟩) (T t) (hκ.trans (min_le_left ..))
      ρ 1 1 (L.directions 1) (u t - p)
    simp only [pow_zero, inv_one]
    change Tendsto (fun t => nativeJetFamilyMassAt (L.degree 1) (T t) κ ρ 1 1
      (L.directions 1) (u t - p)) atTop (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmp (fun _ => bot_le) hMono
  · refine hRows.mono fun t ht hp => ?_
    let : Fact (0 < T t) := ⟨mul_pos (packet7InitialRadius_half_pos D) hp⟩
    obtain ⟨_, _, hCoord⟩ := ht hp
    refine ⟨Or.inl rfl, fun read hMask => ?_⟩
    rw [hMask]
    exact hasSum_read_of_nativeCoordinates _ _ read hCoord

end TiltedIsing.Impl.Reference.Packet7R1
