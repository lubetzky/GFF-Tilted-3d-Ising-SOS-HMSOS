-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointCutoff
public import TiltedIsing.Impl.RG.DensityTransferUVJointPositive
public import TiltedIsing.Impl.Reference.NativeUVRawLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Tactic

/-! # Fixed-period cutoff removal for the complex joint density modes -/

public section

open Filter Set Metric MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardSingletonMomentum_injective (P : GMT20Parameters) {L : ℝ} (hL : 0 < L) :
    Function.Injective (fun p => P.chart (packet7C3WardPeriodicMode L p)) := by
  intro p q he
  have hMode := congrArg P.chartInv he
  simp only [chartInv_chart] at hMode
  have hscale : 2 * Real.pi / L ≠ 0 := by positivity
  have h₁ := congrArg Prod.fst hMode
  have h₂ := congrArg Prod.snd hMode
  simp only [packet7C3WardPeriodicMode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  exact Prod.ext (Int.cast_injective (α := ℝ) (mul_left_cancel₀ hscale h₁))
    (Int.cast_injective (α := ℝ) (mul_left_cancel₀ hscale h₂))

private theorem jointUVVacuum_on_activityDisc (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ ε > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (L : ℝ), 0 < L → 1 ≤ packet7InitialRadius D / 2 * L →
      ∀ g : ℂ, ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < ε/2 →
      ∀ᶠ N : ℤ in atTop, ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
        scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian (x*g) L N) ≠ 0 := by
  obtain ⟨ε, hε, hVacuum⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K hK hpos
  refine ⟨ε, hε, ?_⟩
  intro D hWidth L hL hSide g hg
  let P := packet7C3Parameters D
  let s := packet7InitialRadius D / 2
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  filter_upwards [eventually_ge_atTop (k+2)] with N hN
  intro x hx
  have hSmall : ‖(x*g) / (P.discriminant : ℂ)‖ ≤ ε := by
    have hx' := mem_closedBall_zero_iff.mp hx
    rw [show (x*g) / (P.discriminant : ℂ) = x * (g / (P.discriminant : ℂ)) by ring, norm_mul]
    exact (mul_le_mul hx' hg.le (norm_nonneg _) (by norm_num)).trans (by linarith)
  let : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  let M := (N-k-1).toNat
  have hM : 1 ≤ M := by dsimp only [M]; omega
  have hN' : N = (M : ℤ)+k+1 := by dsimp only [M]; omega
  rw [hN', packet7C3WardUVVacuum_eq_transported D L hL k hs hk top M hM (htop L hL M)]
  exact hVacuum ⟨s,hWidth⟩ (s*L) (mul_pos hs hL) hSide top M _ hSmall

private theorem jointUVRawOrders_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (L : ℝ), 0 < L → 1 ≤ packet7InitialRadius D / 2 * L →
      ∀ g : ℂ, ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (w : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
        (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))), 2 ≤ u.card →
      let P := packet7C3Parameters D
      let a (i : Fin 2) (p : ℤ × ℤ) := if p = n i then ((L : ℂ)^2)⁻¹ * (P.Z : ℂ)⁻¹ else 0
      (∀ᶠ N : ℤ in atTop, ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian (x*g) L N) ≠ 0) ∧
      ∃ B : ℕ → ℝ, Summable B ∧
        (∀ᶠ N : ℤ in atTop, ∀ r, ‖nativeUVRawOrder D g L N r w a u‖ ≤ B r) ∧
        ∃ v : ℕ → ℂ, ∀ r, Tendsto (fun N : ℤ => nativeUVRawOrder D g L N r w a u) atTop (𝓝 (v r)) := by
  classical
  obtain ⟨ε, hε, hVacuum⟩ := jointUVVacuum_on_activityDisc K hK hpos
  obtain ⟨γ, hγ, hSeries⟩ := nativeUVRawOrder_shiftedPositiveSeries_cutoff_on_compact K hK hpos
  refine ⟨min (ε/2) γ, lt_min (half_pos hε) hγ, ?_⟩
  intro D hWidth L hL hSide g hg w n u hu P a
  let momentum (p : ℤ × ℤ) := P.chart (packet7C3WardPeriodicMode L p)
  have hMomentum : Function.Injective momentum := wardSingletonMomentum_injective P hL
  let J (i : Fin 2) (p : ℝ × ℝ) := if p = momentum (n i) then (P.Z : ℂ)⁻¹ else 0
  have hJ (i : Fin 2) : HasCompactSupport (J i) := by
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨{momentum (n i)}, isCompact_singleton, fun p hp => ite_eq_right hp⟩
  have hTest : (fun i => packet7C3WardPeriodizedFourier D L (J i)) = a := by
    funext i p
    change ((L : ℂ)^2)⁻¹ * J i (momentum p) = _
    simp only [J, a, hMomentum.eq_iff]
    split <;> simp
  obtain ⟨B, hB, hDom, v, hv⟩ := hSeries D hWidth L hL hSide 0 (by decide : 0 < 0+2)
    w J hJ u hu g (hg.trans_le (min_le_right ..))
  change (∀ᶠ N in atTop, ∀ r, ‖nativeUVRawOrder D g L N (r+0) w
    (fun i => packet7C3WardPeriodizedFourier D L (J i)) u‖ ≤ B r) at hDom
  change ∀ r, Tendsto (fun N => nativeUVRawOrder D g L N (r+0) w
    (fun i => packet7C3WardPeriodizedFourier D L (J i)) u) atTop (𝓝 (v r)) at hv
  simp only [Nat.add_zero, hTest] at hDom hv
  exact ⟨hVacuum D hWidth L hL hSide g (hg.trans_le (min_le_left ..)), B, hB, hDom, v, hv⟩

/-- On a common disc in the normalized coupling, each coordinate of the
actual joint seed of degree at least two has a fixed-period cutoff limit.
Both transfer labels are allowed on that same disc. -/
theorem nativeUVJointDensityMode_coord_tendsto_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (L : ℝ), 0 < L → 1 ≤ packet7InitialRadius D / 2 * L →
      ∀ g : ℂ, ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (w : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
        (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))), 2 ≤ u.card →
      ∃ v : ℂ, Tendsto (fun N : ℤ => (basis _).coord u
        (nativeUVJointDensityMode D g L N (w 0) (w 1) (n 0) (n 1))) atTop (𝓝 v) := by
  obtain ⟨γ, hγ, hRaw⟩ := jointUVRawOrders_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth L hL hSide g hg w n u hu
  obtain ⟨hVac, B, hB, hDom, v, hv⟩ := hRaw D hWidth L hL hSide g hg w n u hu
  let N (M : ℕ) : ℤ := (M : ℤ)+1
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun l => ?_
    filter_upwards [eventually_ge_atTop l.toNat] with M hM
    dsimp only [N]
    omega
  exact ⟨∑' r, v r, nativeUVJointDensityMode_coord_tendsto_of_orderLimits D g hL 0 w n u v B hB
    (hN.eventually hVac)
    (fun r => (hv r).comp hN) (hN.eventually hDom)⟩

/-- The compact-disc majorant reads a joint mode from a supplied family
of first-field-pinned cutoff limits. This is the coordinate read of the
same words used by the joint UV degree and spatial estimates. -/
theorem nativeUVJointDensityMode_coord_tendsto_on_compact_of_fieldPin
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ (packet7InitialRadius D / 2)*L)
        (g : ℂ), ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2) (top : NativeUVC3TopDilation),
      let s := packet7InitialRadius D / 2
      let hs := (packet7C3_selectedTopCarrier D).1
      let T := s*L
      let hT := mul_pos hs hL
      letI : Fact (0 < T) := ⟨hT⟩
      (∀ (M : ℕ) n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
        nativeUVC3TopCutoff T top M n) →
      ∀ (w : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
        (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : 2 ≤ u.card)
        (U : ℕ → (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin 2) → ℝ × ℝ) ℂ),
      let P := packet7C3Parameters D
      let χ (i : Fin 2) := decide (w i = 1)
      let a (i : Fin 2) (p : ℤ × ℤ) := if p = n i then ((L : ℂ)^2)⁻¹ * (P.Z : ℂ)⁻¹ else 0
      let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
      let A : ℂ := (s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
      let J i := packet7C3WardSpatialProfile T {n i} (a i)
      (∀ r β, IsFiniteMeasure (U r β).variation) →
      (∀ r β, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U r β)
        (nativeUVC3TopCoefficient T s hT hs top 0 M r χ β (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) →
      Tendsto (fun N : ℤ => (basis _).coord u
        (nativeUVJointDensityMode D g L N (w 0) (w 1) (n 0) (n 1))) atTop
        (𝓝 (∑' r, ((g / (P.discriminant : ℂ))^r * A^2) * 2 *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius D) L T d u β J y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U r β)])) := by
  obtain ⟨γ, hγ, hRaw⟩ := jointUVRawOrders_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth L hL hSide g hg k hk top s hs T hT hTop w n u hu U P χ a d A J hFinite hPin
  let : Fact (0 < (packet7InitialRadius D / 2)*L) := ⟨mul_pos hs hL⟩
  obtain ⟨hVac, B, hB, hDom, _, _⟩ := hRaw D hWidth L hL hSide g hg w n u hu
  let N (M : ℕ) : ℤ := (M : ℤ)+k+1
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun l => ?_
    filter_upwards [eventually_ge_atTop (l-k-1).toNat] with M hM
    dsimp only [N]
    omega
  exact nativeUVJointDensityMode_coord_tendsto_of_restoredFieldPin D g L hL k hs hk hSide
    top hTop w n u hu U B hB (hN.eventually hVac) hFinite hPin (hN.eventually hDom)

/-- The finite-period input for joint receiving transfers is the unique
coordinatewise limit of the centered cutoff modes. It is even and has
zero scalar coefficient. -/
theorem nativeUVJointCentered_cutoffLimit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (L : ℝ), 0 < L → 1 ≤ packet7InitialRadius D / 2 * L →
      ∀ g : ℂ, ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (w : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ),
      let mode N := nativeUVJointDensityMode D g L N (w 0) (w 1) (n 0) (n 1)
      ∃ H : Alg (irDim (packet7InitialRadius D) L), scalarPart H = 0 ∧ parityMap _ H = H ∧
        ∀ u, Tendsto (fun N => (basis _).coord u
          (mode N - algebraMap ℂ _ (scalarPart (mode N)))) atTop (𝓝 ((basis _).coord u H)) := by
  classical
  obtain ⟨γ, hγ, hLimit⟩ := nativeUVJointDensityMode_coord_tendsto_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth L hL hSide g hg w n mode
  let J N := mode N - algebraMap ℂ _ (scalarPart (mode N))
  have hCentered (N : ℤ) : scalarPart (J N) = 0 ∧ parityMap _ (J N) = J N :=
    nativeUVJointDensityMode_centered_even D g L N (w 0) (w 1) (n 0) (n 1)
  have hAll (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
      ∃ v, Tendsto (fun N => (basis _).coord u (J N)) atTop (𝓝 v) := by
    by_cases hu : 2 ≤ u.card
    · obtain ⟨v, hv⟩ := hLimit D hWidth L hL hSide g hg w n u hu
      refine ⟨v, hv.congr fun N => ?_⟩
      have hu' : u.Nonempty := Finset.card_pos.mp (by omega)
      simp only [J, mode, map_sub, coord_algebraMap_of_nonempty hu', sub_zero]
    · refine ⟨0, tendsto_const_nhds.congr fun N => ?_⟩
      by_cases hEmpty : u = ∅
      · subst u
        exact (hCentered N).1.symm
      · have hCard : u.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
          omega
        exact (coord_eq_zero_of_parity_of_odd (by simp [hCard]) (hCentered N).2).symm
  choose v hv using hAll
  let H := ∑ u, v u • basis (irDim (packet7InitialRadius D) L) u
  have hCoord (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
      (basis _).coord u H = v u := by
    simp [H, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq']
  refine ⟨H, ?_, ?_, fun u => by rw [hCoord]; exact hv u⟩
  · change (basis _).coord ∅ H = 0
    rw [hCoord]
    exact tendsto_nhds_unique (hv ∅) (tendsto_const_nhds.congr fun N => (hCentered N).1.symm)
  · refine (basis _).ext_elem fun u => ?_
    change (basis _).coord u (parityMap _ H) = (basis _).coord u H
    rw [coord_parityMap, hCoord]
    refine tendsto_nhds_unique ((hv u).const_mul ((-1 : ℂ)^u.card)) ((hv u).congr fun N => ?_)
    rw [← coord_parityMap, (hCentered N).2]

end TiltedIsing.Impl.Reference.Packet7R1
