-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeMarkedReceivingRep
public import TiltedIsing.Impl.Reference.SelectedColumnSeeds
public import TiltedIsing.Impl.RG.DensityTransferUV
public import TiltedIsing.Impl.Reference.NativeUVMarkedPeriodMass
public import TiltedIsing.Impl.Reference.NativeUVRawOrders
import TiltedIsing.Impl.Reference.NativeUVRawResummation
import TiltedIsing.Impl.RG.UVPlaneWaveWard
import Mathlib.Tactic

/-! # Marked representations of the selected moving seed -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The selected calibrated zero-transfer seed has a uniformly bounded native marked
representation, including every readout that is unchanged by the receiving mask. -/
theorem selectedNativeInitialInput_markedReceivingRep_uniform
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
      ∀ i, let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
          ∀ hT : 0 < c/2*L,
            NativeMarkedReceivingRep D κ ρ 0 L (nativeInitialInput D g w L)
              (ENNReal.ofReal (C * ‖g‖)) := by
  obtain ⟨κ, d, C, hκ, hd, hC, hSeed⟩ :=
    selectedNativeInitialInput_labelledSeed_uniform P ρ hρ
  refine ⟨κ, d, C, hκ, hd, hC, ?_⟩
  intro i D c
  filter_upwards [hSeed i] with L hL
  intro g hg w hT
  let T := c/2*L
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let labels := nativeInitialColumnLabels (decide (w = 1))
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using hT⟩
  obtain ⟨U, hRead, hMass⟩ := hL g hg w
  have hMass' : nativeJetFamilyMassAt (I := NativeUVMarkedIndex ⊕ Unit) (m := 1)
      (labels.degree 1) T κ ρ 1 1 (labels.directions 1) U ≤
      ENNReal.ofReal (C * ‖g‖) := by
    simp only [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (1 : ℝ)*T)]
    exact hMass
  have hMass'' : nativeJetFamilyMassAt (I := NativeUVMarkedIndex ⊕ Unit) (m := 1)
      (labels.degree 1) T κ ρ ((2 : ℝ)^0)⁻¹ ((2 : ℝ)^0)⁻¹
      (labels.directions 1) U ≤ ENNReal.ofReal (C * ‖g‖) := by
    simpa only [pow_zero, inv_one] using hMass'
  unfold NativeMarkedReceivingRep
  refine ⟨Fin.cases PEmpty (fun _ => NativeUVMarkedIndex ⊕ Unit), labels, U,
    ?_, Or.inl rfl, ?_⟩
  · intro v q
    simp [labels, nativeInitialColumnLabels]
  · refine ⟨hMass''.trans_lt ENNReal.ofReal_lt_top, hMass'', ?_⟩
    intro h read
    dsimp only
    intro hmask
    rw [hmask]
    refine (hRead read).congr_fun ?_
    intro l
    cases l <;> rfl

/-- Each nonempty coordinate of the actual calibrated plane-wave UV seed
sums its singleton-transfer orders on the guarded coupling disc. -/
theorem nativeUVCalibratedTransferInsertion_coord_hasSum_orders_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (n : ℤ × ℤ) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hu : u.Nonempty)
    (hVac : ∀ z ∈ closedBall (0 : ℂ) (3 / 2 : ℝ),
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (z * g) L N) ≠ 0) :
    let a (k : ℤ × ℤ) : ℂ := if k = n then 1 else 0
    let d := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
    HasSum (fun r => d * nativeUVRawOrder D g L N r
      (fun _ : Fin 1 => w) (fun _ => a) u)
      ((basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n)) := by
  intro a d
  let W := nativeUVRawWeight D g L N w w a a
  have hW : scalarPart W.ordinary ≠ 0 := by
    simpa [W, nativeUVRawWeight] using hVac 1 (by norm_num [mem_closedBall, dist_zero_right])
  have hRaw := nativeUVRawWeight_single_coord_hasSum_of_summable D g L N
    (fun _ => w) (fun _ => a) u hu 0 hW
    (nativeUVRawPartition_summable_of_vacuum D g L N (fun _ => w) (fun _ => a) hVac 0)
  have hSum : HasSum (fun r => nativeUVRawOrder D g L N r (fun _ : Fin 1 => w)
      (fun _ => a) u) ((basis _).coord u W.normalizedMarks.1) := by
    simpa only [ite_true, W] using hRaw
  have hMark : nativeUVCalibratedTransferInsertion D g w L N n = d • W.normalizedMarks.1 := by
    simp only [nativeUVCalibratedTransferInsertion, packet9UV_planeWaveInsertion_eq_freeWardTest D hL]
    rfl
  rw [hMark, map_smul, smul_eq_mul]
  exact hSum.mul_left d

/-- Removing the UV cutoff from a calibrated plane-wave coordinate sums
the pinned signed measures tested at the same transfer after restoration. -/
theorem nativeUVCalibratedTransferInsertion_coord_tendsto_of_pinnedLimits
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      let c := packet7InitialRadius D
      let s := c / 2
      let P := packet7C3Parameters D
      ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s * L)], 1 ≤ s * L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ (M : ℕ) p, P.uvCutoff L ((M : ℤ) + k + 1) p =
        nativeUVC3TopCutoff (s * L) top M p) →
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ →
      (∀ᶠ N : ℤ in atTop, ∀ z ∈ closedBall (0 : ℂ) (3 / 2 : ℝ),
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (z * g) L N) ≠ 0) →
      ∀ (w : ℤˣ) (n : ℤ × ℤ) (u : Finset (Fin (4 * irDim c L))), 2 ≤ u.card →
      let T := s * L
      let a (p : ℤ × ℤ) : ℂ := if p = n then 1 else 0
      let χ : Fin 1 → Bool := fun _ => decide (w = 1)
      let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
      ∀ (U : (Fin u.card → Bool × Bool) → ℕ →
          VectorMeasure ((Fin u.card ⊕ Fin 1) → ℝ × ℝ) ℂ),
        (∀ β r, IsFiniteMeasure (U β r).variation) →
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r χ β (.inr 0)))
          atTop (𝓝 0)) →
        let F (r : ℕ) := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
          (((g / (P.discriminant : ℂ))^r *
            ((s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2))) *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β
            (fun _ : Fin 1 => packet7C3WardSpatialProfile T {n} a) y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)])
        Summable F ∧ Tendsto
          (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n))
          atTop (𝓝 (∑' r, F r)) := by
  obtain ⟨γ, hγ, hSeries⟩ := nativeUVRawOrder_shiftedPositiveSeries_cutoff_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth c s P L hL hs _ hSide k hk top hTop g hg hVac w n u hu T a χ d U hFin hLim F
  let p (m : ℤ × ℤ) := P.chart (packet7C3WardPeriodicMode L m)
  let J (x : ℝ × ℝ) : ℂ := if x = p n then (L : ℂ)^2 else 0
  have hJ : HasCompactSupport J := by
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨{p n}, isCompact_singleton, fun x hx => ite_eq_right (by simpa using hx)⟩
  have hp : Function.Injective p := by
    intro i j hij
    have h := congrArg P.chartInv hij
    change P.chartInv (P.chart _) = P.chartInv (P.chart _) at h
    simp only [GMT20Parameters.chartInv_chart, packet7C3WardPeriodicMode] at h
    have hScale : 2 * Real.pi / L ≠ 0 := ne_of_gt (by positivity)
    have hCast := smul_right_injective (ℝ × ℝ) hScale h
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst hCast))
      (Int.cast_injective (congrArg Prod.snd hCast))
  have hFourier : packet7C3WardPeriodizedFourier D L J = a := by
    funext m
    change ((L : ℂ)^2)⁻¹ * J (p m) = a m
    simp only [J, hp.eq_iff, a]
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))
    · exact mul_zero _
  obtain ⟨B, hB, hDom, v, hv⟩ := hSeries D hWidth L hL hSide 0 (by decide : 0 < 0 + 1)
    (fun _ : Fin 1 => w) (fun _ => J) (fun _ => hJ) u hu g hg
  let C (N : ℤ) (r : ℕ) := nativeUVRawOrder D g L N r (fun _ : Fin 1 => w) (fun _ => a) u
  have hDom' : ∀ᶠ N : ℤ in atTop, ∀ r, ‖C N r‖ ≤ B r := by
    simpa only [C, hFourier, Nat.add_zero] using hDom
  have hv' (r : ℕ) : Tendsto (fun N => C N r) atTop (𝓝 (v r)) := by
    simpa only [C, hFourier, Nat.add_zero] using hv r
  have hvSum : Summable v :=
    (hB.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => le_of_tendsto (hv' r).norm (hDom'.mono fun _ h => h r))).of_norm
  let N (M : ℕ) := (M : ℤ) + k + 1
  have hN : Tendsto N atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop ((m - k - 1).toNat)] with M hM
    dsimp only [N]
    omega
  let z := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  have hF (r : ℕ) : z * v r = F r := by
    apply congrArg (z * ·)
    apply tendsto_nhds_unique ((hv' r).comp hN)
    exact nativeUVRawOrder_tendsto_of_pinnedLimits D g L hL k hs hk hSide top hTop
      w {n} a (fun m hm => ite_eq_right (by simpa using hm)) r u
      (fun β => U β r) (fun β => hFin β r) (fun β => hLim β r)
  have hSum := (hvSum.hasSum.mul_left z).congr_fun fun r => (hF r).symm
  refine ⟨hSum.summable, ?_⟩
  rw [hSum.tsum_eq]
  refine ((tendsto_tsum_of_dominated_convergence hB hv' hDom').const_mul z).congr' ?_
  filter_upwards [hVac, hDom'] with N hVacN hDomN
  have h := nativeUVCalibratedTransferInsertion_coord_hasSum_orders_of_vacuum D g w hL N n u
    (Finset.card_pos.mp (by omega)) hVacN
  have hCN : Summable (C N) :=
    (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hDomN).of_norm
  exact (hCN.hasSum.mul_left z).unique h

end TiltedIsing.Impl.Reference.Packet7R1
