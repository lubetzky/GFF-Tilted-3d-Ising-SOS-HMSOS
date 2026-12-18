-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVRawLimit
public import TiltedIsing.Impl.Reference.NativeUVMarkedPeriodMass
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Signed positive-order readout of the native UV interaction -/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeUVRawOrder_zeroOrder
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ) (w : ℤˣ)
    (a : (ℤ × ℤ) → ℂ) (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    nativeUVRawOrder D g L N 0 (fun _ : Fin 1 => w) (fun _ => a) u =
      nativeUVRawOrder D 0 L N 0 (fun _ : Fin 1 => w) (fun _ => a) u := by
  unfold nativeUVRawOrder
  congr 1

/-- Once the same vacuum is nonzero on the resummation disc, the positive
orders at a cofinal sequence of cutoffs read exactly the interaction.
The zero order is evaluated by comparing the free run at the same cutoff. -/
theorem nativeUVRawOrder_positive_hasSum_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (w : ℤˣ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u.Nonempty)
    (k : ℤ) (hs : 0 < packet7InitialRadius D / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hSide : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (hTop : ∀ (M : ℕ) n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (M : ℕ) (hM : 1 ≤ M) :
    let N : ℤ := (M : ℤ)+k+1
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let a := packet7C3WardPeriodizedFourier D L (fun p => if p = 0 then 1 else 0)
    c ≤ (2 : ℝ)^N →
    (∀ x ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (x*g) L N) ≠ 0) →
    HasSum (fun r : ℕ =>
      nativeUVRawOrder D g L N (r+1) (fun _ : Fin 1 => w) (fun _ => a) u)
      (((L : ℂ)^2)⁻¹ * (basis _).repr (nativeUVInteractionInsertion P packet7C3UVProfile
        packet7Gaussian g c L w N) u) := by
  intro N P c a hN hVac
  let T := (packet7InitialRadius D / 2)*L
  let F := localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0))
  let t := ((L : ℂ)^2)⁻¹
  let C (g' : ℂ) (r : ℕ) :=
    nativeUVRawOrder D g' L N r (fun _ : Fin 1 => w) (fun _ => a) u
  have hv (x : ℂ) : scalarPart
      (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (x*0) L N) ≠ 0 := by
    simp [gmt20NativeUVWeight, gmt20NativeUVVertex, expTrunc_zero, partialWick_one, scalarPart_one]
  have hsum (z : ℂ)
      (hz : ∀ x ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (x*z) L N) ≠ 0) :
      HasSum (C z) (t * ((basis _).repr F u + (basis _).repr
        (nativeUVInteractionInsertion P packet7C3UVProfile packet7Gaussian z c L w N) u)) := by
    have hW := hz 1 (by norm_num [Metric.mem_closedBall, dist_zero_right])
    rw [one_mul] at hW
    have h := nativeUVRawWeight_single_coord_hasSum_of_summable D z L N
      (fun _ => w) (fun _ => a) u hu 0 hW
      (nativeUVRawPartition_summable_of_vacuum D z L N (fun _ => w) (fun _ => a) hz 0)
    simp only [ite_true] at h
    rw [nativeUVRawMark_zeroTransfer_of_vacuum D z L hL N w hN hW] at h
    simpa only [C, t, F, map_smul, map_add, smul_eq_mul, Module.Basis.coord_apply] using h
  have hFree (r : ℕ) : C 0 (r+1) = 0 := by
    have ha : a = fun p => if p = 0 then ((L : ℂ)^2)⁻¹ else 0 :=
      packet7C3WardPeriodizedFourier_zeroTransfer D L hL
    have hb (p : ℤ × ℤ) (hp : p ∉ ({0} : Finset (ℤ × ℤ))) : a p = 0 := by
      have hp' : p ≠ 0 := by simpa using hp
      simp [ha, hp']
    obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds
      (packet7InitialRadius D / 2) 0 hs le_rfl
    have hv' := Hpot T (mul_pos hs hL) hSide
    let nonemptyVertices : Nonempty (Fin (r+1+1)) := ⟨⟨0, by omega⟩⟩
    have h := nativeUVRawOrder_eq_restoredPairings (r := r+1) D 0 L hL k hs hk top
      M hM (hTop M) (fun _ : Fin 1 => w) (fun _ => {0}) (fun _ => a) (fun _ => hb)
      u (.inr 0) hv'.continuous hv'.even
    simpa [C] using h
  have hInteraction : nativeUVInteractionInsertion P packet7C3UVProfile packet7Gaussian
      0 c L w N = 0 := by
    simp only [nativeUVInteractionInsertion, gmt20NativeUVVertex, zero_div, zero_smul,
      map_zero, expTrunc_zero, sub_self, zero_mul,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← logInsertionLinear_apply]
  have h0 := hsum 0 (fun x _ => hv x)
  have he : C g 0 = t * (basis _).repr F u := by
    rw [show C g 0 = C 0 0 from nativeUVRawOrder_zeroOrder D g L N w a u]
    have hz : (∑' r : ℕ, C 0 (r+1)) = 0 := by simp only [hFree, tsum_zero]
    have hadd := tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr h0.summable)
    change (∑' r, C 0 r) = C 0 0 + ∑' r : ℕ, C 0 (r+1) at hadd
    rw [hz, add_zero, h0.tsum_eq, hInteraction, map_zero, Finsupp.zero_apply, add_zero] at hadd
    exact hadd.symm
  have h := (hasSum_nat_add_iff' 1).mpr (hsum g hVac)
  simpa only [Finset.range_one, Finset.sum_singleton, he, mul_add, add_sub_cancel_left] using h

/-- The positive-order readout uses the very same pinned C.3 measures as the
mass estimate. The source-coordinate test is constant at zero transfer. -/
theorem nativeUVInteraction_coord_hasSum_of_pinnedLimits
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
    let c := packet7InitialRadius D
    let s := c / 2
    let P := packet7C3Parameters D
    ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)] (_ : 1 ≤ s*L)
      (k : ℤ) (_ : (2 : ℝ)^k ≤ s) (top : NativeUVC3TopDilation),
      (∀ (M : ℕ) n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
    ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ → ∀ (w : ℤˣ) (H : Alg (irDim c L)),
      NativeUVInteractionLimit P packet7C3UVProfile packet7Gaussian g c L w H →
      (∀ᶠ M : ℕ in atTop, ∀ x ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian
          (x*g) L ((M : ℤ)+k+1)) ≠ 0) →
    ∀ (u : Finset (Fin (4*irDim c L))), 2 ≤ u.card →
      let T := s*L
      let χ : Fin 1 → Bool := fun _ => decide (w = 1)
      let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
      ∀ (U : (Fin u.card → Bool × Bool) → ℕ →
          VectorMeasure ((Fin u.card ⊕ Fin 1) → ℝ × ℝ) ℂ),
        (∀ β r, IsFiniteMeasure (U β r).variation) →
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M (r+1) χ β (.inr 0)))
          atTop (𝓝 0)) →
        HasSum (fun r : ℕ => ((g / (P.discriminant : ℂ))^(r+1) *
            ((s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2))) *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β (fun _ : Fin 1 => fun _ => 1) y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)])
          ((basis _).repr H u) := by
  obtain ⟨γ, hγ, hSeries⟩ := nativeUVRawOrder_shiftedPositiveSeries_cutoff_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth c s P L hL hs _ hSide k hk top hTop g hg w H hUV hVac u hu T χ d U hFin hLim
  let J : ℝ × ℝ → ℂ := fun p => if p = 0 then 1 else 0
  let a := packet7C3WardPeriodizedFourier D L J
  let t := ((L : ℂ)^2)⁻¹
  let N (M : ℕ) : ℤ := (M : ℤ)+k+1
  have hJ : HasCompactSupport J := by
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨{0}, isCompact_singleton, fun p hp => ite_eq_right hp⟩
  have ha : a = fun p => if p = 0 then t else 0 :=
    packet7C3WardPeriodizedFourier_zeroTransfer D L hL
  have hSupport (p : ℤ × ℤ) (hp : p ∉ ({0} : Finset (ℤ × ℤ))) : a p = 0 := by
    have hp' : p ≠ 0 := by simpa using hp
    simp [ha, hp']
  have hProfile : packet7C3WardSpatialProfile T {0} a = fun _ => t := by
    funext x
    simp [packet7C3WardSpatialProfile, ha, referenceUV_densityPhase]
  let C (M r : ℕ) := nativeUVRawOrder D g L (N M) (r+1) (fun _ : Fin 1 => w) (fun _ => a) u
  obtain ⟨B, hB, hdom, v, hv⟩ := hSeries D hWidth L hL hSide 1 (by decide : 0 < 1+1)
    (fun _ : Fin 1 => w) (fun _ => J) (fun _ => hJ) u hu g hg
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop ((n-k-1).toNat)] with M hM
    dsimp [N]
    omega
  have hNorm : ∀ r, ‖v r‖ ≤ B r := fun r =>
    le_of_tendsto (hv r).norm (hdom.mono fun _ h => h r)
  have hSum := (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).of_norm.hasSum
  have hLimSum : Tendsto (fun M => ∑' r, C M r) atTop (𝓝 (∑' r, v r)) :=
    tendsto_tsum_of_dominated_convergence hB (fun r => (hv r).comp hN) (hN.eventually hdom)
  have hScale : ∀ᶠ n : ℤ in atTop, c ≤ (2 : ℝ)^n := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop c)
    filter_upwards [eventually_ge_atTop (n : ℤ)] with m hm
    apply (hn n le_rfl).trans
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hm
  have hRead : (∑' r, v r) = t * (basis _).repr H u := by
    apply tendsto_nhds_unique hLimSum
    refine (((hUV.coefficients u).comp hN).const_mul t).congr' ?_
    filter_upwards [hN.eventually hScale, hVac, eventually_ge_atTop (1 : ℕ)] with M hM hVM hM₁
    exact (nativeUVRawOrder_positive_hasSum_of_vacuum D g L hL w u
      (Finset.card_pos.mp (by omega)) k hs hk hSide top hTop M hM₁ hM hVM).tsum_eq.symm
  let F (r : ℕ) := ((g / (P.discriminant : ℂ))^(r+1) *
      ((s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2))) *
    ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β (fun _ : Fin 1 => fun _ => 1) y
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)]
  have hOrder (r : ℕ) : v r = t * F r := by
    apply tendsto_nhds_unique ((hv r).comp hN)
    have h := nativeUVRawOrder_tendsto_of_pinnedLimits D g L hL k hs hk hSide top hTop
      w {0} a hSupport (r+1) u (fun β => U β r) (fun β => hFin β r) (fun β => hLim β r)
    change Tendsto (fun M => C M r) atTop (𝓝 (t * F r))
    convert h using 1
    have htR : t = (((L ^ 2)⁻¹ : ℝ) : ℂ) := by simp [t]
    rw [hProfile]
    simp only [packet7C3WardRetainedTest, Fin.prod_univ_one, one_mul, F]
    simp_rw [htR, ← Complex.real_smul, VectorMeasure.integral_fun_smul, Complex.real_smul]
    rw [← Finset.mul_sum]
    apply congrArg nhds
    dsimp only [P, c, s, T, d]
    ring
  rw [hRead] at hSum
  have hFinal := (hSum.congr_fun (fun r => (hOrder r).symm)).const_smul ((L : ℂ)^2)
  have ht : (L : ℂ)^2 * t = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))
  simpa only [smul_eq_mul, ← mul_assoc, ht, one_mul, F] using hFinal

end TiltedIsing.Impl.Reference.Packet7R1
