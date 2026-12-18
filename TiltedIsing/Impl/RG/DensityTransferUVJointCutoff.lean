-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointOrders
public import TiltedIsing.Impl.Reference.NativeUVMarkedPeriodMass
import all TiltedIsing.Impl.Reference.NativeUVMarkedPeriodMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Cutoff limits of the joint UV orders on the two-source pin -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The finite signed two-source order converges to its restored pairing at
fixed period for any pin, retaining the two distinct Fourier tests. -/
theorem nativeUVRawOrder_twoSource_tendsto_of_pinnedLimits_atPin
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hSide : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (hTop : ∀ (M : ℕ) n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin 2 → ℤˣ) (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (j : Fin u.card ⊕ Fin 2) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let P := packet7C3Parameters D
    let hT := mul_pos hs hL
    let χ (i : Fin 2) := decide (w i = 1)
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let A : ℂ := (s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
    ∀ (U : (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ β, IsFiniteMeasure (U β).variation) →
      (∀ β, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β)
        (nativeUVC3TopCoefficient T s hT hs top 0 M r χ β j)) atTop (𝓝 0)) →
      Tendsto (fun M : ℕ => nativeUVRawOrder D g L ((M : ℤ)+k+1) r w a u) atTop
        (𝓝 (((g / (P.discriminant : ℂ))^r * A^2) * 2 *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β)])) := by
  intro c s T P hT χ d J A U hU hLim
  obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := Hpot T hT hSide
  let v := nativeUVTorusPotential T s hT hs
  let F β := packet7C3WardRetainedTest c L T d u β J
  let B := ContinuousLinearMap.mul ℝ ℂ
  let W (β : Fin u.card → Bool × Bool) (M : ℕ) :=
    nativeUVC3TopCoefficient T s hT hs top 0 M r χ β j
  let labelsNonempty : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have hAll (β : Fin u.card → Bool × Bool) :
      Tendsto (fun M : ℕ => ∫ᵛ y, F β y ∂[B; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M χ β j])
        atTop (𝓝 (∫ᵛ y, F β y ∂[B; referenceUV_restoreCoefficient T (U β)])) := by
    have finiteInput := hU β
    have hfin (M : ℕ) : IsFiniteMeasure (W β M).variation :=
      topCoefficient_finiteVariation (r := r) T hT s hs hv.continuous top 0 M χ β j
    obtain ⟨hm, C, hC⟩ := packet7C3WardRetainedTest_measurable_bounded
      c L T d u β J (fun i => packet7C3WardSpatialProfile_continuous T (S i) (a i))
    let test (y : (Fin u.card ⊕ Fin 2) → ℝ × ℝ) := ∫ z : ReferenceUVSquareTorus T,
      F β (referenceUV_restoreLift T (z,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages T (z,y))
    obtain ⟨htm, htb⟩ := c3RestoredTest_measurable_bounded T (F β) hm C hC
    have hp := pair_tendsto_of_variation (U β) (fun M => W β M) hfin (hLim β) test htm _ htb
    rw [referenceUV_restoreCoefficient_complexPair T _ (F β) hm C hC]
    refine hp.congr fun M => ?_
    have finiteCutoff := hfin M
    have h := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
      T hT s hs hv.continuous top 0 M χ β j
    simp only [Nat.cast_zero] at h
    rw [h, referenceUV_restoreCoefficient_complexPair T _ (F β) hm C hC]
  refine ((tendsto_finsetSum Finset.univ fun β _ => hAll β).const_mul
    (((g / (P.discriminant : ℂ))^r * A^2) * 2)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have h := nativeUVRawOrder_eq_restoredPairings (r := r) D g L hL k hs hk top M hM
    (hTop M) w S a ha u j hv.continuous hv.even
  have hTwo : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hTwo, A] using h.symm

/-- The finite signed two-source order converges to its restored pinned
pairing at fixed period, retaining the two distinct Fourier tests. -/
theorem nativeUVRawOrder_twoSource_tendsto_of_pinnedLimits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hSide : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (hTop : ∀ (M : ℕ) n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin 2 → ℤˣ) (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let P := packet7C3Parameters D
    let hT := mul_pos hs hL
    let χ (i : Fin 2) := decide (w i = 1)
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let A : ℂ := (s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
    ∀ (U : (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ β, IsFiniteMeasure (U β).variation) →
      (∀ β, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β)
        (nativeUVC3TopCoefficient T s hT hs top 0 M r χ β (.inr 0))) atTop (𝓝 0)) →
      Tendsto (fun M : ℕ => nativeUVRawOrder D g L ((M : ℤ)+k+1) r w a u) atTop
        (𝓝 (((g / (P.discriminant : ℂ))^r * A^2) * 2 *
          ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T d u β J y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β)])) :=
  nativeUVRawOrder_twoSource_tendsto_of_pinnedLimits_atPin D g L hL k hs hk hSide top hTop w S a ha r u (.inr 0)

/-- The actual joint UV mode has the sum of its pinned order limits at
fixed period, under one summable majorant along the cutoff exhaustion. -/
theorem nativeUVJointDensityMode_coord_tendsto_of_orderLimits
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (k : ℤ)
    (w : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (v : ℕ → ℂ) (B : ℕ → ℝ) (hB : Summable B) :
    let N (M : ℕ) : ℤ := (M : ℤ)+k+1
    let a (i : Fin 2) (p : ℤ × ℤ) :=
      if p = n i then ((L : ℂ)^2)⁻¹ * ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    (∀ᶠ M in atTop, ∀ x ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (x*g) L (N M)) ≠ 0) →
    (∀ r, Tendsto (fun M => nativeUVRawOrder D g L (N M) r w a u) atTop (𝓝 (v r))) →
    (∀ᶠ M in atTop, ∀ r, ‖nativeUVRawOrder D g L (N M) r w a u‖ ≤ B r) →
    Tendsto (fun N : ℤ => (basis _).coord u
      (nativeUVJointDensityMode D g L N (w 0) (w 1) (n 0) (n 1))) atTop (𝓝 (∑' r, v r)) := by
  intro N a hVac hOrder hBound
  let read (N : ℤ) := (basis _).coord u (nativeUVJointDensityMode D g L N (w 0) (w 1) (n 0) (n 1))
  have hLimit : Tendsto (fun M => read (N M)) atTop (𝓝 (∑' r, v r)) := by
    refine (tendsto_tsum_of_dominated_convergence hB hOrder hBound).congr' ?_
    filter_upwards [hVac] with M hM
    exact (nativeUVJointDensityMode_coord_hasSum_of_vacuum D g hL (N M) w n u hM).tsum_eq
  let M (j : ℤ) := (j-k-1).toNat
  have hM : Tendsto M atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop ((m : ℤ)+k+1)] with j hj
    dsimp only [M]
    omega
  refine (hLimit.comp hM).congr' ?_
  filter_upwards [eventually_ge_atTop (k+1)] with j hj
  have hEq : N (M j) = j := by
    dsimp only [N, M]
    omega
  exact congrArg read hEq

/-- Read the actual joint density mode from the priced positive-field
cutoff words. Both source labels stay in the test while the first field
is pinned in each order measure. -/
theorem nativeUVJointDensityMode_coord_tendsto_of_restoredFieldPin
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius D / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hSide : 1 ≤ (packet7InitialRadius D / 2)*L)
    (top : NativeUVC3TopDilation)
    (hTop : ∀ (M : ℕ) n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : 2 ≤ u.card)
    (U : ℕ → (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (B : ℕ → ℝ) (hB : Summable B) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let P := packet7C3Parameters D
    let N (M : ℕ) : ℤ := (M : ℤ)+k+1
    let χ (i : Fin 2) := decide (w i = 1)
    let a (i : Fin 2) (p : ℤ × ℤ) := if p = n i then ((L : ℂ)^2)⁻¹ * (P.Z : ℂ)⁻¹ else 0
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let A : ℂ := (s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
    let J i := packet7C3WardSpatialProfile T {n i} (a i)
    (∀ᶠ M in atTop, ∀ x ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (x*g) L (N M)) ≠ 0) →
    (∀ r β, IsFiniteMeasure (U r β).variation) →
    (∀ r β, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U r β)
      (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r χ β (.inl ⟨0, by omega⟩)))
        atTop (𝓝 0)) →
    (∀ᶠ M in atTop, ∀ r, ‖nativeUVRawOrder D g L (N M) r w a u‖ ≤ B r) →
    Tendsto (fun N : ℤ => (basis _).coord u
      (nativeUVJointDensityMode D g L N (w 0) (w 1) (n 0) (n 1))) atTop
      (𝓝 (∑' r, ((g / (P.discriminant : ℂ))^r * A^2) * 2 *
        ∑ β, ∫ᵛ y, packet7C3WardRetainedTest (packet7InitialRadius D) L T d u β J y
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U r β)])) := by
  intro s T P N χ a d A J hVac hFinite hPin hBound
  refine nativeUVJointDensityMode_coord_tendsto_of_orderLimits D g hL k w n u _ B hB hVac ?_ hBound
  intro r
  exact nativeUVRawOrder_twoSource_tendsto_of_pinnedLimits_atPin D g L hL k hs hk hSide
    top hTop w (fun i => {n i}) a (fun i p hp => by
      exact if_neg (fun he => hp (Finset.mem_singleton.mpr he)))
    r u (.inl ⟨0, by omega⟩) (U r) (hFinite r) (hPin r)

end TiltedIsing.Impl.Reference.Packet7R1
