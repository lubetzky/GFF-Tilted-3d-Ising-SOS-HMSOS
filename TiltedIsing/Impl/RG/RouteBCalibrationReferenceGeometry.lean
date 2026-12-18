-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderSampledMass
import Mathlib.Tactic

/-! # A summable source radius for the all-order sampled reference -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The sampled UV endpoint at any prescribed field price has a spatial
exponent and coupling radius common to all source orders and selected
charts. The explicit geometric bound retains a single price for summing all source orders. -/
theorem packet9RouteBSelected_sampledSourceRows_geometric_of_pinnedUV
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (wFloor bWide : ℝ) (hwFloor : 0 < wFloor) (hbWide : 0 < bWide) (hbπ : 2*bWide < Real.pi)
    :
    ∃ τ > 0, ∀ d : ℝ, 0 < d → ∃ γ > 0, ∃ M H : ℝ≥0∞, M ≠ ⊤ ∧ H ≠ ⊤ ∧ ∀ m : ℕ,
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let σ := infraredScale D.shell 0
        let w := packet7InitialRadius D / 2
        w ∈ K → wFloor ≤ w →
        ∀ (V : RouteBReferenceOrders) (g : ℝ)
          (hfin : ∀ f hf χ α, (∑' r,
            (((g : ℂ) / (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
          ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
          V.PinnedViaUV D →
          (∑' f : ℕ, ENNReal.ofReal ((2*d*σ/w)^f) *
            if hf : 2 ≤ f then routeBReferenceSampledSourceRows D bWide τ m f hf
              (fun χ α => routeBReferenceUVMeasure D g V f m hf χ α (hfin f hf χ α))
            else 0) ≤ M * H ^ m := by
  let floor := min s.val bWide
  let L := max 1 (8 * support / s.val)
  obtain ⟨η, hη, hUV⟩ := routeBReferenceOrders_jointMass_of_pinnedViaUV K hK hpos
  obtain ⟨B, τ, hB, hτ, hSample⟩ :=
    routeBReferenceUVMeasure_mixedSample_weighted_le_of_radiusFloor floor η L
      (lt_min s.property hbWide) hη (le_max_left ..)
  refine ⟨τ, hτ, ?_⟩
  intro d hd
  let a := 2*d*(s.val/2)/wFloor
  have ha : 0 < a := by positivity [s.property]
  obtain ⟨price, hPrice, γ, hγ, C, _, hPlane⟩ := hUV (a*B) (mul_pos ha hB)
  let M := ENNReal.ofReal (L^2) * ENNReal.ofReal C
  let H := ENNReal.ofReal B * (ENNReal.ofReal price)⁻¹
  have hPrice₀ : ENNReal.ofReal price ≠ 0 := (ENNReal.ofReal_pos.mpr hPrice).ne'
  refine ⟨γ, hγ, M, H, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hPrice₀), ?_⟩
  intro m
  let p := ENNReal.ofReal (price^m)
  have hp : p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hPrice m))
  have hp' : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let Q := p⁻¹ * ENNReal.ofReal C
  have hGeom : (ENNReal.ofReal (B^m) * ENNReal.ofReal (L^2)) * Q = M * H^m := by
    rw [ENNReal.ofReal_pow hB.le]
    dsimp only [M, H, Q, p]
    rw [mul_pow, ENNReal.ofReal_pow hPrice.le, ENNReal.inv_pow]
    ac_rfl
  rw [← hGeom]
  intro i D σ w hmem hWidth V g hfin hg hLimit
  have hσ : σ = s.val / 2 := packet7W4_selectedChart_infraredScale_zero P i
  obtain ⟨hField, hMap⟩ := routeB_selectedChart_samplingGeometry_zero P i
  let J (f n : ℕ) := ENNReal.ofReal ((a*B)^f * price^n) *
    ∑' r : ℕ, ENNReal.ofReal (γ^r) *
      (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
        (fun χ α => V f n hf χ α r) else 0)
  have hP : (∑' f, J f m) ≤ ENNReal.ofReal C := calc
    _ ≤ ∑' f, ∑' n, J f n := ENNReal.tsum_le_tsum fun f => ENNReal.le_tsum m
    _ ≤ _ := hPlane D hmem V hLimit
  let U f hf χ α := routeBReferenceUVMeasure D g V f m hf χ α (hfin f hf χ α)
  have hSampleBound : ∀ f hf χ α,
      (∑' y : RGAnchoredPositionTuple (f+m-1),
        referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y.val i)) *
          ‖routeBReferenceMixedSample D f m hf bWide (U f hf χ α) y.val‖ₑ) ≤
        (ENNReal.ofReal (B^(f+m)) * ENNReal.ofReal (L^2)) *
          (∑' r : ℕ, ENNReal.ofReal (γ^r) *
            ∫⁻ x, referencePlanar_steinerWeight η x ∂(V f m hf χ α r).variation) := by
    intro f hf χ α
    have h := hSample D bWide ((min_le_left ..).trans hField) (min_le_right ..) hbπ hMap
      τ hτ.le le_rfl f m hf g V χ α (hfin f hf χ α) (fun r => (hLimit f m hf χ α r).1)
    dsimp only at h
    conv at h => rhs; rw [Nat.sub_add_cancel (by omega : 1 ≤ f+m)]
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r =>
      mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hg r)) le_rfl))
  have hMass : (∑' f, ENNReal.ofReal ((a*B)^f) *
      ∑' r : ℕ, ENNReal.ofReal (γ^r) *
        (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
          (fun χ α => V f m hf χ α r) else 0)) ≤ Q := by
    have hpMul (f : ℕ) : ENNReal.ofReal ((a*B)^f * price^m) =
        p * ENNReal.ofReal ((a*B)^f) := by
      rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg hPrice.le _)]
    let mass f := ∑' r : ℕ, ENNReal.ofReal (γ^r) *
      (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
        (fun χ α => V f m hf χ α r) else 0)
    change (∑' f, ENNReal.ofReal ((a*B)^f) * mass f) ≤ Q
    calc
      _ = p⁻¹ * ∑' f, ENNReal.ofReal ((a*B)^f * price^m) * mass f := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro f
        rw [hpMul, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hp hp', one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hP
  have hPriceLe : 2*d*σ/w ≤ a := by
    rw [hσ]
    exact div_le_div_of_nonneg_left (by positivity [s.property]) hwFloor hWidth
  have hRows := routeBReferenceSampledSourceRows_le_of_planeMass D bWide τ η γ m V U
    ha hB hSampleBound Q hMass
  refine (ENNReal.tsum_le_tsum fun f => mul_le_mul' ?_ le_rfl).trans hRows
  have hsPos : 0 < σ := hσ ▸ half_pos s.property
  have hwPos : 0 < w := hwFloor.trans_le hWidth
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hPriceLe f)

/-- The geometric sampling estimate pays for the factorial-normalized
Taylor seed on one positive source radius. -/
theorem packet9RouteBReferenceAllOrderTaylorSeed_endpointMass_of_geometric
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    {κ d τ : ℝ} (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (C M H : ℝ≥0∞) (hC : C ≠ ⊤) (hM : M ≠ ⊤) (hH : H ≠ ⊤) :
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let w := packet7InitialRadius G / 2
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    ‖(1 + nativeStepRatio G g 0)⁻¹‖ ≤ 2 →
    12 * κ * Real.sqrt s ≤ 2 * τ →
    (∀ (l : Fin 3) (t : Bool),
      ‖c l (referenceLatticeOrientedFlavor G (if t then 0 else 1)) /
        ((s : ℂ) * packet9InitialDensity G g (if t then 1 else -1))‖ₑ ≤ C) →
    (∀ m : ℕ, (∑' f : ℕ, ENNReal.ofReal ((2*d*s/w)^f) *
      if hf : 2 ≤ f then routeBReferenceSampledSourceRows G band τ m f hf (W f m hf)
      else 0) ≤ M * H^m) →
    ∃ ρ : ℝ, 0 < ρ ∧ item5EndpointMass
      (Item5Expansion.positiveWords (packet9RouteBReferenceAllOrderTaylorRun A band g c V hfin).initial)
      κ d s ρ < ⊤ := by
  intro G s w W hInv hRate hAmp hSamples
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  let B := ENNReal.ofReal s * C * 3 * H
  let K := ENNReal.ofReal (w^2 * s^(-2 : ℝ)) * M
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) (by norm_num)) hH
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  let ρ := (2 * (B.toReal + 1))⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (by positivity [ENNReal.toReal_nonneg (a := B)])
  let q := ENNReal.ofReal ρ * B
  have hq : q < 1 := by
    dsimp only [q]
    rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul hρ.le]
    apply ENNReal.ofReal_lt_one.mpr
    dsimp only [ρ]
    rw [inv_mul_eq_div, div_lt_one (by positivity [ENNReal.toReal_nonneg (a := B)])]
    linarith only [ENNReal.toReal_nonneg (a := B)]
  refine ⟨ρ, hρ, ?_⟩
  unfold item5EndpointMass
  refine (ENNReal.tsum_le_tsum fun m => ?_).trans_lt
    (show (∑' m : ℕ, K * q^(m+1)) < ⊤ by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      exact ENNReal.mul_lt_top hK.lt_top (ENNReal.mul_lt_top (hq.trans ENNReal.one_lt_top)
        (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))))
  have hMass := packet9RouteBReferenceAllOrderTaylorSeed_degreeSum_le A band g c V hfin
    m C hd hκ hInv hRate hAmp
  refine (mul_le_mul' le_rfl (hMass.trans (mul_le_mul' le_rfl (hSamples (m+1))))).trans_eq ?_
  have hPow : s ^ (((m+1 : ℕ) : ℝ)-2) = s^(-2 : ℝ) * s^(m+1) := by
    rw [sub_eq_neg_add, Real.rpow_add hs, Real.rpow_natCast]
  rw [hPow, ← mul_assoc (w^2), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hs.le, ENNReal.ofReal_pow hρ.le]
  dsimp only [K, q, B]
  simp only [mul_pow]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
