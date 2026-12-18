-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactMixedMass
public import TiltedIsing.Impl.RG.RouteBReferenceJointUVReserve
public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderLatticeSeedMass
import Mathlib.Tactic
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSamplingGeometry

/-! # Joint compact UV reserve for the sampled reference seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The sampled UV endpoint at any prescribed field price has a spatial
exponent and coupling radius common to all source orders and selected
charts. The mass bound may depend on the source order. -/
theorem packet9RouteBSelected_sampledSourceRows_allOrders_of_pinnedUV
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (wFloor bWide : ℝ) (hwFloor : 0 < wFloor) (hbWide : 0 < bWide) (hbπ : 2*bWide < Real.pi)
    :
    ∃ τ > 0, ∀ d : ℝ, 0 < d → ∃ γ > 0, ∀ m : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let σ := infraredScale D.shell 0
        let w := packet7InitialRadius D / 2
        ∀ hw : w ∈ K, wFloor ≤ w →
        ∀ (V : RouteBReferenceOrders) (g : ℝ)
          (hfin : ∀ f hf χ α, (∑' r,
            (((g : ℂ) / (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
          ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
          V.PinnedViaUV D →
          (∑' f : ℕ, ENNReal.ofReal ((2*d*σ/w)^f) *
            if hf : 2 ≤ f then routeBReferenceSampledSourceRows D bWide τ m f hf
              (fun χ α => routeBReferenceUVMeasure D g V f m hf χ α (hfin f hf χ α))
            else 0) ≤ C := by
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
  refine ⟨γ, hγ, ?_⟩
  intro m
  let p := ENNReal.ofReal (price^m)
  have hp : p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hPrice m))
  have hp' : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let Q := p⁻¹ * ENNReal.ofReal C
  refine ⟨(ENNReal.ofReal (B^m) * ENNReal.ofReal (L^2))*Q,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp) ENNReal.ofReal_ne_top), ?_⟩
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

/-- On the selected chart, the actual all-order Taylor seed has finite
positive-source mass at each field price. A single spatial exponent and
normalized coupling radius work for every source length. -/
theorem packet9RouteBSelected_allOrderTaylorSeed_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (wFloor bWide cap : ℝ) (hwFloor : 0 < wFloor) (hbWide : 0 < bWide)
    (hbπ : 2*bWide < Real.pi) (hcap : 0 < cap) (d : ℝ) (hd : 0 < d) :
    ∃ κ > 0, κ ≤ cap ∧ ∃ γ > 0,
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        let σ := infraredScale D.shell 0
        let w := packet7InitialRadius D / 2
        w ∈ K → wFloor ≤ w →
        ∀ (V : RouteBReferenceOrders) (g : ℝ)
          (hfin : ∀ f m hf χ α, (∑' r,
            (((g : ℂ) / (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
          V.PinnedViaUV D →
          ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
          ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 →
          ∀ (c : Fin 3 → Fin 2 → ℂ) (m : ℕ),
            (∑' f, jointSectorMass (Item5Expansion.positiveWords
              (packet9RouteBReferenceAllOrderTaylorRun A bWide g c V hfin).initial) κ d σ f m) < ⊤ := by
  obtain ⟨τ, hτ, H⟩ :=
    packet9RouteBSelected_sampledSourceRows_allOrders_of_pinnedUV P K hK hpos
      wFloor bWide hwFloor hbWide hbπ
  obtain ⟨γ, hγ, hSample⟩ := H d hd
  let k := τ / (6 * Real.sqrt (s.val / 2))
  have hk : 0 < k := div_pos hτ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (half_pos s.property)))
  let κ := min cap k
  refine ⟨κ, lt_min hcap hk, min_le_left _ _, γ, hγ, ?_⟩
  intro i A D σ w hw hWidth V g hfin hUV hg hq c m
  have hκ : 0 ≤ κ := (lt_min hcap hk).le
  have hRate : 12 * κ * Real.sqrt σ ≤ 2 * τ := by
    rw [show σ = s.val / 2 from packet7W4_selectedChart_infraredScale_zero P i]
    calc
      _ ≤ 12 * k * Real.sqrt (s.val / 2) := by gcongr; exact min_le_right _ _
      _ = _ := by
        dsimp only [k]
        field_simp [show Real.sqrt (s.val / 2) ≠ 0 from
          (Real.sqrt_pos.mpr (half_pos s.property)).ne']
        rw [mul_div_assoc, div_self (Real.sqrt_pos.mpr (half_pos s.property)).ne']
        norm_num
  let amp (l : Fin 3) (t : Bool) :=
    ‖c l (referenceLatticeOrientedFlavor D (if t then 0 else 1)) /
      ((σ : ℂ) * packet9InitialDensity D g (if t then 1 else -1))‖ₑ
  let C := ∑ l, ∑ t, amp l t
  have hC l t : amp l t ≤ C :=
    (Finset.single_le_sum (fun u _ => (zero_le : 0 ≤ amp l u)) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (fun q _ => (zero_le : 0 ≤ ∑ u, amp q u)) (Finset.mem_univ l))
  have hCF : C ≠ ⊤ := by
    unfold C
    exact ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top
  obtain ⟨M, hM, hAt⟩ := hSample (m+1)
  have hSamples := hAt i hw hWidth V g (fun f hf χ α => hfin f (m+1) hf χ α) hg hUV
  have hMass := packet9RouteBReferenceAllOrderTaylorSeed_degreeSum_le A bWide g c V hfin
    m C hd.le hκ hq hRate hC
  refine (hMass.trans (mul_le_mul' le_rfl hSamples)).trans_lt ?_
  exact lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hCF))
        (ENNReal.pow_ne_top (by simp))) hM)

end TiltedIsing.Impl.RG.Packet3
