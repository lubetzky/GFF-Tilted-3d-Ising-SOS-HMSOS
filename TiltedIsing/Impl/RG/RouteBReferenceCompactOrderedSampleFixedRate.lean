-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactSourceOrderFixedExponent
public import TiltedIsing.Impl.RG.RouteBReferenceMixedSampleUVExplicitFloor

public import TiltedIsing.Impl.RG.RouteBReferenceCompactMixedMass
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSourceOrderReserve
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSamplingGeometry

/-! # Uniform ordered sampled source mass over compact chart widths -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- At a fixed source order, the compact UV bounds give one mixed-sample
mass bound at any prescribed field price. The source sampling band and
the spatial reserve are common to the selected charts. -/
theorem routeBSelected_sampledSourceRows_of_compactUV_of_exponent_and_sampleRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (wFloor bWide : ℝ) (hwFloor : 0 < wFloor) (hbWide : 0 < bWide) (hbπ : 2*bWide < Real.pi)
    (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hshell : 2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose)
    (htf : 2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : 2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose)
    (τ : ℝ) (hτ : 0 < τ)
    (hτcap : τ ≤ min (jetCircularSampling_row_bound.choose_spec.choose * Real.sqrt (min s.val bWide) / 4)
      (η / Real.sqrt (max 1 (8 * support / s.val)))) :
    ∀ d : ℝ, 0 < d → ∃ γ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let σ := infraredScale D.shell 0
        let w := packet7InitialRadius D / 2
        ∀ hw : w ∈ K, wFloor ≤ w →
        ∀ (V : RouteBReferenceOrders) (g : ℝ)
          (hfin : ∀ f hf χ α, (∑' r,
            (((g : ℂ) / (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
          ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
          (∀ f hf χ α r, ∀ᵐ x ∂(V f m hf χ α r).variation, x (.inl ⟨0, by omega⟩) = 0) →
          (∀ f hf χ α r E,
            ViaUV D 0 (fun L hL M =>
              let hT := mul_pos (packet7C3PositionScale_pos D) hL
              letI : Fact (0 < w * L) := ⟨hT⟩
              nativeUVC3TopCoefficient (w * L) w hT (packet7C3PositionScale_pos D)
                ⟨1, by norm_num⟩ 0 M r χ α (.inl ⟨0, by omega⟩) E) (V f m hf χ α r E)) →
          (∑' f : ℕ, ENNReal.ofReal ((2*d*σ/w)^f) *
            if hf : 2 ≤ f then routeBReferenceSampledSourceRows D bWide τ m f hf
              (fun χ α => routeBReferenceUVMeasure D g V f m hf χ α (hfin f hf χ α))
            else 0) ≤ C := by
  let floor := min s.val bWide
  let L := max 1 (8 * support / s.val)
  have hUV := routeBReferenceOrders_sourceOrderMass_of_compactUV_of_exponent K hK hpos m η hη hshell htf htt hbf hbt
  let sample := routeBReferenceUVMeasure_mixedSample_weighted_le_of_explicit_floor floor η L
      (lt_min s.property hbWide) hη (le_max_left ..)
  let B := sample.choose
  have hB : 0 < B := sample.choose_spec.1
  have hSample := sample.choose_spec.2
  intro d hd
  let a := 2*d*(s.val/2)/wFloor
  have ha : 0 < a := by positivity [s.property]
  obtain ⟨price, hPrice, γ, hγ, C, _, hPlane⟩ := hUV (a*B) (mul_pos ha hB)
  let p := ENNReal.ofReal (price^m)
  have hp : p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hPrice m))
  have hp' : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let Q := p⁻¹ * ENNReal.ofReal C
  refine ⟨γ, hγ, (ENNReal.ofReal (B^m) * ENNReal.ofReal (L^2))*Q,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp) ENNReal.ofReal_ne_top), ?_⟩
  intro i D σ w hmem hWidth V g hfin hg hPin hLimit
  have hσ : σ = s.val / 2 := packet7W4_selectedChart_infraredScale_zero P i
  obtain ⟨hField, hMap⟩ := routeB_selectedChart_samplingGeometry_zero P i
  have hP := hPlane D hmem V hLimit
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
      τ hτ.le hτcap f m hf g V χ α (hfin f hf χ α) (hPin f hf χ α)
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

end TiltedIsing.Impl.RG.Packet3
