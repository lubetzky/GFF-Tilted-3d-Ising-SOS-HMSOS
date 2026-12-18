-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactOrderedSampleFixedRate
public import TiltedIsing.Impl.RG.RouteBReferenceOrderedEndpointSum
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone

/-! # Common compact reserve for both positive initial source orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

private theorem routeBReferenceSampledSourceRows_mono
    (D : AdaptedInfraredCutoffData) (b : ℝ) {τ τ' : ℝ} (h : τ ≤ τ')
    (m f : ℕ) (hf : 2 ≤ f)
    (W : (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    routeBReferenceSampledSourceRows D b τ m f hf W ≤
      routeBReferenceSampledSourceRows D b τ' m f hf W := by
  haveI : Nonempty (Fin (f+m-1+1)) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
    ENNReal.tsum_le_tsum fun y => mul_le_mul'
      (referencePlanar_steinerWeight_mono_parameter τ' τ h _) le_rfl

private theorem routeB_twoSourcePrices_le (width hi σ ρ : ℝ)
    (amp C₁ C₂ : ℝ≥0∞) (row : ℕ → ℝ≥0∞)
    (hWidth : width^2 ≤ hi^2) (hs : 0 < σ) (h₁ : row 1 ≤ C₁) (h₂ : row 2 ≤ C₂) :
    (∑ m ∈ Finset.range 2, ENNReal.ofReal (ρ^(m+1)) *
      (((ENNReal.ofReal (width^2 * σ^(((m+1 : ℕ) : ℝ)-2)) *
        ((m+1).factorial : ℝ≥0∞) * amp^(m+1)) * 3^(m+1)) * row (m+1))) ≤
    ENNReal.ofReal (hi^2 * σ⁻¹) * 3 * C₁ * ENNReal.ofReal ρ * amp +
      ENNReal.ofReal (hi^2) * 18 * C₂ * ENNReal.ofReal (ρ^2) * amp^2 := by
  norm_num [Finset.sum_range_succ, Real.rpow_neg_one]
  have hA : ENNReal.ofReal (width^2 * σ⁻¹) ≤ ENNReal.ofReal (hi^2 * σ⁻¹) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hWidth (inv_nonneg.mpr hs.le))
  have hB := ENNReal.ofReal_le_ofReal hWidth
  have hOne : ENNReal.ofReal ρ * (ENNReal.ofReal (width^2 * σ⁻¹) * amp * 3 * row 1) ≤
      ENNReal.ofReal (hi^2 * σ⁻¹) * 3 * C₁ * ENNReal.ofReal ρ * amp := by
    exact (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' hA le_rfl) le_rfl) h₁)).trans_eq
      (by ac_rfl)
  have hTwo : ENNReal.ofReal (ρ^2) * (ENNReal.ofReal (width^2) * 2 * amp^2 * 9 * row 2) ≤
      ENNReal.ofReal (hi^2) * 18 * C₂ * ENNReal.ofReal (ρ^2) * amp^2 := by
    refine (mul_le_mul' le_rfl
      (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hB le_rfl) le_rfl) le_rfl) h₂)).trans_eq ?_
    calc
      _ = ENNReal.ofReal (hi^2) * (2 * 9) * C₂ * ENNReal.ofReal (ρ^2) * amp^2 := by ac_rfl
      _ = _ := by norm_num
  exact add_le_add hOne hTwo

/-- Both source orders use one spatial reserve chosen before the degree
price. The separate powers of the source amplitude allow a common rescaling
after the Item 5 degree price has been fixed. -/
theorem routeBSelected_initialSourceMass_of_compactUV_of_sampleRate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    {lo hi bWide : ℝ} (hlo : 0 < lo) (hbWide : 0 < bWide) (hbπ : 2*bWide < Real.pi) :
    ∀ (η : ℝ), 0 < η →
    2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose →
    2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose →
    2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose →
    2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose →
    2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose →
    ∀ (u τ : ℝ), 0 < u → 0 < τ →
    τ ≤ min (jetCircularSampling_row_bound.choose_spec.choose * Real.sqrt (min s.val bWide) / 4)
      (η / Real.sqrt (max 1 (8 * support / s.val))) →
    (∀ κ : ℝ, κ ≤ u → 12*κ*Real.sqrt (s.val / 2) ≤ 2*τ) →
    ∀ {κ d : ℝ}, 0 ≤ κ → κ ≤ u → 0 < d →
      ∃ γ > 0, ∃ B₁ B₂ : ℝ≥0∞, B₁ ≠ ⊤ ∧ B₂ ≠ ⊤ ∧
        ∀ i : W.weights × DressedSourceParameter s.val b,
          let D := packet7C3SelectedChart P i
          let A := movingNativeChart (P.O i.1 i.2)
          let σ := infraredScale D.shell 0
          let width := packet7InitialRadius D / 2
          ∀ (_ : width ∈ Icc lo hi) (V : RouteBReferenceOrders) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
            (hfin : ∀ f m hf χ α, (∑' r,
              (((g : ℂ) / (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
          ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
          ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 →
          (∀ f m hf χ α r, ∀ᵐ x ∂(V f m hf χ α r).variation, x (.inl ⟨0, by omega⟩) = 0) →
          (∀ f m hf χ α r E,
            ViaUV D 0 (fun L hL M =>
              let hT := mul_pos (packet7C3PositionScale_pos D) hL
              letI : Fact (0 < width * L) := ⟨hT⟩
              nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
                ⟨1, by norm_num⟩ 0 M r χ α (.inl ⟨0, by omega⟩) E) (V f m hf χ α r E)) →
          ∀ (amp : ℝ≥0∞) (ρ : ℝ),
          (∀ l (t : Bool),
            ‖c l (referenceLatticeOrientedFlavor D (if t then 0 else 1)) /
              ((σ : ℂ) * packet9InitialDensity D g (if t then 1 else -1))‖ₑ ≤ amp) →
          item5EndpointMass (Item5Expansion.positiveWords
            (packet8RouteBReferencePhaseZeroTaylorRun A bWide g c V hfin).initial) κ d σ ρ ≤
            B₁ * ENNReal.ofReal ρ * amp + B₂ * ENNReal.ofReal (ρ^2) * amp^2 := by
  let K := Icc lo hi
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hw => hlo.trans_le hw.1
  intro η hη hshell htf htt hbf hbt u τ hu hτ hτcap hrate κ d hκ hκcap hd
  have h₁ := routeBSelected_sampledSourceRows_of_compactUV_of_exponent_and_sampleRate P K hK hpos
    lo bWide hlo hbWide hbπ 1 η hη hshell htf htt hbf hbt τ hτ hτcap
  have h₂ := routeBSelected_sampledSourceRows_of_compactUV_of_exponent_and_sampleRate P K hK hpos
    lo bWide hlo hbWide hbπ 2 η hη hshell htf htt hbf hbt τ hτ hτcap
  let σ₀ := s.val / 2
  have hs : 0 < σ₀ := half_pos s.property
  obtain ⟨γ₁, hγ₁, C₁, hC₁, H₁⟩ := h₁ d hd
  obtain ⟨γ₂, hγ₂, C₂, hC₂, H₂⟩ := h₂ d hd
  let B₁ := ENNReal.ofReal (hi^2 * σ₀⁻¹) * (3 : ℝ≥0∞) * C₁
  let B₂ := ENNReal.ofReal (hi^2) * (18 : ℝ≥0∞) * C₂
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, B₁, B₂,
    ENNReal.mul_ne_top (by finiteness) hC₁, ENNReal.mul_ne_top (by finiteness) hC₂, ?_⟩
  intro i D A σ width hw V g c hfin hg hq hPin hUV amp ρ hAmp
  have hσ : σ = σ₀ := packet7W4_selectedChart_infraredScale_zero P i
  have hRate : 12*κ*Real.sqrt σ ≤ 2*τ := by
    rw [hσ]
    exact hrate κ hκcap
  let U m f hf χ α := routeBReferenceUVMeasure D g V f m hf χ α (hfin f m hf χ α)
  let row (m : ℕ) (t : ℝ) := ∑' f : ℕ, ENNReal.ofReal ((2*d*σ/width)^f) *
    if hf : 2 ≤ f then routeBReferenceSampledSourceRows D bWide t m f hf (U m f hf) else 0
  have hRow (m : ℕ) (t : ℝ) (ht : τ ≤ t) : row m τ ≤ row m t := by
    refine ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl ?_
    split_ifs with hf
    · exact routeBReferenceSampledSourceRows_mono D bWide ht m f hf (U m f hf)
    · rfl
  have hS₁ : row 1 τ ≤ C₁ :=
    H₁ i hw hw.1 V g (fun f hf χ α => hfin f 1 hf χ α)
      (hg.trans (min_le_left ..)) (fun f hf χ α r => hPin f 1 hf χ α r)
      (fun f hf χ α r E => hUV f 1 hf χ α r E)
  have hS₂ : row 2 τ ≤ C₂ :=
    H₂ i hw hw.1 V g (fun f hf χ α => hfin f 2 hf χ α)
      (hg.trans (min_le_right ..)) (fun f hf χ α r => hPin f 2 hf χ α r)
      (fun f hf χ α r E => hUV f 2 hf χ α r E)
  refine (routeBPhaseZeroTaylorRun_initialMass_le_of_sampledRows A bWide g c V hfin
    amp hd.le hκ hq hRate hAmp).trans ?_
  change (∑ m ∈ Finset.range 2, ENNReal.ofReal (ρ^(m+1)) *
    (((ENNReal.ofReal (width^2 * σ^(((m+1 : ℕ) : ℝ)-2)) *
      ((m+1).factorial : ℝ≥0∞) * amp^(m+1)) * 3^(m+1)) * row (m+1) τ)) ≤ _
  have hWidth : width^2 ≤ hi^2 := pow_le_pow_left₀ (hlo.trans_le hw.1).le hw.2 _
  rw [hσ]
  exact routeB_twoSourcePrices_le width hi σ₀ ρ amp C₁ C₂ (fun m => row m τ)
    hWidth hs hS₁ hS₂

end TiltedIsing.Impl.RG.Packet3
