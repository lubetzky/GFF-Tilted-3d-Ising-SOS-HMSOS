-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagReferencePrescribedUnit
public import TiltedIsing.Impl.RG.RouteBCalibrationReferenceAdmission
import TiltedIsing.Impl.RG.RouteBEndpointRateSampling
import TiltedIsing.Impl.RG.RouteBReferenceMixedSampleUVExplicitFloor
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserveFixedExponent
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit
import all TiltedIsing.Impl.RG.DensityShortLagInitialRatio
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Reference calibration at the canonical receiving rate -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem jointMass_at_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (η : ℝ) (hη : 0 < η)
    (hshell : 2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 one_pos).choose)
    (htf : 2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : 2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∀ a : ℝ, 0 < a → ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (V : RouteBReferenceOrders), V.PinnedViaUV D →
        (∑' f : ℕ, ∑' n : ℕ, ENNReal.ofReal (a^f * b^n) *
          ∑' r : ℕ, ENNReal.ofReal (γ^r) *
            (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
              (fun χ α => V f n hf χ α r) else 0)) ≤ ENNReal.ofReal C := by
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have H := nativeUVC3_planeEndpoint_withSpatialReserve_on_compact_of_exponent
    K hK hpos top η hη hshell htf htt hbf hbt
  intro a ha
  obtain ⟨b,hb,γ,hγ,C,hC,F,hF,hMass⟩ := H a ha
  refine ⟨b,hb,γ,hγ,C,hC,?_⟩
  intro D hw V hV
  let w : K := ⟨_,hw⟩
  have hEq f n (hf : 2 ≤ f) (χ : Fin n → Bool) (α : Fin f → Bool × Bool) r :
      V f n hf χ α r = F f n hf χ α w r := by
    obtain ⟨U,A,δ,hA,hδ,hCut,hVol,_⟩ := hF f n hf χ α
    ext E _
    have h := routeB_nativeUVOrder_viaUV_of_compactLimits D χ α (.inl ⟨0, by omega⟩)
      (U w) (F f n hf χ α w) A δ hA hδ (hCut w)
      (fun n ε hε => (hVol n ε hε).mono fun _ hL => hL w) top r E
    exact tendsto_nhds_unique ((hV f n hf χ α r).2 E).2 h.2
  simpa only [hEq] using (hMass w).1

private theorem sampledSourceRows_at_exponent
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (wFloor bWide : ℝ) (hwFloor : 0 < wFloor) (hbWide : 0 < bWide) (hbπ : 2*bWide < Real.pi)
    (η : ℝ) (hη : 0 < η)
    (hshell : 2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 one_pos).choose)
    (htf : 2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : 2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose)
    (τ : ℝ) (hτ : 0 < τ)
    (hτcap : τ ≤ min (jetCircularSampling_row_bound.choose_spec.choose *
      Real.sqrt (min s.val bWide) / 4) (η / Real.sqrt (max 1 (8 * support / s.val)))) :
    ∀ d : ℝ, 0 < d → ∃ γ > 0, ∃ M H : ℝ≥0∞, M ≠ ⊤ ∧ H ≠ ⊤ ∧ ∀ m : ℕ,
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
  have hUV := jointMass_at_exponent K hK hpos η hη hshell htf htt hbf hbt
  obtain ⟨B, hB, hSample⟩ :=
    routeBReferenceUVMeasure_mixedSample_weighted_le_of_explicit_floor floor η L
      (lt_min s.property hbWide) hη (le_max_left ..)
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
      τ hτ.le hτcap f m hf g V χ α (hfin f hf χ α) (fun r => (hLimit f m hf χ α r).1)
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

/-- At every positive rate below the canonical Item 5 spatial ceiling,
the positively scaled reference run is admissible at the prescribed
receiving degree and activity cap. The UV coupling bound precedes all
source orders and all selected charts. -/
theorem packet9RouteBSelected_referenceAdmission_at_canonicalPrices
    (sp q iPrice gPrice : P188.Pos) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W sp.val s b)
    (hs : s.val ≤ (packet8RouteBReferenceCompactScaleCap sp hPrinted).val)
    (hsCurv : s.val ≤ (routeB_curvatureShells_on_compactNativeCharts
      sp.val sp.property).choose_spec.choose)
    (hs₁ : s.val / 2 ≤ 1) :
    let prices := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q iPrice gPrice
    ∀ {κ d ε : ℝ}, 0 < κ → κ ≤ prices.2.2.val → 0 < d → 0 < ε →
      ∃ δ r : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < r →
          let A := movingNativeChart (P.O i.1 i.2)
          let D := packet7C3SelectedChart P i
          ∃ V : RouteBReferenceOrders, V.PinnedViaUV D ∧ ∃ hfin, ∀ (c : Fin 3 → Fin 2 → ℂ),
            (∃ M ≥ 0, ∀ j e v, ‖c e v * packet7C3Density D g j
              (packet7C3Chirality (referenceLatticeOrientedFlavor D v))‖ ≤ M) →
            ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ scale →
              ∀ j, ((packet9RouteBReferenceAllOrderRun A 1 g c V hfin).routeBAllOrderScale ell).Admissible
                κ d 1 1 1 1 prices.1.val prices.2.1.val 1 δ 0 j := by
  intro prices
  let wFloor := s.val / (4 * (1 + b*s.val))
  let K := Icc wFloor (1/2)
  have hlo : 0 < wFloor := by dsimp [wFloor]; positivity [P.hb, s.property]
  have hpos : K ⊆ Ioi 0 := fun _ h => hlo.trans_le h.1
  have hπ : 2 * (1 : ℝ) < Real.pi := by linarith only [Real.pi_gt_three]
  let u := (packet8RouteBEndpointRate sp).val
  let τ := 6 * u * Real.sqrt (s.val / 2)
  have hu : 0 < u := (packet8RouteBEndpointRate sp).property
  obtain ⟨η, hη, hshell, htf, htt, hbf, hbt, hCap⟩ := packet8RouteBEndpointRate_sampling sp
  obtain ⟨hτ, hτcap, hRateAt⟩ := routeB_scaledSamplingCaps sp.val s.val u
    jetCircularSampling_row_bound.choose_spec.choose η s.property hs₁ hu hCap
  have hSample := sampledSourceRows_at_exponent P K isCompact_Icc hpos wFloor 1 hlo one_pos hπ
    η hη hshell htf htt hbf hbt τ hτ hτcap
  have hPriceU : prices.2.2.val ≤ u := by
    dsimp only [prices, packet8RouteBItem5PricesAt]
    exact (min_le_right ..).trans (min_le_right ..)
  intro κ d ε hκ hκle hd hε
  obtain ⟨γ, hγ, M, H, hM, hH, hUV⟩ := hSample d hd
  obtain ⟨δ, r, hδ, hδε, hr, V, hRows⟩ :=
    routeBSelected_referenceUnitRows_at_prescribedPrices_of_proposition10
      sp q iPrice gPrice hPrinted P hs hsCurv hs₁ hκ hκle hd hε
  obtain ⟨rZ, BZ, hrZ, hBZ, hRatioAt⟩ := shortLag_initialRatio_le_at_chart P
  let rRatio := min rZ ((1/201) / BZ)
  have hrRatio : 0 < rRatio := lt_min hrZ (div_pos (by norm_num) hBZ)
  refine ⟨δ, min r (min (γ * s.val^2) rRatio), hδ, hδε,
    lt_min hr (lt_min (mul_pos hγ (pow_pos s.property 2)) hrRatio), ?_⟩
  intro i g hg A D
  have hw : packet7InitialRadius D / 2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  obtain ⟨hPinned, hAt⟩ := hRows i hw
  obtain ⟨hfin, _, _, hOrd⟩ := hAt g (hg.trans_le (min_le_left ..))
  refine ⟨V ⟨_, hw⟩, hPinned, hfin, ?_⟩
  intro c hDensity
  have hgRatio := hg.trans_le ((min_le_right r _).trans (min_le_right (γ * s.val^2) rRatio))
  have hgBall : (g : ℂ) ∈ ball 0 rZ := by
    rw [mem_ball_zero_iff, Complex.norm_real]
    exact hgRatio.trans_le (min_le_left ..)
  have hgDiv : ‖g‖ < (1/201) / BZ := hgRatio.trans_le (min_le_right ..)
  have hZ : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ 1/201 := by
    refine (hRatioAt i g hgBall).trans ?_
    rw [Complex.norm_real, mul_comm]
    exact ((lt_div_iff₀ hBZ).mp hgDiv).le
  have hInv : ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hZ).trans (by norm_num)
  obtain ⟨Msrc, hMsrc, hContacts⟩ := hDensity
  let σ := infraredScale D.shell 0
  have hσ : σ = s.val / 2 := packet7W4_selectedChart_infraredScale_zero P i
  have hσpos : 0 < σ := hσ ▸ half_pos s.property
  have hRate : 12 * κ * Real.sqrt σ ≤ 2 * τ := by
    rw [hσ]
    exact hRateAt κ (hκle.trans hPriceU)
  have hDet := packet7W4_selectedChart_discriminant_ge P i
  have hDetPos : 0 < (packet7C3Parameters D).discriminant := (pow_pos s.property 2).trans_le hDet
  have hRatio : ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ := by
    simp only [norm_div, Complex.norm_real]
    rw [Real.norm_of_nonneg hDetPos.le]
    exact (div_le_iff₀ hDetPos).mpr ((hg.trans_le ((min_le_right r _).trans (min_le_left (γ * s.val^2) rRatio))).le.trans
      (mul_le_mul_of_nonneg_left hDet hγ.le))
  let amp (l : Fin 3) (t : Bool) :=
    ‖(-c) l (referenceLatticeOrientedFlavor D (if t then 0 else 1)) /
      ((σ : ℂ) * packet9InitialDensity D g (if t then 1 else -1))‖ₑ
  let C := ∑ l, ∑ t, amp l t
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => enorm_ne_top
  have hAmp l t : amp l t ≤ C := calc
    _ ≤ ∑ t : Bool, amp l t :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ t)
    _ ≤ C := Finset.single_le_sum (f := fun l : Fin 3 => ∑ t : Bool, amp l t)
      (fun _ _ => zero_le) (Finset.mem_univ l)
  obtain ⟨rSource, hrSource, hEnd⟩ :=
    packet9RouteBReferenceAllOrderTaylorSeed_endpointMass_of_geometric A 1 g (-c)
      (V ⟨_, hw⟩) hfin hκ.le hd.le C M H hC hM hH hInv hRate hAmp
      (fun m => hUV m i hw hw.1 (V ⟨_, hw⟩) g (fun f hf χ α => hfin f m hf χ α) hRatio hPinned)
  exact packet9RouteBReference_admission_of_sourceFree_and_finiteEndpoint A 1 g c
    (V ⟨_, hw⟩) hfin hPinned hd.le one_pos one_pos one_pos hMsrc hrSource hOrd hContacts hEnd

end TiltedIsing.Impl.RG.Packet3
