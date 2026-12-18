-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2RunningPairing
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ReferenceReserve
import TiltedIsing.Impl.RG.JetKernelOriginReadoutBound
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Guards for the generated two-shell action at a fixed compensation cap -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

private theorem quartic_le_of_normAt {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {κ ρ s x : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hx : 0 ≤ x)
    (hK : K.normAt κ ρ s ≤ ENNReal.ofReal x) :
    ‖(K.localReadout s).quartic‖ ≤ (24 * ρ⁻¹^4)*x := by
  have hFinite : K.FiniteAt κ ρ s := hK.trans_lt ENNReal.ofReal_lt_top
  have h := hFinite.localReadout_quartic_bound hκ hρ hs
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
  rw [ENNReal.toReal_ofReal hx] at h'
  rw [show (24 * ρ⁻¹^4)*x = 24*x/ρ^4 by rw [inv_pow]; ring]
  apply (le_div_iff₀ (by positivity : 0 < ρ^4)).mpr
  nlinarith only [h, h']

private theorem twoActionGuardsOnChart
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    {κ κPair ρ c₁ cΓ K r ηS ηR x : ℝ}
    (hκ : 0 ≤ κ) (hκle : κ ≤ κPair) (hρ' : 0 < ρ) (hK : 0 < K)
    (hηS : 0 < ηS) (hηR : 0 < ηR) (hη96 : ηR ≤ 1/96) (hx : 0 ≤ x)
    (hSmall : (c₁/cΓ)*x ≤ 1)
    (hOne : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1)
    (hReserve : ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 →
      (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1)
    (hReference : ∀ (j : ℕ) (quartic ratio : Fin (j+1) → ℂ) (e : ℝ),
      0 ≤ e → e ≤ r → (∀ i, ‖quartic i‖ ≤ e) → (∀ i, ‖ratio i‖ ≤ ηR) →
        ‖physicalT2ReferenceScalar A j quartic ratio‖ ≤ K*e) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let E := 6 + 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ / ρ)^2
    let F := 24*ρ⁻¹^4
    let L := K*F
    let B := F*(1+4*E)
    let η := min ηS ηR
    0 < E → 0 < F → F ≤ B → 4*(F*E) ≤ B → B*x ≤ r → K*(B*x) ≤ η →
    (∀ j, (∀ i, ‖((PhysicalT2BulkHistory.state A V j).1 i).2‖ ≤ ηS) →
      SourceRGShellBounds D j κPair c₁ cΓ (g j)) →
    V.normAt κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal x →
    (∀ j < 2, SourceRGShellBounds D j κPair c₁ cΓ (g j)) ∧
    (∀ j < 2, ‖H.normalization j - 1‖ ≤ 1/96 ∧
      (2 * ‖H.normalization j‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1) ∧
    ‖H.normalization 0 - 1‖ ≤ L*x := by
  intro D g H E F L B η hE hF hFB hEB hrBound hηBound hPair hV
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V
  let z (j : ℕ) := KernelChart.z (u j).1
  let t := infraredScale D.shell
  have ht (j : ℕ) : 0 < t j := div_pos D.shell.dStar.property (by positivity)
  have hGen (j : ℕ) : z (j+1) =
      physicalT2ReferenceScalar A j (quarticPrefix (u j).1) (ratioPrefix (u j).1) :=
    KernelChart.referenceAdvance_ratio C _ (u j)
  have hS₀ := hPair 0 (fun k => by change ‖(0 : ℂ)‖ ≤ ηS; simpa using hηS.le)
  obtain ⟨supp, ⟨pair⟩⟩ := hS₀.1
  have hSκ : SourceRGShellBounds D 0 κ c₁ cΓ (g 0) :=
    ⟨⟨supp, ⟨pair.shrinkSpatialExponent hκ hκle⟩⟩, hS₀.2⟩
  have hQ₀ (i : Fin 1) : ‖quarticPrefix (u 0).1 i‖ ≤ F*x :=
    quartic_le_of_normAt V hκ hρ' (ht 0) hx hV
  have hz₁ : ‖z 1‖ ≤ L*x := by
    rw [hGen]
    have h := hReference 0 _ _ (F*x) (by positivity)
      ((mul_le_mul_of_nonneg_right hFB hx).trans hrBound) hQ₀
      (fun _ => by change ‖(0 : ℂ)‖ ≤ ηR; simpa using hηR.le)
    exact h.trans_eq (by dsimp [L]; ring)
  have hz₁η : ‖z 1‖ ≤ η := by
    refine hz₁.trans (?_ : L*x ≤ η)
    rw [show L*x = K*(F*x) by dsimp [L]; ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFB hx) hK.le).trans hηBound
  let ζ := PhysicalT2BulkHistory.divisor A V 0
  have hζ : ‖ζ-1‖ ≤ 1/96 := by
    change ‖1+z 1-1‖ ≤ _
    rw [add_sub_cancel_left]
    exact hz₁η.trans ((min_le_right _ _).trans hη96)
  have hDen : 1/2 ≤ ‖ζ‖ := by
    have h := norm_one_add_ge (x := ζ-1)
    rw [add_comm 1, sub_add_cancel] at h
    linarith only [h,hζ]
  have hR₀ : (PhysicalT2BulkHistory.raw A V 0).normAt κ ρ (t 1) ≤ ENNReal.ofReal (E*x) := by
    have h := physicalT2_normalizedStep_norm_le D g 0 V 1 hρ' hSκ (by simp)
      (by simpa using hOne) hx hSmall hV
    have hInput : PhysicalT2BulkHistory.input A V 0 = V := physicalT2_firstInput A V _
    have hRaw : PhysicalT2BulkHistory.raw A V 0 = sourceRGGaussianStep D g 0 V :=
      (PhysicalT2BulkHistory.raw_eq A V 0).trans
        (congrArg (fun J : JetKernel A.shell.p => sourceRGGaussianStep D g 0 J) hInput)
    have he : (PhysicalT2BulkHistory.raw A V 0).normalize 1 = PhysicalT2BulkHistory.raw A V 0 := by
      apply JetKernel.ext_value
      funext n a p
      simp [JetKernel.normalize]
    have he' : (sourceRGGaussianStep D g 0 V).normalize 1 = PhysicalT2BulkHistory.raw A V 0 :=
      (congrArg (fun J : JetKernel A.shell.p => J.normalize 1) hRaw.symm).trans he
    exact (congrArg (fun J : JetKernel A.shell.p => J.normAt κ ρ (t 1)) he'.symm).trans_le h
  have hQuartic₁ (k : Fin 2) : ‖quarticPrefix (u 1).1 k‖ ≤ B*x := by
    fin_cases k
    · exact (hQ₀ 0).trans (mul_le_mul_of_nonneg_right hFB hx)
    · change ‖((PhysicalT2BulkHistory.raw A V 0).localReadout (t 1)).quartic / ζ^2‖ ≤ _
      rw [norm_div, norm_pow]
      have hDen' : 0 < ‖ζ‖^2 := pow_pos (lt_of_lt_of_le (by norm_num) hDen) _
      have hQuarter : 1/4 ≤ ‖ζ‖^2 := by nlinarith only [hDen, sq_nonneg (‖ζ‖-1/2)]
      have hQ := quartic_le_of_normAt _ hκ hρ' (ht 1) (by positivity) hR₀
      apply (div_le_iff₀ hDen').mpr
      calc
        _ ≤ F*(E*x) := hQ
        _ ≤ B*x*(1/4) := by nlinarith only [mul_le_mul_of_nonneg_right hEB hx]
        _ ≤ _ := mul_le_mul_of_nonneg_left hQuarter (by positivity)
  have hRatio₁ (k : Fin 2) : ‖ratioPrefix (u 1).1 k‖ ≤ η := by
    fin_cases k
    · change ‖(0 : ℂ)‖ ≤ η
      rw [norm_zero]
      exact (lt_min hηS hηR).le
    · exact hz₁η
  have hz₂ : ‖z 2‖ ≤ η := by
    rw [hGen]
    exact (hReference 1 _ _ (B*x) (by positivity) hrBound hQuartic₁
      (fun i => (hRatio₁ i).trans (min_le_right _ _))).trans hηBound
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact hS₀
    · exact hPair 1 (fun i => (hRatio₁ i).trans (min_le_left _ _))
  · intro j hj
    have hNorm : ‖H.normalization j - 1‖ ≤ 1/96 := by
      change ‖1 + z (j+1) - 1‖ ≤ _
      rw [add_sub_cancel_left]
      interval_cases j
      · exact hz₁η.trans ((min_le_right _ _).trans hη96)
      · exact hz₂.trans ((min_le_right _ _).trans hη96)
    exact ⟨hNorm, hReserve _ hNorm⟩
  · change ‖1+z 1-1‖ ≤ _
    simpa only [add_sub_cancel_left] using hz₁

/-- The first two divisors and pairing bounds are controlled by a
norm threshold fixed before the working exponent. Only the quartic is
read to choose the reference ratios. -/
theorem physicalT3_twoActionGuards_of_endpoint (support ρmin : ℝ) (hsupport : 0 < support) :
    ∃ cap κPair ρ c₁ cΓ L U δ : ℝ,
      0 < cap ∧ 0 < κPair ∧ 1 ≤ ρ ∧ ρmin ≤ ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < L ∧ 0 < U ∧ 0 < δ ∧
      ((2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1) ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      let A := movingNativeChart (P.O i y)
      let D := physicalNativeShellChart A
      ∀ (V : JetKernel A.shell.p) (κ x : ℝ), 0 ≤ κ → κ ≤ κPair → 0 ≤ x → x ≤ δ →
        V.normAt κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal x →
        let g := PhysicalT2BulkHistory.shells A V
        let H := PhysicalT2BulkHistory.prescription A V
        (∀ w a, ‖(physicalKernelChart A false).unitJet w a‖ ≤ U) ∧
        (∀ j < 2, SourceRGShellBounds D j κPair c₁ cΓ (g j)) ∧
        (∀ j < 2, ‖H.normalization j - 1‖ ≤ 1/96 ∧
          (2 * ‖H.normalization j‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1) ∧
        ‖H.normalization 0 - 1‖ ≤ L*x
    := by
  obtain ⟨S, ηS, κPair, c₁, cΓ, _, hS, hηS, hκPair, hc₁, hcΓ, _, hPairs⟩ :=
    physicalT2_runningPairingBudgets_of_supportBound support hsupport
  obtain ⟨R, ηR, r, K, U, hR, hηR, hη96, hr, hK, hU, hRef⟩ :=
    physicalT2_referenceMagnitude_of_member support hsupport
  let ρ := max ρmin (100 * Real.sqrt cΓ + 1)
  have hρlarge : 100 * Real.sqrt cΓ + 1 ≤ ρ := le_max_right _ _
  have hρ : 1 ≤ ρ := (show 1 ≤ 100 * Real.sqrt cΓ + 1 by
    linarith only [Real.sqrt_nonneg cΓ]).trans hρlarge
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hGram : 4*(Real.sqrt cΓ / ρ) ≤ 0.18 := by
    rw [← mul_div_assoc, div_le_iff₀ hρ']
    linarith only [hρlarge, Real.sqrt_nonneg cΓ]
  have hReserve (ζ : ℂ) (hζ : ‖ζ-1‖ ≤ 1/96) :
      (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve ζ hζ]
  have hOne : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1 := by
    simpa using hReserve 1 (by simp)
  let E := 6 + 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ / ρ)^2
  have hE : 0 < E := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp [E]
    positivity
  let F := 24*ρ⁻¹^4
  have hF : 0 < F := by dsimp [F]; positivity
  let L := K*F
  let B := F*(1+4*E)
  have hB : 0 < B := by dsimp [B]; positivity
  have hFB : F ≤ B := by dsimp [B]; nlinarith only [mul_pos hF hE]
  have hEB : 4*(F*E) ≤ B := by dsimp [B]; nlinarith only [hF]
  let η := min ηS ηR
  have hη : 0 < η := lt_min hηS hηR
  let δ := min (cΓ/c₁) (min (r/B) (η/(K*B)))
  have hδ : 0 < δ := lt_min (div_pos hcΓ hc₁)
    (lt_min (div_pos hr hB) (div_pos hη (mul_pos hK hB)))
  refine ⟨min S R, κPair, ρ, c₁, cΓ, L, U, δ, lt_min hS hR, hκPair, hρ, le_max_left _ _,
    hc₁, hcΓ, mul_pos hK hF, hU, hδ, hOne, ?_⟩
  intro W s b P hs i y A D V κ x hκ hκle hx hxδ hV g H
  have hSmall : (c₁/cΓ)*x ≤ 1 := by
    calc
      _ ≤ (c₁/cΓ)*(cΓ/c₁) :=
        mul_le_mul_of_nonneg_left (hxδ.trans (min_le_left _ _)) (by positivity)
      _ = 1 := by field_simp
  have hrBound : B*x ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (hxδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηBound : K*(B*x) ≤ η := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hK hB)).mp
      (hxδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hUnit, hReference⟩ := hRef W s b P (hs.trans (min_le_right _ _)) i y
  have hPair (j : ℕ) (hj : ∀ k, ‖((PhysicalT2BulkHistory.state A V j).1 k).2‖ ≤ ηS) :
      SourceRGShellBounds D j κPair c₁ cΓ (g j) :=
    (hPairs i.val (P.fast i) rfl (P.support_eq i).le (hs.trans (min_le_left _ _))
      y (P.O i y) (P.chart i y) j (PhysicalT2BulkHistory.state A V j).1 hj).1
  exact ⟨hUnit, twoActionGuardsOnChart A V hκ hκle hρ' hK hηS hηR hη96 hx hSmall
    hOne hReserve hReference hE hF hFB hEB hrBound hηBound hPair hV⟩

end TiltedIsing.Impl.RG.Packet3

