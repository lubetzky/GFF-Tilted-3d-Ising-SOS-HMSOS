-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryCutLine
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledSpanningMass
import TiltedIsing.Impl.Reference.LabelledPeriodSigns
import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedWrap

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters

/-- Each differentiated labelled covariance has the same norm at the
absolute endpoints and at the lifted quotient displacement. -/
theorem wardOrdinaryLabelledCovariance_norm_cellLift
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D/2)*L)] {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) (h k : Fin q) :
    let T := (packet7InitialRadius D/2)*L
    let p := referenceUV_toSquareTorus T (v k - u h)
    ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k‖ =
      ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (fun _ => 0)
        (fun _ => referenceUV_squareCellLift T p) d e h k‖ := by
  intro T p
  let S := v k - u h
  let y := referenceUV_squareCellLift T p
  let z := referenceUV_liftImageIndex T S y
  let C (u v : Fin q → ℝ × ℝ) := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k
  have hS : C u v = C (fun _ => 0) (fun _ => S) := by
    have h₀ := nativeOrdinaryOccurrenceJet_contract_units D g hL j (χ h) (ψ k) (u h) (v k) (d h) (e k)
    have h₁ := nativeOrdinaryOccurrenceJet_contract_units D g hL j (χ h) (ψ k) 0 S (d h) (e k)
    change C u v = _ at h₀
    change C (fun _ => 0) (fun _ => S) = _ at h₁
    rw [h₀, h₁, sub_zero]
  have hy : y = S + referenceUV_imageDisplacement T z :=
    referenceUV_add_image_of_quotient_eq T S y (referenceUV_squareCellLift_quotient T p)
  have hShift := nativeOrdinaryLabelledPlacementCovariance_add_images D g j L Fact.out
    χ ψ (fun _ => 0) (fun _ => S) d e (fun _ => 0) (fun _ => z) h k
  change C (fun _ => 0 + referenceUV_imageDisplacement T 0)
    (fun _ => S + referenceUV_imageDisplacement T z) =
      referenceDensityTorusImageSign 0 * C (fun _ => 0) (fun _ => S) *
      referenceDensityTorusImageSign z at hShift
  have hn (n : ℤ × ℤ) : ‖referenceDensityTorusImageSign n‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  have hZero : referenceUV_imageDisplacement T 0 = 0 := by
    simp [referenceUV_imageDisplacement]
  rw [hZero, zero_add, ← hy] at hShift
  change ‖C u v‖ = ‖C (fun _ => 0) (fun _ => y)‖
  rw [hS, hShift, norm_mul, norm_mul, hn, hn, one_mul, mul_one]

/-- The positioned spanning edge is exactly the weighted quotient
line. This equality keeps the native receiving covariance and uses the
same scaled torus as the retained Steiner weight. -/
theorem wardOrdinaryLabelledCovariance_weighted_eq_quotient
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (R κ : ℝ) (hR : 0 < R)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < R*((packet7InitialRadius D/2)*L))] {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) (h k : Fin q) :
    let T := (packet7InitialRadius D/2)*L
    let p := referenceUV_toSquareTorus T (v k - u h)
    let x := referenceUV_squareCellLift T p
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (referenceUV_toSquareTorus (R*T) (R • u h)) (referenceUV_toSquareTorus (R*T) (R • v k))) *
      ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k‖ₑ =
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) (0 : ℝ × ℝ)) *
      ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ := by
  intro T p x
  have hNorm := wardOrdinaryLabelledCovariance_norm_cellLift D g j hL χ ψ u v d e h k
  have hLeaf := squareCellLift_smul_period R T hR (v k - u h)
  have hDist : dist (referenceUV_toSquareTorus (R*T) (R • u h))
      (referenceUV_toSquareTorus (R*T) (R • v k)) = ‖R • x‖ := by
    rw [dist_comm, dist_eq_norm, ← referencePlanar_toSquareTorus_sub, ← smul_sub,
      ← referenceUV_squareCellLift_norm (R*T) Fact.out, hLeaf]
  simp only [referenceUV_steinerEdgeWeight, hDist, dist_zero_right]
  rw [← ofReal_norm, ← ofReal_norm, hNorm]

/-- The weighted quotient line has a common pointwise and integrated
price. At a fixed displacement the tree pays the additional factor
(R^2) relative to the Haar bound, including differentiated lines. -/
theorem selectedWardOrdinaryQuotientLine_bounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ {L : ℝ}, 1 ≤ R*L → let T := (c/2)*L
        ∀ [Fact (0 < T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (h k : Fin q),
          let n := (d h).length + (e k).length
          n ≤ 4 →
          let F (p : ReferenceUVSquareTorus T) :=
            let x := referenceUV_squareCellLift T p
            ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0) *
              ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ
          Measurable F ∧
          (∀ p, F p ≤ ENNReal.ofReal (B * R^(1+n))) ∧
          (∫⁻ p, F p) ≤ ENNReal.ofReal (B * R^n / R) := by
  obtain ⟨B₀, κ₀, hB₀, hκ₀, hCut⟩ := selectedWardOrdinaryCutLine_weighted_le P
  obtain ⟨B₁, κ₁, hB₁, hκ₁, hHaar⟩ := selectedOrdinaryLabelledPlacement_centralMass_le P
  refine ⟨max B₀ B₁, min κ₀ κ₁, hB₀.trans_le (le_max_left _ _), lt_min hκ₀ hκ₁, ?_⟩
  intro i g j D c R hz L hrL T _ κ hκ hcap q χ ψ d e h k n hn F
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) (by dsimp only [R]; positivity)
  have hR : 0 < R := by dsimp only [R]; positivity
  let H (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0) *
    ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ
  have hH : Measurable H := by
    have hWeight : Measurable (fun x : ℝ × ℝ =>
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0)) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    let points (x : ℝ × ℝ) : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) :=
      (fun _ => 0, fun _ => x)
    have hPoints : Measurable points :=
      measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id)
    exact hWeight.mul
      (((continuous_nativeOrdinaryLabelledPlacementCovariance D g j hL χ ψ d e h k).measurable.comp
        hPoints).enorm)
  refine ⟨hH.comp (referenceUV_squareCellLift_measurable T), ?_, ?_⟩
  · intro p
    let x := referenceUV_squareCellLift T p
    have hx : x - (0 : ℝ × ℝ) ∈ Metric.closedBall 0 ((c/2)*L/2) := by
      rw [sub_zero]
      exact referenceUV_squareCellLift_mem_closedBall T p
    have h := hCut i g j hz hrL κ hκ (hcap.trans (min_le_left _ _)) χ ψ
      (fun _ => 0) (fun _ => x) d e h k hn hx
    simp only [sub_zero] at h
    change H x ≤ _
    unfold H
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold referenceUV_steinerEdgeWeight; positivity)]
    exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · change (∫⁻ p, H (referenceUV_squareCellLift T p)) ≤ _
    rw [(referenceUV_squareCellLift_preserving T).lintegral_comp hH]
    exact (hHaar i g j hz hL κ hκ (hcap.trans (min_le_right _ _)) χ ψ d e h k hn
      (fun _ _ => 0) (fun x _ => x) sub_zero).trans (ENNReal.ofReal_le_ofReal (by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity)) hR.le))

end TiltedIsing.Impl.RG.Weak51.WardMerger
