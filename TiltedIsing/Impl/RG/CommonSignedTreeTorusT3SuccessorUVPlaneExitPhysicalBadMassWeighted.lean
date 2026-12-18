-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOriginalPlaneChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalPatternReach
import Mathlib.Tactic

/-! # The weighted reserve on a general mask of original fast addresses

The reserved mass at parameter `c₁` of the addresses in a mask `bad` on which `R ≤ length`
carries at most `exp (-c₂ sqrt (s R))` times the all-marks bound at parameter `c₁ + c₂`. This is
`physicalT3_uvOriginalPlaneChild_badMass_le` with the exponential length weight kept on the
left-hand side, as required by the nested datum engine. The original text follows.

# The reserve on a general mask of original fast addresses

A mask `bad` of original fast addresses on which `R` is at most `UVPlaneFastRawAddress.length`
(for every nonzero-weight address whose legs satisfy the predicate `leg`) carries at most
`exp (-c sqrt (s R))` times the reserved mass. This is `physicalT3_uvOriginalPlaneChild_farMass_le`
with the far mask replaced by an arbitrary mask carrying the length hypothesis; far primitives and
oversize primitives are the two instances. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

/-- **General bad mask, weighted.** All binders are those of
`physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks`, plus `0 ≤ c` and a mask `bad`
with the length hypothesis. -/
theorem physicalT3_uvOriginalPlaneChild_badMassWeighted_le
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n d m : ℕ} (hm : 0 < m) (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (pivot : Fin m) (pin : Pt) {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    {t : ℝ} (ht : 0 < t) (κ s c₁ c₂ : ℝ) (hs : 0 < s) (hc₂ : 0 ≤ c₂) (cap : ℝ≥0∞)
    (hCap : ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp ((c₁ + c₂) * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (R : ℝ) (leg : (Fin m → JetLeg × Pt) → Prop)
    (bad : UVPlaneFastRawAddress A O d → Prop) :
    let S := uvPlaneSupportSites sites
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    let compCap := if m = 2 then ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*(l.magnitude : ℝ)) else 0
    let C := fun i j => fast (site i - site j)
    let wave := uvUnaryPlaneWindowEmit (d := d) site sites u emit
    let amp P := vacuumPlanarAllocatedAmplitude D β ξ weights P []
    (∀ v : Fin m → JetLeg × Pt, leg v →
      ∀ h : UVPlaneFastRawAddress A O d, bad h →
        h.weight C loc wave amp S J [] m (Prod.fst ∘ v) (Prod.snd ∘ v) ≠ 0 →
        R ≤ UVPlaneFastRawAddress.length S h) →
    (∑' v : {v : Fin m → JetLeg × Pt // (v pivot).2 = pin},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val) * jetPositionWeight κ s (Prod.snd ∘ v.val)) *
        ∑ h : UVPlaneFastRawAddress A O d,
          if leg v.val ∧
              bad h then
            ENNReal.ofReal (Real.exp (c₁ * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) *
              ‖h.weight C loc wave amp S J [] m (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ
          else 0) ≤
      ENNReal.ofReal (Real.exp (-c₂ * Real.sqrt (s * R))) *
        (((m.factorial : ℝ≥0∞) * cap + compCap) / ENNReal.ofReal (t^m)) := by
  classical
  intro S l J compCap C wave amp hbad
  let keep : (Fin m → JetLeg × Pt) → UVPlaneFastRawAddress A O d → Prop := fun v h =>
    leg v ∧ bad h
  have hchild := physicalT3_uvOriginalPlaneChild_pinnedReservedMass_le_of_allMarks D β ξ weights
    (d := d) (p := p) hm fast emit site loc sites u A O hsite pivot pin y ht κ s (c₁ + c₂) hs cap hCap keep
  simp only at hchild
  have hterm (v : Fin m → JetLeg × Pt) (h : UVPlaneFastRawAddress A O d) :
      (if keep v h then
        ENNReal.ofReal (Real.exp (c₁ * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) *
          ‖h.weight C loc wave amp S J [] m (Prod.fst ∘ v) (Prod.snd ∘ v)‖ₑ else 0) ≤
      ENNReal.ofReal (Real.exp (-c₂ * Real.sqrt (s * R))) *
        (if keep v h then
          ENNReal.ofReal (Real.exp ((c₁ + c₂) * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) *
            ‖h.weight C loc wave amp S J [] m (Prod.fst ∘ v) (Prod.snd ∘ v)‖ₑ else 0) := by
    by_cases hk : keep v h
    · simp only [hk, ite_true]
      by_cases hw0 : h.weight C loc wave amp S J [] m (Prod.fst ∘ v) (Prod.snd ∘ v) = 0
      · simp [hw0]
      · have hlen : R ≤ UVPlaneFastRawAddress.length S h := hbad v hk.1 h hk.2 hw0
        have hsq : Real.sqrt (s * R) ≤ Real.sqrt (s * UVPlaneFastRawAddress.length S h) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlen hs.le)
        have hexp : ENNReal.ofReal (Real.exp (c₁ * Real.sqrt (s * UVPlaneFastRawAddress.length S h))) ≤
            ENNReal.ofReal (Real.exp (-c₂ * Real.sqrt (s * R))) *
              ENNReal.ofReal (Real.exp ((c₁ + c₂) *
                Real.sqrt (s * UVPlaneFastRawAddress.length S h))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hsq hc₂]
        calc _ ≤ (ENNReal.ofReal (Real.exp (-c₂ * Real.sqrt (s * R))) *
              ENNReal.ofReal (Real.exp ((c₁ + c₂) *
                Real.sqrt (s * UVPlaneFastRawAddress.length S h)))) *
              ‖UVPlaneFastRawAddress.weight C loc wave
                amp S J [] m (Prod.fst ∘ v) (Prod.snd ∘ v) h‖ₑ := mul_le_mul_left hexp _
          _ = _ := mul_assoc _ _ _
    · simp [hk]
  refine le_trans ?_ (mul_le_mul_right hchild (ENNReal.ofReal (Real.exp (-c₂ * Real.sqrt (s * R)))))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => ?_
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have hh := hterm v.val h
  by_cases hk : leg v.val ∧
      bad h
  · have hk2 : keep v.val h := hk
    simp only [ite_eq_left hk, ite_eq_left hk2] at hh ⊢
    exact hh
  · have hk2 : ¬ keep v.val h := hk
    simp only [ite_eq_right hk, ite_eq_right hk2, mul_zero, le_refl]

end TiltedIsing.Impl.RG.Packet3
