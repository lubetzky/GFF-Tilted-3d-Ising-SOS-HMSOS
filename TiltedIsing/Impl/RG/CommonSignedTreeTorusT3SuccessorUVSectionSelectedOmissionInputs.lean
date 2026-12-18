-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectionInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalSelectedInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionDecayReserves
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVExternalMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReceivingConstCaps
import Mathlib.Tactic

/-! # Discharge selected omission profile inputs caps -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

theorem uvReceivingColumnConst_le_three_of_compensatorNorm
    (P : PhysicalDispersionSetup) (hs0 : P.s0.val ≤ 1) {c₁ b : ℝ}
    (hc₁ : 0 < c₁) (hb : 0 ≤ b)
    (hy : ‖P.y‖ ≤ b * P.s0.val)
    (hbCap : b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁)) :
    uvReceivingColumnConst c₁ P.s0.val (6 * b * P.s0.val) (12 * b * P.s0.val) ≤ 3 := by
  let s := P.s0.val
  let N := (Fintype.card JetMultiIndex : ℝ)
  have hs : 0 < s := P.s0.property
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨JetMultiIndex.zero⟩)
  have hprod : b * (N * c₁) ≤ 1 / 256 := by
    apply (le_div_iff₀ (by positivity : 0 < 256 * N * c₁)).mp at hbCap
    nlinarith [hbCap]
  have hmass := uvPrincipalCompensatorCoefficient_mass_le P hs0
  have hsingle (w : Fin 2) (a : Option (Fin 2)) :
      ‖lastMode_compensatingJetCoefficient P w a‖ ≤
        ∑ k : Fin 2 × Option (Fin 2),
          ‖lastMode_compensatingJetCoefficient P k.1 k.2‖ := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun k : Fin 2 × Option (Fin 2) =>
        ‖lastMode_compensatingJetCoefficient P k.1 k.2‖)
      (fun k hk => norm_nonneg _) (Finset.mem_univ (w, a))
  have hcoeff (w : Fin 2) (a : Option (Fin 2)) :
      ‖lastMode_compensatingJetCoefficient P w a‖ ≤ 6 * (b * s) := by
    calc
      _ ≤ ∑ k : Fin 2 × Option (Fin 2),
            ‖lastMode_compensatingJetCoefficient P k.1 k.2‖ := hsingle w a
      _ ≤ 6 * ‖P.y‖ := hmass
      _ ≤ 6 * (b * s) := mul_le_mul_of_nonneg_left hy (by norm_num)
  have hκ₀ : 6 * b * s = 6 * (b * s) := by ring
  have hκ₁ : 12 * b * s = 12 * (b * s) := by ring
  have hdenPart : 2 * (N * (c₁ / s)) *
      (6 * b * s + s * (12 * b * s)) ≤ 9 / 64 := by
    rw [hκ₀, hκ₁]
    have hinner : 6 * (b * s) + s * (12 * (b * s)) ≤ 18 * (b * s) := by
      have hsSq : s ^ 2 ≤ s := by nlinarith [hs0]
      nlinarith [mul_nonneg hb hs.le]
    calc
      _ ≤ 2 * (N * (c₁ / s)) * (18 * (b * s)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 36 * (b * (N * c₁)) := by field_simp [hs.ne']; ring
      _ ≤ 9 / 64 := by nlinarith [hprod]
  have hnumPart : 2 * (N * (c₁ / s)) *
      (6 * b * s + 12 * b * s) ≤ 9 / 64 := by
    rw [hκ₀, hκ₁]
    calc
      _ = 2 * (N * (c₁ / s)) * (18 * (b * s)) := by ring
      _ = 36 * (b * (N * c₁)) := by field_simp [hs.ne']; ring
      _ ≤ 9 / 64 := by nlinarith [hprod]
  have hq : 2 * (N * (c₁ / s)) * (6 * b * s + s * (12 * b * s)) < 1 := by
    linarith [hdenPart]
  have hnum : 1 + 2 * (N * (c₁ / s)) * (6 * b * s + 12 * b * s) ≤ 73 / 64 := by
    linarith [hnumPart]
  have hden : 55 / 64 ≤
      1 - 2 * (N * (c₁ / s)) * (6 * b * s + s * (12 * b * s)) := by
    linarith [hdenPart]
  have hratio :
      (1 + 2 * (N * (c₁ / s)) * (6 * b * s + 12 * b * s)) /
        (1 - 2 * (N * (c₁ / s)) * (6 * b * s + s * (12 * b * s))) ≤
          (73 : ℝ) / 55 := by
    apply (div_le_iff₀ (by positivity :
      0 < 1 - 2 * (N * (c₁ / s)) * (6 * b * s + s * (12 * b * s)))).2
    nlinarith [hnum, hden]
  unfold uvReceivingColumnConst
  change 2 * ((1 + 2 * (N * (c₁ / s)) *
    (6 * b * s + 12 * b * s)) /
      (1 - 2 * (N * (c₁ / s)) * (6 * b * s + s * (12 * b * s)))) ≤ 3
  calc
    _ ≤ 2 * ((73 : ℝ) / 55) := mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ 3 := by norm_num

structure S8LongNativeSelectedOmissionCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {β : ℝ} {Nseed : ℕ}
    (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
      S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val)
    (Nsite : ℕ) : Prop where
  siteBudget : UVSectionLongNativeSiteBudget d (pressure.val / 16) C.Msite
    (pressure.val / 4) C.Bsite
  stencilCaps : UVSectionLongNativeStencilCaps d Nsite lo (pressure.val / 16)
    S.H.property hlo (by positivity [pressure.property])
  fastSampleMass : UVSectionLongNativeFastSampleMassCap d C.Msite
  fastLineData : UVSectionLongNativeFastLineData d C.κline C.Ci C.Cg C.Mline
  externalRate : UVSectionLongNativeExternalRate d
  weightedLegRate : UVSectionLongNativeWeightedLegRateCap d
    (8 * Real.sqrt 3 * S.H.val * S.κ.val)
  fastLineNorm : UVSectionLongNativeFastLineNormCap d C.κline C.Mline
  weightedLegCap : (∑' z : QuotientHexVertex (rgPeriodLattice d.T.basis),
    uvWeightedLeg d.G d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
      (d.receiverRadius d.hReceiverPoint) (8 * Real.sqrt 3 * S.H.val * S.κ.val)
      (S.s.val / 2) 1 (fun z => uvSectionOwnerDist d.T 0 z.1) z) ≤
    ENNReal.ofReal C.legBound

/-- The cold-denominator margin for the all-orders selected family estimate. -/
abbrev S8LongNativeOmissionDenominatorSmall
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    {N : ℕ} {lo : ℝ} {hlo : 0 < lo}
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo) (β : ℝ) : Prop :=
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val;
  let sc := S.s.val / 2;
  let η := pressure.val / 16;
  let v := pressure.val / 32;
  let L := C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / sc);
  let E := Real.exp (a ^ 2 * sc / (2 * η));
  4 * ((32 * Real.exp 4 * L) * (E * C.Bsite) / v) *
    coefficientRgMovingScale S.Cd.val S.cd.val β ≤ (1 / 2 : ℝ)

/- The family's root profile has a denominator margin tending to one. This pointwise producer
uses the member caps from the selected family record and emits the carrier profile at the
same receiver tuple and chart parameters as the omission assembler. -/
structure S8SelectedLongNativeCarrierProfileAtDatum
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {β : ℝ} {Nseed : ℕ}
    (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
      S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val) : Prop where
  profile : ∀ slot : (∀ j : Σ k : ℕ, UVSmallTupleCarrier (F.D.slice β)
      d.T k, Fin j.2.2.val.degree),
    uvSectionNativeOmissionCarrierProfile β d.toPhysicalDatum.ξ
      d.toPhysicalDatum.hT d.toPhysicalDatum.G d.toPhysicalDatum.nativeIx
      (S.P.cut d.toPhysicalDatum.i)
      d.toPhysicalDatum.receivingRadius
      (4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound)
      (8 * Real.sqrt 3 * S.H.val * S.κ.val) (S.s.val / 2) 0
      d.toPhysicalDatum.frame
      (S.P.O d.toPhysicalDatum.i d.toPhysicalDatum.y)
      slot (ENNReal.ofReal
        (2 * Real.exp (((8 * Real.sqrt 3 * S.H.val * S.κ.val)^2 * (S.s.val / 2) /
          (2 * (pressure.val / 16)))) * C.Bsite * C.legBound *
          coefficientRgMovingScale S.Cd.val S.cd.val β))

/- Remaining selected controls and the exceptional profile are assembled below. -/

end TiltedIsing.Impl.RG.Packet3

