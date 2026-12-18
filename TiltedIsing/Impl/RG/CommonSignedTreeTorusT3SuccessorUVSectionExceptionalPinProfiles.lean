-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionOmissionDegreeBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberOmissionProfiles
import Mathlib.Tactic

/-! # Exceptional omission profiles from selected all-input pin caps -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    (∅ : Finset CoefficientRgEdge)

/-- The pinned physical row bound with the selected receiving-column scale. -/
@[expose] abbrev S8ExceptionalRowPinCap {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) (A : ℝ) : Prop :=
  ∀ {k n : ℕ} (i : Fin (n+2)) (h : UVNativeFieldHistory d.T k)
      (e : n+2 = physicalT3OuterEmittedDegree h.val),
    uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
      (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h ≤
    ENNReal.ofReal
      (‖physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist
          (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y)
            (P.cut d.i) d.receivingRadius d.G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
          ((uvFieldHistoryTupleEquiv d.T k h).2.assign (n := 1) (fun _ => 0))
          Fin.elim0‖ *
        (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          d.receivingRadius
          ((uvFieldHistoryTupleEquiv d.T k h).2.emitter
            (Fin.cast ((uvFieldHistoryTupleEquiv_degree h).trans e.symm).symm i)).2 *
          A^(n+1)))

/-- The all-input BBF pin estimate with a degree weight and the moving-scale budget. -/
@[expose] abbrev S8ExceptionalTuplePinCap {F : RGAdmissible (ℝ × ℝ)}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) (η A : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ n
    (slot : ∀ (k : ℕ) (Q : Fin (k+1) → TorusFirstTreesInput d.T J[d.T]),
      (h : {h : UVNativeTupleHistory Q // 0 < h.degree}) → Fin h.val.degree),
    (∑' k : ℕ, ∑' Q : Fin (k+1) → TorusFirstTreesInput d.T J[d.T],
      ∑' h : {h : UVNativeTupleHistory Q // 0 < h.degree},
        ((∏ l : Fin (k+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (Q l)))) *
          ENNReal.ofReal (A^h.val.degree)) *
          ‖physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist
            (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y)
              (P.cut d.i) d.receivingRadius d.G.sites 0)
            (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
            (h.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ *
          ENNReal.ofReal
            (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
              d.receivingRadius (h.val.emitter (slot k Q h)).2)) ≤
      ENNReal.ofReal (A * B n)

/-- The selected physical-row and all-input tuple-pin caps imply the exceptional native-history
size profile on every receiver tuple. The resulting degree budget is consumed by the 
selected omission-profile producer. -/
theorem uvSectionS8JointMemberExceptionalProfile_of_selectedPinCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ) {η A t KExc : ℝ}
    (hA : 0 < A) (ht : 0 < t) (hKExc : 0 ≤ KExc)
    (hRow : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      S8ExceptionalRowPinCap (s8DatumOfTuple S x).toPhysicalDatum A)
    (hTuplePin : ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      S8ExceptionalTuplePinCap (s8DatumOfTuple S x).toPhysicalDatum η A
        (fun n => KExc * coefficientRgMovingScale S.Cd S.cd β * (A/t)^(n+2))) :
    ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      let δ := coefficientRgMovingScale S.Cd S.cd β
      ∀ n (i : Fin (n+2)),
        (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
          (∏ l : Fin (j.1+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
            d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
            d.receivingRadius i j.2) ≤
        ENNReal.ofReal (KExc * δ * (A/t)^(n+2)) := by
  filter_upwards [hRow, hTuplePin] with β hRowβ hTuplePinβ
  intro x
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  let δ := coefficientRgMovingScale S.Cd S.cd β
  let B : ℕ → ℝ := fun n => KExc * δ * (A/t)^(n+2)
  have hδ : 0 ≤ δ := by
    dsimp [δ, coefficientRgMovingScale]
    exact mul_nonneg S.Cd.property.le (Real.exp_pos _).le
  have hB : ∀ n, 0 ≤ B n := by
    intro n
    dsimp [B]
    positivity
  have hRow' : S8ExceptionalRowPinCap d A := by
    exact hRowβ x
  have hTuplePin' : S8ExceptionalTuplePinCap d η A B := by
    exact hTuplePinβ x
  have hProfile := uvSectionS8JointMemberOmissionSizeProfile_of_allInputPin
    (d := d) (η := η) (A := A) (B := B) hA hRow' hTuplePin'
  dsimp only
  intro n i
  simpa only [B, δ] using hProfile n i

/-- The exceptional reserve comparison follows from the selected torus floor once that floor
dominates the squared rate threshold. The bound is uniform over all receiver tuples. -/
theorem selectedOmissionExceptionalReserve_of_scaleFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ) {η rate : ℝ}
    (hη : 0 < η) (hrate : 0 ≤ rate)
    (hSeed : (4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ)) :
    ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      let sc := S.s.val / 2
      let N := (d.T.scale : ℝ)
      Real.exp (-((η/2) * ((F.D.slice β).cstar * N))) ≤
        Real.exp (-rate * Real.sqrt (N * sc)) := by
  filter_upwards [] with β
  intro x
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  let sc : ℝ := S.s.val / 2
  let N : ℝ := d.T.scale
  have hsc : 0 < sc := by dsimp [sc]; exact div_pos S.s.property (by norm_num)
  have hN : 0 < N := by
    dsimp [N, d]
    exact_mod_cast x.p.T.scale.2
  have hNfloor : (Nseed : ℝ) ≤ N := by
    dsimp [N, d]
    exact_mod_cast x.p.size
  have hc₀ : 0 < F.D.cstar := F.D.cstar_pos
  have hcβ : F.D.cstar ≤ (F.D.slice β).cstar := F.D.cstar_bound β x.p.hβ
  have hcβpos : 0 < (F.D.slice β).cstar := lt_of_lt_of_le hc₀ hcβ
  have hden : 0 < η^2 * F.D.cstar^2 := by positivity
  have hSeed' : 4 * rate^2 * sc ≤ (η^2 * F.D.cstar^2) * N := by
    have h := (div_le_iff₀ hden).mp (by simpa [sc] using hSeed)
    have h' : 4 * rate^2 * sc ≤ (η^2 * F.D.cstar^2) * (Nseed : ℝ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    calc
      _ = 4 * rate^2 * sc := by ring
      _ ≤ (η^2 * F.D.cstar^2) * (Nseed : ℝ) := h'
      _ ≤ (η^2 * F.D.cstar^2) * N :=
        mul_le_mul_of_nonneg_left hNfloor (by positivity)
  have hcSq : F.D.cstar^2 ≤ (F.D.slice β).cstar^2 := by
    nlinarith [hc₀, hcβ]
  have hSeedβ : 4 * rate^2 * sc ≤
      (η^2 * (F.D.slice β).cstar^2) * N := by
    calc
      _ ≤ (η^2 * F.D.cstar^2) * N := hSeed'
      _ ≤ (η^2 * (F.D.slice β).cstar^2) * N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcSq (sq_nonneg η)) hN.le
  have hscaled : rate * Real.sqrt sc ≤
      (η * (F.D.slice β).cstar / 2) * Real.sqrt N := by
    have hleft : 0 ≤ rate * Real.sqrt sc := mul_nonneg hrate (Real.sqrt_nonneg _)
    have hright : 0 ≤ (η * (F.D.slice β).cstar / 2) * Real.sqrt N := by positivity
    have hleftSq : (rate * Real.sqrt sc)^2 = rate^2 * sc := by
      rw [mul_pow, Real.sq_sqrt hsc.le]
    have hrightSq : ((η * (F.D.slice β).cstar / 2) * Real.sqrt N)^2 =
        (η^2 * (F.D.slice β).cstar^2 / 4) * N := by
      rw [mul_pow, Real.sq_sqrt hN.le]
      ring
    have hsquares : (rate * Real.sqrt sc)^2 ≤
        ((η * (F.D.slice β).cstar / 2) * Real.sqrt N)^2 := by
      rw [hleftSq, hrightSq]
      nlinarith [hSeedβ]
    nlinarith [hsquares]
  have hNroot : Real.sqrt N * Real.sqrt N = N := by
    nlinarith [Real.sq_sqrt hN.le]
  have hroot : Real.sqrt (N * sc) = Real.sqrt N * Real.sqrt sc := by
    rw [Real.sqrt_mul hN.le]
  have hExp : rate * Real.sqrt (N * sc) ≤
      (η / 2) * ((F.D.slice β).cstar * N) := by
    rw [hroot]
    calc
      rate * (Real.sqrt N * Real.sqrt sc) =
          (rate * Real.sqrt sc) * Real.sqrt N := by ring
      _ ≤ ((η * (F.D.slice β).cstar / 2) * Real.sqrt N) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right hscaled (Real.sqrt_nonneg _)
      _ = (η * (F.D.slice β).cstar / 2) * N := by
        calc
          _ = (η * (F.D.slice β).cstar / 2) *
              (Real.sqrt N * Real.sqrt N) := by ring
          _ = _ := by rw [hNroot]
      _ = (η / 2) * ((F.D.slice β).cstar * N) := by ring
  apply Real.exp_le_exp.mpr
  nlinarith [hExp]

end TiltedIsing.Impl.RG.Packet3
