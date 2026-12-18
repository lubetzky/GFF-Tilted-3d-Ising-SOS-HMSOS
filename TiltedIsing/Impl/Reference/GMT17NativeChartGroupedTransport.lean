-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartPairingTransport
public import TiltedIsing.Impl.Reference.GMT17NativeChartReadouts
public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import Mathlib.Tactic

/-! # Finite signed native contraction of folded field probes

The checkerboard map is linear on finite grouped probes. The point
pairing identity therefore also transports the entire partition-masked
Pfaffian, with differences inside the fast slots and the original
external alternating extraction.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- An undifferentiated cell field with a finite displacement stencil. -/
abbrev ChartGroupedField := (Fin 4 × Position) →₀ ℂ

/-- Restore the native physical site and double the Majorana field
at every point of the stencil. -/
noncomputable def chartGroupedFieldLift : ChartGroupedField →ₗ[ℂ] PlaneField :=
  Finsupp.linearCombination ℂ fun a =>
    ∑ γ : Fin 4, chartMajoranaEntry a.1 γ • planeFieldAt (chartCellSite a.1 a.2, γ)

/-- The full skew pairing of point probes in the balanced carrier. -/
noncomputable def chartGroupedPointPairing (D : InfraredShellData) {j : ℕ}
    (h : Hist j) (a b : Fin 4 × Position) : ℂ :=
  let g := ((chartCellCandidate D).pair h).value
  g (chartZeroJetSite a.1 a.2) (chartZeroJetSite b.1 b.2) -
    g (chartZeroJetSite b.1 b.2) (chartZeroJetSite a.1 a.2)

/-- Extend the chart skew pairing bilinearly to grouped probes. -/
noncomputable def chartGroupedPairing (D : InfraredShellData) {j : ℕ}
    (h : Hist j) : ChartGroupedField →ₗ[ℂ] ChartGroupedField →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun a =>
    Finsupp.linearCombination ℂ (chartGroupedPointPairing D h a)

private theorem chartGroupedPairing_point (D : InfraredShellData) {j : ℕ}
    (h : Hist j) (a b : Fin 4 × Position) :
    chartGroupedPairing D h (Finsupp.single a 1) (Finsupp.single b 1) =
      chartGroupedPointPairing D h a b := by
  simp [chartGroupedPairing]

/-- Transport the actual line including all finite field differences.
Both sides use the incoming ratio of the same history. -/
theorem chartGroupedPairing_eq_plane_of_norm_lt_one (D : InfraredShellData) {j : ℕ}
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (F G : ChartGroupedField) :
    chartGroupedPairing D h F G =
      planeFieldCovariance (planeCovariance j (KernelChart.z h))
        (chartGroupedFieldLift F) (chartGroupedFieldLift G) := by
  classical
  let C := planeFieldCovariance (planeCovariance j (KernelChart.z h))
  have hpoint (a b : Fin 4 × Position) :
      chartGroupedPairing D h (Finsupp.single a 1) (Finsupp.single b 1) =
        C (chartGroupedFieldLift (Finsupp.single a 1)) (chartGroupedFieldLift (Finsupp.single b 1)) := by
    rw [chartGroupedPairing_point, chartGroupedPointPairing,
      chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one D h hz]
    simp only [chartGroupedFieldLift, Finsupp.linearCombination_single, one_smul, C,
      map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      planeFieldCovariance_at, chartChargeCovariance, mul_assoc]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro γ _
    apply Finset.sum_congr rfl
    intro δ _
    ring
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F F' ih ih' => simp only [map_add, LinearMap.add_apply, ih, ih']
  | single a u =>
    rw [← Finsupp.smul_single_one a u]
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add G G' ih ih' => simp only [map_add, ih, ih']
    | single b v =>
      rw [← Finsupp.smul_single_one b v]
      simp only [map_smul, hpoint a b, C]

/-- Fixed signed connected contraction in the actual folded pairing.
The probes may contain differences. The equality holds before any
coefficientwise absolute value or infinite sum. -/
theorem chartGroupedConnectedPfaffian_eq_plane_of_norm_lt_one (D : InfraredShellData)
    {j s : ℕ} (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {ι : Type*} (vertex : ι → Fin s) (fast : List ι) (F : ι → ChartGroupedField) :
    planeGroupedConnectedPfaffian (planeCovariance j (KernelChart.z h)) vertex fast
      (chartGroupedFieldLift ∘ F) =
        ∑ P : Finpartition (Finset.univ : Finset (Fin s)),
          (-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ) *
            planePfaffian (fun a b =>
              if P.part (vertex a) = P.part (vertex b) then
                chartGroupedPairing D h (F a) (F b) else 0) fast.length fast := by
  classical
  simp only [planeGroupedConnectedPfaffian, Function.comp_apply,
    ← chartGroupedPairing_eq_plane_of_norm_lt_one D h hz]

/-- The fixed-datum correspondence preserves the selected external wedge.
In this form it applies after the quadratic preparation, with any signed
defect retained as a grouped input to the contraction. -/
theorem chartGroupedSelectedCoefficient_eq_plane_of_norm_lt_one (D : InfraredShellData)
    {j s m : ℕ} (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {ι : Type*} (vertex : ι → Fin s) (fast : List ι)
    (external : Fin (2 * (m + 1)) ↪ ι) (F : ι → ChartGroupedField)
    (w : Fin (2 * (m + 1)) → Leg) :
    planeGroupedSelectedCoefficient (planeCovariance j (KernelChart.z h)) vertex fast external
        (chartGroupedFieldLift ∘ F) w =
      (∑ P : Finpartition (Finset.univ : Finset (Fin s)),
        (-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ) *
          planePfaffian (fun a b =>
            if P.part (vertex a) = P.part (vertex b) then
              chartGroupedPairing D h (F a) (F b) else 0) fast.length fast) *
        planeFieldWordCoefficient (fun i => chartGroupedFieldLift (F (external i))) w := by
  rw [planeGroupedSelectedCoefficient,
    chartGroupedConnectedPfaffian_eq_plane_of_norm_lt_one D h hz]
  rfl

/-- Sum the coefficient of each charge in a finite cell probe to test
it against constant external fields. -/
noncomputable def chartGroupedConstantValue : ChartGroupedField →ₗ[ℂ] (Fin 4 → ℂ) :=
  Finsupp.linearCombination ℂ fun a => Pi.single a.1 1

/-- The corresponding native constant probe, after the plane Fermi
phases have already been restored to the field. -/
noncomputable def chartNativeGroupedConstantValue : PlaneField →ₗ[ℂ] (Fin 4 → ℂ) :=
  Finsupp.linearCombination ℂ fun a => Pi.single a.2 1

private theorem chartGroupedConstantValue_lift (F : ChartGroupedField) (γ : Fin 4) :
    chartNativeGroupedConstantValue (chartGroupedFieldLift F) γ =
      ∑ α : Fin 4, chartGroupedConstantValue F α * chartMajoranaEntry α γ := by
  classical
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG =>
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hF, hG]
  | single a c =>
    simp only [chartNativeGroupedConstantValue, chartGroupedConstantValue, chartGroupedFieldLift,
      Finsupp.linearCombination_single, map_smul, map_sum, Finset.smul_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp [planeFieldAt, Pi.single_apply, mul_ite, ite_mul]

/-- The signed constant quartic readout of a finite grouped packet
changes by four under the full doubled-field map. This also applies to
every surviving four-leg word in the second-shell contraction. -/
theorem chartGroupedConstantQuartic_lift (F : Fin 4 → ChartGroupedField) :
    (Matrix.of fun i γ => chartNativeGroupedConstantValue (chartGroupedFieldLift (F i)) γ).det =
      4 * (Matrix.of fun i α => chartGroupedConstantValue (F i) α).det := by
  let S : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i α => chartGroupedConstantValue (F i) α
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun α γ => chartMajoranaEntry α γ
  have hm : (Matrix.of fun i γ => chartNativeGroupedConstantValue (chartGroupedFieldLift (F i)) γ) =
      S * A := by
    ext i γ
    exact chartGroupedConstantValue_lift (F i) γ
  rw [hm, Matrix.det_mul, show A.det = 4 from chartMajoranaEntry_det, mul_comm]

end TiltedIsing.Impl.Reference.GMT17Native
