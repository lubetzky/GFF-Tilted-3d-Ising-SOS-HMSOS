-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedCoord
public import TiltedIsing.Impl.Reference.PositionQuarticMeshFamily
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.Reference.PositionUndividedQuartic
import all TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
import TiltedIsing.Impl.Reference.PositionQuarticContactPrice
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.Reference.PositionKineticBranchSum
import Mathlib.Tactic

/-! # Signed quartic mesh at the auxiliary period of a fixed window -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

private theorem quarticLogReadout_eq_coord (c B : ℝ) (h : ((0,0) : ℤ × ℤ) ∈ irModes c B)
    (V : Alg (irDim c B)) :
    packet7C3QuarticLogReadout c B V =
      (B : ℂ)^6 * (basis _).coord (packet7C3QuarticSupport c B (0,0) h) V := by
  unfold packet7C3QuarticLogReadout
  rw [dite_eq_left h, LinearMap.smul_apply, smul_eq_mul]
  have hSupport : (packet7C3OccupiedQuarticSupport c B h).map (phiEmb _) =
      packet7C3QuarticSupport c B (0,0) h := quadSet_map _ _
  rw [hSupport]

/-- At the auxiliary period, the actual ordinary successor quartic is the
signed sum of its grouped cut mesh tests. The incoming mask and covariance
use the ratio of the fixed physical window. -/
theorem finiteWindowOrdinary_quartic_hasSum_of_auxiliaryGroupedCuts
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let C := P.shellCovariance c B j z
    let Y (y : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) Fin.elim0
        (U y.1.val 0 y.2 Fin.elim0)
    let read (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      packet7C3QuarticLogReadout c B
        (finiteWindowTransferWord aux K.colors
          (K.directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)) Fin.elim0
          (finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U p.2))
    ∀ (hMode : ((0,0) : ℤ × ℤ) ∈ irModes c B),
    (∀ ω : ℤˣ, irEquiv c B (⟨(0,0),hMode⟩,ω) ∈ lowShellModes c B (j+1)) →
    (∀ u, HasSum (fun y => (basis _).coord u (Q (Y y))) ((basis _).coord u (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    Summable read →
    HasSum read (finiteLocalValues c B (ordinary w g (j+1) B)).quartic := by
  intro c P T aux z Q X C Y read hMode hLow hY hScalar hVac hAbs
  let u := packet7C3QuarticSupport c B (0,0) hMode
  have hu : u.Nonempty := Finset.card_pos.mp (by rw [packet7C3QuarticSupport_card]; decide)
  have hB6 : (B : ℂ)^6 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hB.ne')
  have hMask (V : Alg (irDim c B)) :
      (basis _).coord u (nativeReceivingLowModeProjection c B (j+1) V) = (basis _).coord u V := by
    apply mul_left_cancel₀ hB6
    change (B : ℂ)^6 * (basis _).coord (packet7C3QuarticSupport c B (0,0) hMode) _ = _
    rw [← quarticLogReadout_eq_coord c B hMode, ← quarticLogReadout_eq_coord c B hMode]
    exact selectedOrdinaryQuarticLogReadout_lowModeProjection c B (j+1) hMode hLow V
  let cut (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
    let K := finiteWindowGroupedCut p.2.1 p.2.2
    finiteWindowTransferWord aux K.colors
      (K.directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)) Fin.elim0
      (finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U p.2)
  have hRead (p) : read p = (B : ℂ)^6 * (basis _).coord u (cut p) :=
    quarticLogReadout_eq_coord c B hMode (cut p)
  have hCut : Summable (fun p => (basis _).coord u (cut p)) := by
    refine (hAbs.mul_left (((B : ℂ)^6)⁻¹)).congr fun p => ?_
    rw [hRead, ← mul_assoc, inv_mul_cancel₀ hB6, one_mul]
  have hCoord : HasSum (fun p => (basis _).coord u (cut p))
      ((basis _).coord u (ordinary w g (j+1) B)) :=
    finiteWindowOrdinary_rawCoord_hasSum_of_auxiliaryGroupedCuts w g B hB j U hU u hu
      (quarticSupport_neutral c B T hMode) hMask hY hScalar hVac hCut
  change HasSum read (quarticKernel c B (ordinary w g (j+1) B))
  rw [← selectedOrdinaryQuarticLogReadout_eq_quarticKernel c B hB hMode,
    quarticLogReadout_eq_coord c B hMode]
  exact (hCoord.mul_left ((B : ℂ)^6)).congr_fun fun p => hRead p

/-- The grouped auxiliary quartic mesh has a signed Taylor contact
comparison. Its error costs the incoming cut mass times the reciprocal
scaled side, with the logarithmic order factor already in each cut. -/
theorem finiteWindowOrdinary_quartic_meshError_of_auxiliaryGroupedCuts
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (U : SelectedPlaneWords) (hU : ∀ y : SelectedScalarInputWord,
      IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let Rpos : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
    letI : Fact (0 < R*T) := ⟨mul_pos Rpos (mul_pos (packet7InitialRadius_half_pos w.D) hB)⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let C := P.shellCovariance c B j z
    let Y (y : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) Fin.elim0
        (U y.1.val 0 y.2 Fin.elim0)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.1 k).2
    let row (p : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U p.2
    let contact (p : I) := nativePositionContactAmplitude
      ((K p).trim (dirs p) (nativePositionSourceDegree_le 0))
      (nativePositionTrimGeometryT T R Rpos) (K p).colors 1 (row p)
      (.inr nativePositionLocalQuarticColors)
    let a := ρ * Real.sqrt (1/2)
    let mass (p : I) := nativeJetMass T κ a R R ((K p).directions (dirs p)) (row p)
    Real.pi / T ≤ R/2 →
    ∀ (hMode : ((0,0) : ℤ × ℤ) ∈ irModes c B),
    (∀ ω : ℤˣ, irEquiv c B (⟨(0,0),hMode⟩,ω) ∈ lowShellModes c B (j+1)) →
    (∀ u, HasSum (fun y => (basis _).coord u (Q (Y y))) ((basis _).coord u (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    (∑' p, mass p) < ⊤ →
    Summable contact ∧
      ‖(finiteLocalValues c B (ordinary w g (j+1) B)).quartic -
        (P.sqrtDisc : ℂ)^2 * ∑' p, contact p‖ₑ ≤
        ENNReal.ofReal (P.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
          2 * Real.pi) / (T*R*ρ^4))) * (4 * ∑' p, mass p) := by
  intro c P T R hR aux z Q X C Y I K dirs row contact a mass
    hFine hMode hLow hY hScalar hVac hMass
  let hT : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
  letI : Fact (0 < T) := hT
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT.out⟩
  let A : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
  let read (p : I) := packet7C3QuarticLogReadout c B
    (nativeSuccessorPairedJetWord c B T A (K p).colors ((K p).directions (dirs p)) (row p))
  let E := P.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
          2 * Real.pi) / (T*R*ρ^4))
  let pre (p : I) := ordinaryJetMass T κ ρ (R/2) R ((K p).directions (dirs p)) (row p)
  have hpre (p : I) : pre p ≤ 4 * mass p := by
    rw [show pre p = nativeJetMass T κ ρ (R/2) R ((K p).directions (dirs p)) (row p)
      from (nativeJetMass_zeroSources _ _ _ _ _ _ _).symm]
    refine (nativeJetMass_pretrim_le_engineering (K p).degree_even _ T κ ρ R hρ.le hR (row p)).trans_eq ?_
    unfold mass nativeJetMass
    simp only [Nat.add_zero, mul_pow]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    rw [← mul_assoc (4 : ℝ≥0∞), ← ENNReal.ofReal_ofNat (n := 4),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 2
    dsimp only [a]
    rw [mul_pow]
    ring
  have hPreFin (p : I) : pre p < ⊤ :=
    (hpre p).trans_lt (ENNReal.mul_lt_top (by norm_num) ((ENNReal.le_tsum p).trans_lt hMass))
  have hReadMask (p : I) : packet7C3QuarticLogReadout c B
      (nativeReceivingLowModeProjection c B (j+1)
        (nativeSuccessorPairedJetWord c B T A (K p).colors ((K p).directions (dirs p)) (row p))) =
      read p := selectedOrdinaryQuarticLogReadout_lowModeProjection c B (j+1) hMode hLow _
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (by norm_num))
  have hFin (p : I) : IsFiniteMeasure (row p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
      (K p).degree_pos _ _ ((ENNReal.le_tsum p).trans_lt hMass)
  have hErr (p : I) : ‖read p - (P.sqrtDisc : ℂ)^2 * contact p‖ₑ ≤
      ENNReal.ofReal E * (4 * mass p) := by
    letI := hFin p
    have h := nativePositionQuarticContact_meshError_le w.D hB (j+1) κ ρ R hR hκ hρ
      hFine hMode hLow (K p).colors ((K p).directions (dirs p))
      ((K p).trim (dirs p) (nativePositionSourceDegree_le 0)) (row p) (hPreFin p)
    rw [hReadMask p] at h
    exact h.trans (mul_le_mul' le_rfl (hpre p))
  have hContact (p : I) : ‖contact p‖ₑ ≤ (24 * ENNReal.ofReal (a^4)⁻¹) * mass p := by
    have h := nativePositionQuarticContactT_enorm_le_engineeringMass
        ((K p).trim (dirs p) (nativePositionSourceDegree_le 0)) T κ R a hR hκ ha (K p).colors (row p)
    have hMassEq : mass p =
        ENNReal.ofReal ((a * Real.sqrt R)^(K p).degree *
          R^(ordinaryJetOrder ((K p).directions (dirs p))) / R^2) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(row p).variation := by
      unfold mass nativeJetMass
      simp only [Nat.add_zero, mul_pow]
      rfl
    simpa only [contact, hMassEq] using h
  have hContactSum : Summable contact := by
    apply (tsum_enorm_ne_top_iff_summable_norm.mp _).of_norm
    have h := ENNReal.tsum_le_tsum hContact
    rw [ENNReal.tsum_mul_left] at h
    exact (h.trans_lt (ENNReal.mul_lt_top (by finiteness) hMass)).ne
  have hErrSum : (∑' p, ‖read p - (P.sqrtDisc : ℂ)^2 * contact p‖ₑ) ≤
      ENNReal.ofReal E * (4 * ∑' p, mass p) := by
    simpa only [ENNReal.tsum_mul_left] using ENNReal.tsum_le_tsum hErr
  have hErrAbs := (tsum_enorm_ne_top_iff_summable_norm.mp
    (hErrSum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) hMass))).ne).of_norm
  have hRead : Summable read := by
    refine (hErrAbs.add (hContactSum.mul_left ((P.sqrtDisc : ℂ)^2))).congr fun p => ?_
    exact sub_add_cancel _ _
  have hTransfer (p : I) : finiteWindowTransferWord aux (K p).colors
      ((K p).directions (dirs p)) Fin.elim0 (row p) =
      nativeSuccessorPairedJetWord c B T A (K p).colors ((K p).directions (dirs p)) (row p) := by
    rw [show (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 from Subsingleton.elim _ _,
      finiteWindowTransferWord_zeroTransfer_eq_paired]
  let transfer (p : I) := packet7C3QuarticLogReadout c B
    (finiteWindowTransferWord aux (K p).colors ((K p).directions (dirs p)) Fin.elim0 (row p))
  have hReadEq (p : I) : transfer p = read p :=
    congrArg (packet7C3QuarticLogReadout c B) (hTransfer p)
  have hTransferSum : HasSum transfer (finiteLocalValues c B (ordinary w g (j+1) B)).quartic :=
    finiteWindowOrdinary_quartic_hasSum_of_auxiliaryGroupedCuts w g B hB j U hU
      hMode hLow hY hScalar hVac (hRead.congr fun p => (hReadEq p).symm)
  have hSum : HasSum read (finiteLocalValues c B (ordinary w g (j+1) B)).quartic :=
    hTransferSum.congr_fun fun p => (hReadEq p).symm
  refine ⟨hContactSum, ?_⟩
  rw [← hSum.tsum_eq, ← tsum_mul_left, ← hRead.tsum_sub (hContactSum.mul_left _)]
  exact enorm_tsum_le_tsum_enorm.trans hErrSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
