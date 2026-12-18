-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSampledModes
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Tactic

/-! # Fourier tests of the original UV jet covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Both jets of a native covariance entry remain in its Fourier symbol. -/
theorem physicalT3_uvCorrectionJetLine_hasSum_fourier
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (w : Fin 2) (b a : JetMultiIndex) (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) :
    let c (x : Pt) := (sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value
      ((jetBlackLabel w,b),x) ((jetWhiteLabel w,a),0)
    let test (x : Pt) := Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    Summable (fun x => ‖c x‖) ∧ HasSum (fun x => c x * test x)
      (jetLegMultiplier (jetBlackLabel w) b q * jetLegMultiplier (jetWhiteLabel w) a q *
        vacuumPlanarSectionDiagonal O 0 w q) := by
  intro c test
  let C := vacuumPlanarSectionDiagonal O 0 w
  let A (k : ℝ × ℝ) := jetLegMultiplier (jetBlackLabel w) b k *
    jetLegMultiplier (jetWhiteLabel w) a k * C k
  have hc (x : Pt) : c x = shellInverseFourierInterpolation A (rgIntegerDisplacement x) := by
    have h : c x = jetShellMultiplierJets
        (fun u => jetShellInverseDensity 1 (vacuumPlanarSectionDiagonal O 0 u)) b a w x := by
      fin_cases w <;> simp [c, sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor,
        vacuumPlanarSpatial_sectionDiagonal_zero]
    rw [h, jetShellJetSymbol_inverse]
    rfl
  have hA : Continuous A := by
    have hC' : Continuous C := vacuumPlanarSpatial_sectionDiagonal_continuous O 0 w
    unfold A
    exact ((jetLegMultiplier_contDiff _ _).continuous.mul
      (jetLegMultiplier_contDiff _ _).continuous).mul hC'
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1/2 ≤ |x i|) : infraredUnitChart A x = 0 := by
    obtain ⟨k,hk⟩ := hx
    let z := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hz : Real.pi ≤ ‖z‖ := by
      have he : Real.pi ≤ 2 * Real.pi * |x k| := by nlinarith [Real.pi_pos]
      have hπ : |2 * Real.pi| = 2 * Real.pi := abs_of_nonneg (by positivity)
      fin_cases k
      · change Real.pi ≤ 2 * Real.pi * |x 0| at he
        exact he.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hπ] using norm_fst_le z)
      · change Real.pi ≤ 2 * Real.pi * |x 1| at he
        exact he.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hπ] using norm_snd_le z)
    have hzero : C z = 0 := by
      by_contra hne
      exact (not_lt_of_ge hz) (vacuumPlanarSpatial_sectionDiagonal_active P O hM 0 w z hne)
    change _ * C z = 0
    rw [hzero, mul_zero]
  have hs : Summable (fun x => ‖c x‖) :=
    (hC.line_summable (jetBlackLabel w,b) (jetWhiteLabel w,a)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun x => by
        apply le_mul_of_one_le_right (norm_nonneg _)
        exact Real.one_le_exp (mul_nonneg hC.kappa_nonneg (Real.sqrt_nonneg _))
  have htest (x : Pt) : ‖test x‖ = 1 := by
    simp [test, Complex.norm_exp, Complex.mul_re]
  have hsum : Summable (fun x => c x * test x) := hs.of_norm_bounded (fun x => by
    rw [norm_mul, htest, mul_one])
  refine ⟨hs, hsum.hasSum_iff.mpr ?_⟩
  · have h := infraredSymbol_lattice_fourier A hA hseam (hs.of_norm.congr hc) q hq
    simpa only [hc, test, A, C, rgIntegerDisplacement] using h

/-- The two translated convolutions use the same Fourier symbol with the
opposite charged tests. -/
theorem physicalT3_uvCorrectionFourier_translate (c : Pt → ℂ) (χ : AddChar Pt ℂ)
    (g : ℂ) (h : HasSum (fun z => c z * χ (-z)) g) (x : Pt) :
    HasSum (fun y => c (x-y) * χ y) (g * χ x) ∧
    HasSum (fun y => c (y-x) * χ (-y)) (g * χ (-x)) := by
  let e := (Equiv.neg Pt).trans (Equiv.addLeft x)
  let f := Equiv.addRight (-x)
  constructor
  · apply (e.hasSum_iff.mpr (h.mul_right (χ x))).congr_fun
    intro y
    symm
    change (c (x + -y) * χ (-(x + -y))) * χ x = c (x-y) * χ y
    rw [mul_assoc, ← χ.map_add_eq_mul]
    congr 2 <;> abel
  · apply (f.hasSum_iff.mpr (h.mul_right (χ (-x)))).congr_fun
    intro y
    symm
    change (c (y + -x) * χ (-(y + -x))) * χ (-x) = c (y-x) * χ (-y)
    rw [mul_assoc, ← χ.map_add_eq_mul]
    congr 2 <;> abel

/-- Symbol of the native pairing between two specified jet labels, with its
original flavour and charge mask. -/
@[expose] noncomputable def physicalT3UVPairSymbol (O : AdaptedInfraredCutoffData)
    (q : ℝ × ℝ) (b w : JetLeg) : ℂ :=
  if b.1.val % 2 = 0 ∧ w.1.val % 2 = 1 ∧ infraredLabelFlavor b.1 = infraredLabelFlavor w.1
  then jetLegMultiplier b.1 b.2 q * jetLegMultiplier w.1 w.2 q *
    vacuumPlanarSectionDiagonal O 0 (infraredLabelFlavor b.1) q else 0

/-- The masked UV covariance Fourier identity, without a restriction on either jet. -/
theorem physicalT3_uvCorrectionPair_hasSum_fourier
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi) (b w : JetLeg) :
    let c (x : Pt) := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
      (b,x) (w,0)
    let χ := finiteVolumeJetChargeCharacter (jetBlackLabel 0) q
    Summable (fun x => ‖c x‖) ∧ HasSum (fun x => c x * χ (-x)) (physicalT3UVPairSymbol O q b w) := by
  intro c χ
  by_cases h : b.1.val % 2 = 0 ∧ w.1.val % 2 = 1 ∧ infraredLabelFlavor b.1 = infraredLabelFlavor w.1
  · have hb : jetBlackLabel (infraredLabelFlavor b.1) = b.1 := by
      apply Fin.ext
      have := h.1
      change 2 * (b.1.val / 2) = b.1.val
      omega
    have hw : jetWhiteLabel (infraredLabelFlavor b.1) = w.1 := by
      rw [h.2.2]
      apply Fin.ext
      have := h.2.1
      change 2 * (w.1.val / 2) + 1 = w.1.val
      omega
    have he (x : Pt) : χ (-x) = Complex.exp (-Complex.I *
        (momentumPairing q (rgIntegerDisplacement x) : ℂ)) := by
      change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel 0) *
        momentumPairing q (rgIntegerDisplacement (-x)) : ℝ) : ℂ)) = _
      have hb0 : jetLabelSign (jetBlackLabel 0) = 1 := by
        norm_num [jetLabelSign,jetBlackLabel]
      rw [hb0,one_mul]
      congr 1
      simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
      push_cast
      ring
    rw [physicalT3UVPairSymbol, if_pos h]
    simp only [he]
    simpa only [hb,hw,c,vacuumPlanarSpatial_sectionDiagonal_zero] using physicalT3_uvCorrectionJetLine_hasSum_fourier
      P O hM hC (infraredLabelFlavor b.1) b.2 w.2 q hq
  · have hz (x : Pt) : c x = 0 := by
      simp [c, sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, h]
    simp only [physicalT3UVPairSymbol, if_neg h, hz, norm_zero, zero_mul]
    exact ⟨summable_zero,hasSum_zero⟩

end TiltedIsing.Impl.RG.Packet3
