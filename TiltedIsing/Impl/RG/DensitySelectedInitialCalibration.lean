-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialContractions
public import TiltedIsing.Impl.RG.DensitySelectedBarePhase
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
import TiltedIsing.Impl.RG.DensityInitialSupportMass
import TiltedIsing.Impl.RG.DensityInitialWeightedDefect
import TiltedIsing.Impl.RG.DensityInitialBareDegree
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareGlobal

/-! # Initial density calibration on the selected physical trajectory -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped NNReal ENNReal

local instance packet8InitialCalibrationFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- At two external legs, each canonical unary contraction of the
physical singleton reads only the defect from the bare singleton. -/
theorem Packet8NativeTrajectoryAt.initialUnary_two_eq_of_sub_bare
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r : Fin 3)
    (i : JetKernelOneStepCanonicalSelfIndex) (A : Fin 2 → JetLeg) (z : Fin 2 → ℤ × ℤ) :
    let P := T.packetOne
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y) (P.K T.weight) T.parameter
      P.packingSize (P.packing T.weight) T.sites E
    let bare := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel U T.outer.shell.p)
    let full := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => T.bulk S (Finsupp.single (0, r) 1)) T.outer.shell.p)
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    sourceRGRawColorContraction g 1 i.datum (fun _ => full) 2 A z =
      sourceRGRawColorContraction g 1 i.datum (fun _ => sourceRGRawSub full bare) 2 A z := by
  intro P E U bare full g
  by_cases h : 2 = i.datum.external
  · have hLen : (i.datum.family.words 0).length ≠ 2 := by
      have hd := i.datum.total_degree
      simp only [Fin.sum_univ_one] at hd
      have hp := i.pairs_pos
      rw [i.datum.length]
      omega
    have hInput :
        sourceRGRawMaskedInput i.datum.family i.datum.mask (fun _ => full) =
          sourceRGRawMaskedInput i.datum.family i.datum.mask (fun _ => sourceRGRawSub full bare) := by
      funext j a X
      have hj : j = 0 := Fin.eq_zero j
      subst j
      have hb0 : bare (i.datum.family.words 0).length a X = 0 :=
        movingFirstStepBareSingleEdge_zeroJetRaw_eq_zero_of_degree (F.D.slice β) β (x, y)
          (P.K T.weight) T.parameter P.packingSize (P.packing T.weight) T.sites
          E T.outer.shell.p hLen a X
      simp only [sourceRGRawMaskedInput, sourceRGRawSub, hb0, sub_zero]
    unfold sourceRGRawColorContraction
    rw [hInput]
  · unfold sourceRGRawColorContraction sourceRGRawSector
    split_ifs with he
    · exact False.elim (h he)
    · rfl

/-- A rooted degree-weighted estimate for the signed singleton defect
controls the selected degree-two absolute position mass. -/
theorem Packet8NativeTrajectoryAt.initialBulkDefect_absoluteMass_le_of_rootedMass
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r : Fin 3) (ω : Fin 2)
    {a c B : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hB : 0 ≤ B) :
    let P := T.packetOne
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y) (P.K T.weight) T.parameter
      P.packingSize (P.packing T.weight) T.sites E
    let M (S : Finset FieldOccurrence) := T.bulk S (Finsupp.single (0, r) 1)
    let bare := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel U T.outer.shell.p)
    let full := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel M T.outer.shell.p)
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω, JetMultiIndex.zero)]
    (∑' S : {S : Finset FieldOccurrence // FirstTreePhysicalSupport S ∧ S.Nonempty},
      ENNReal.ofReal (‖M S.val - U S.val‖ * c ^ S.val.card *
        Real.exp (a * anchoredTreeLength (torusFirstTreesSourceOccurrenceSupport E ∪ S.val)))) ≤
        ENNReal.ofReal B →
    Summable (fun z => ‖full 2 A z - bare 2 A z‖) ∧
      (∑' z, ‖full 2 A z - bare 2 A z‖) ≤ B / c^2 := by
  intro P E U M bare full A hMass
  let V := coefficientRgZeroJetRaw
    (coefficientRgTorusFirstStepOrderedBulkKernel (fun S => M S - U S) T.outer.shell.p)
  have hrow (z : Fin 2 → ℤ × ℤ) : V 2 A z = full 2 A z - bare 2 A z := by
    have hA : 2 ≤ 2 ∧ ∀ i, (A i).2 = JetMultiIndex.zero := by
      refine ⟨le_rfl, ?_⟩
      intro i
      fin_cases i <;> rfl
    simp only [V, full, bare, coefficientRgZeroJetRaw, if_pos hA,
      coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, mul_sub, sub_mul]
  simpa only [hrow] using
    (show Summable (fun z => ‖V 2 A z‖) ∧ (∑' z, ‖V 2 A z‖) ≤ B / c^2 from
      sourceRGRawBilinear_absoluteMass_le_of_initialRootedDefectMass
        E (fun S => M S - U S) T.outer.shell.p ω ω ha hc hB hMass)

/-- The initial calibration uses the positive bare phase. The bulk
defect and the outer contraction both enter through their absolutely
summable degree-two rows. -/
theorem Packet8NativeTrajectoryAt.density_zero_close_of_initialRowMass
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    (hσ : 0 < σ) (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (r : Fin 3) (ω : Fin 2) {B C : ℝ} :
    let P := T.packetOne
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y) (P.K T.weight) T.parameter
      P.packingSize (P.packing T.weight) T.sites E
    let bare := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel U T.outer.shell.p)
    let full := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => T.bulk S (Finsupp.single (0, r) 1)) T.outer.shell.p)
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    let correction := sourceRGRawMarkedContraction g T.outerInput.value full
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω, JetMultiIndex.zero)]
    Summable (fun z => ‖full 2 A z - bare 2 A z‖) →
    Summable (fun z => ‖correction 2 A z‖) →
    (∑' z, ‖full 2 A z - bare 2 A z‖) ≤ B * d →
    (∑' z, ‖correction 2 A z‖) ≤ C * d →
    ‖T.density 0 r ω - (coefficientRgLiquidEdgeWeight w r : ℂ) *
      Complex.exp (Complex.I * (Height.heightTestAngle
        (packet8ModeMomentum (WithLp.toLp 2 ![(T.native.shell.p ω).1, (T.native.shell.p ω).2]))
        (honeycombNeighborCoord (0, 0) r) : ℂ))‖ ≤ (B + C) * d := by
  intro P E U bare full g correction A hDefect hCorrection hB hC
  have hMass := movingFirstStepBareSingleEdge_rootedMass_le (F.D.slice β) β (x, y)
    (P.K T.weight) T.parameter P.packingSize (P.packing T.weight) T.sites E
    0 le_rfl (by simpa using P.C.externalExponent_pos.le)
  dsimp only at hMass
  simp only [zero_mul, Real.exp_zero, mul_one] at hMass
  have hBare : Summable (fun z => bare 2 A z) :=
    (sourceRGRawBilinearReadout_le_of_initialSupportMass U T.outer.shell.p ω ω
      (by positivity) hMass).1.of_norm
  have hDensity := T.density_zero_eq_outerCarry_add_marked_of_markedNorm hR hT hσ hMarked r ω
  have hPhase := T.bareOriginDensity_eq r ω
  rw [hDensity, ← hPhase]
  change ‖(∑' z, (full 2 A z + correction 2 A z)) - (∑' z, bare 2 A z)‖ ≤ _
  have hFull : Summable (fun z => full 2 A z) := by
    simpa only [sub_add_cancel] using hDefect.of_norm.add hBare
  rw [hFull.tsum_add hCorrection.of_norm]
  rw [show (∑' z, full 2 A z) + (∑' z, correction 2 A z) - (∑' z, bare 2 A z) =
      (∑' z, (full 2 A z - bare 2 A z)) + (∑' z, correction 2 A z) by
    rw [hFull.tsum_sub hBare]
    abel]
  calc
    _ ≤ ‖∑' z, (full 2 A z - bare 2 A z)‖ + ‖∑' z, correction 2 A z‖ := norm_add_le _ _
    _ ≤ B * d + C * d := add_le_add
      ((norm_tsum_le_tsum_norm hDefect).trans hB)
      ((norm_tsum_le_tsum_norm hCorrection).trans hC)
    _ = _ := (add_mul ..).symm

end TiltedIsing.Impl.RG
