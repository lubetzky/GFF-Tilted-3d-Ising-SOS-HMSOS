-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityOuterBranchingMass
public import TiltedIsing.Impl.RG.DensitySelectedInitialCalibration
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalReindex
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfLocalAction
import Mathlib.Tactic

/-! # Absolute position masses for the two outer correction terms -/

public section

namespace TiltedIsing.Impl.RG

private theorem absolute_position_rows_of_joint_mass {I X : Type*}
    (T : I × X → ℂ) (h : Summable (fun p => ‖T p‖)) :
    Summable (fun x => ‖∑' i, T (i, x)‖) ∧
      (∑' x, ‖∑' i, T (i, x)‖) ≤ ∑' p, ‖T p‖ := by
  have hs : Summable (fun p : X × I => ‖T (p.2, p.1)‖) := h.prod_symm
  obtain ⟨hrow, hmass⟩ := (summable_prod_of_nonneg fun p => norm_nonneg (T (p.2, p.1))).mp hs
  have hle x := norm_tsum_le_tsum_norm (hrow x)
  have hsum := Summable.of_nonneg_of_le (fun x => norm_nonneg (∑' i, T (i, x))) hle hmass
  refine ⟨hsum, (hsum.tsum_le_tsum hle hmass).trans_eq ?_⟩
  exact hs.tsum_prod.symm.trans ((Equiv.prodComm X I).tsum_eq (fun p => ‖T p‖))

/-- The counted local branching bound controls the absolute position sum
of the physical quadratic row for a marked input of arbitrary degree. -/
theorem sourceRGRawMarkedBranching_absoluteMass_le_of_correctionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (hreserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hsmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel) (w w' : Fin 2)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
    let row x := ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
      ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
        sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V.value) i U) 2 A x
    Summable (fun x => ‖row x‖) ∧
      (∑' x, ‖row x‖) ≤ (s / ρ ^ 2) * (2 * ((c₁ / cΓ) * (V.normAt κ ρ s).toReal) *
        ∑' z : HmsosSampledSourceCoefficient,
          hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) := by
  intro A row
  obtain ⟨hsum, hbound⟩ := sourceRGRawLocalSeries_le_of_correctionMass G hρ 1
    (by simpa only [inv_one, norm_one] using hreserve) V hV hsmall U w w' hU
  obtain ⟨hT, hTbound⟩ :=
    sourceRGRawCanonicalLocalTerm_summable_of_countedMass g 1 V.value U w w' hsum
  let I := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
  let T := sourceRGRawCanonicalLocalTerm g 1 V.value U w w'
  have hrow (x : Fin 2 → ℤ × ℤ) : (∑' i : I, T (i, x)) = row x := by
    have hRow : Summable (fun i : I => T (i, x)) := hT.of_norm.prod_symm.prod_factor x
    rw [hRow.tsum_sigma]
    apply tsum_congr
    intro r
    have hI : Summable (fun u : Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2) =>
        T (⟨r, u⟩, x)) :=
      hRow.comp_injective (fun _ _ he => (Sigma.mk.inj he).2.eq)
    rw [hI.tsum_sigma]
    apply tsum_congr
    intro d
    rw [tsum_fintype, Finset.mul_sum]
    simp only [T, sourceRGRawCanonicalLocalTerm, inv_one, one_mul, A]
  obtain ⟨hrows, hrowsBound⟩ := absolute_position_rows_of_joint_mass T hT
  change Summable (fun x => ‖∑' i : I, T (i, x)‖) at hrows
  change (∑' x, ‖∑' i : I, T (i, x)‖) ≤ _ at hrowsBound
  simp only [hrow] at hrows hrowsBound
  exact ⟨hrows, hrowsBound.trans (hTbound.trans hbound)⟩

/-- The canonical unary bound controls the absolute outgoing position
sum by the incoming zero-jet disc mass. -/
theorem sourceRGRawSelfCorrection_absoluteMass_le_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (hreserve : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (U : SourceRGRawKernel) (w w' : Fin 2)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
    let row x := ∑' z : JetKernelOneStepCanonicalSelfIndex,
      sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 A x
    Summable (fun x => ‖row x‖) ∧
      (∑' x, ‖row x‖) ≤
        ((4 / ρ^2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2) *
          (s * ∑' z : HmsosSampledSourceCoefficient,
            hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) := by
  intro A row
  obtain ⟨hF, hP, hPbound⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  let F (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let P (n : ℕ) := if 2 ≤ n then
    ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, F (n - 2) y
    else 0
  let D (n : ℕ) := s * ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) * ∑' y, F n y
  change Summable P at hP
  change (∑' n, P n) ≤ _ at hPbound
  have hShift n : D n = s * P (n + 2) := by
    let f (k : ℕ) :=
      ((ρ * Real.sqrt s) ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∑' y, F k y
    change D n = s * (if 2 ≤ n + 2 then f (n + 2 - 2) else 0)
    rw [if_pos (by omega), congrArg f (show n + 2 - 2 = n by omega)]
    simp only [D, f, mul_assoc]
  have hInjective : Function.Injective (fun n : ℕ => n + 2) := fun _ _ h => Nat.add_right_cancel h
  have hShiftSum := hP.comp_injective hInjective
  have hD : Summable D := (hShiftSum.mul_left s).congr (fun n => (hShift n).symm)
  have hP₀ n : 0 ≤ P n := by
    unfold P F sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  have hDbound : (∑' f, D f) ≤ s * ∑' z : HmsosSampledSourceCoefficient,
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖ := by
    simp_rw [hShift, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      ((hShiftSum.tsum_le_tsum_of_inj _ hInjective (fun n _ => hP₀ n) (fun _ => le_rfl) hP).trans hPbound)
      G.scale_pos.le
  let T := sourceRGRawSelfLocalTerm g 1 U w w'
  obtain ⟨hterm, hS, hB⟩ :=
    sourceRGRawSelfLocalSeries_le_of_degreeMass G hρ 1 U w w'
      (by simpa only [inv_one, norm_one] using hreserve) hF hD
  change (∀ z, Summable (fun x => ‖T (z, x)‖)) at hterm
  change Summable (fun z => ∑' x, ‖T (z, x)‖) at hS
  change (∑' z, ∑' x, ‖T (z, x)‖) ≤ _ at hB
  have hT : Summable (fun v => ‖T v‖) :=
    (summable_prod_of_nonneg (fun v => norm_nonneg (T v))).mpr ⟨hterm, hS⟩
  obtain ⟨hrows, hrowsBound⟩ := absolute_position_rows_of_joint_mass T hT
  change Summable (fun x => ‖∑' z : JetKernelOneStepCanonicalSelfIndex, T (z, x)‖) at hrows
  change (∑' x, ‖∑' z : JetKernelOneStepCanonicalSelfIndex, T (z, x)‖) ≤ _ at hrowsBound
  rw [hT.tsum_prod] at hrowsBound
  have hConst : 0 ≤ (4 / ρ^2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2 := by
    have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      linarith
    positivity
  have he x : (∑' z, T (z, x)) = row x := by
    simp only [T, sourceRGRawSelfLocalTerm, inv_one, one_mul, row, A]
  simp only [he] at hrows hrowsBound
  refine ⟨hrows, hrowsBound.trans (hB.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left hDbound hConst

open Lozenge Weak51 Packet3

local instance packet8OuterAbsoluteMassFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The degree-two outer correction is paid for by the small bulk defect
in its unary terms and by the small ordinary input in its branching terms. -/
theorem Packet8NativeTrajectoryAt.initialOuterCorrection_absoluteMass_le_of_discMasses
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r : Fin 3) (ω : Fin 2)
    {κ ρ c₁ cΓ A B M : ℝ} (hρ : 0 < ρ)
    (hBranch : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSelf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5) :
    let P := T.packetOne
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y) (P.K T.weight) T.parameter
      P.packingSize (P.packing T.weight) T.sites E
    let bare := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel U T.outer.shell.p)
    let full := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => T.bulk S (Finsupp.single (0, r) 1)) T.outer.shell.p)
    let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    let s := infraredScale T.outer.shell 0
    let mass (W : SourceRGRawKernel) (z : HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖W z.1 z.2.1 z.2.2‖
    let V := T.outerInput
    let leg : Fin 2 → JetLeg :=
      ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω, JetMultiIndex.zero)]
    let row x := (sourceRGRawMarkedContraction g V.value full) 2 leg x
    let selfFactor := (4 / ρ^2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
    let branchFactor := s / ρ^2 * (2 * (c₁ / cΓ))
    Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) →
    V.FiniteAt κ ρ s →
    (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1/2 →
    (V.normAt κ ρ s).toReal ≤ A * d →
    Summable (mass (sourceRGRawSub full bare)) →
    (∑' z, mass (sourceRGRawSub full bare) z) ≤ B * d →
    Summable (mass full) → (∑' z, mass full z) ≤ M →
    Summable (fun x => ‖row x‖) ∧
      (∑' x, ‖row x‖) ≤ (selfFactor * s * B + branchFactor * A * M) * d := by
  intro P E U bare full g s mass V leg row selfFactor branchFactor
    hG hV hSmall hOrd hDefect hDefectBound hFull hFullBound
  obtain ⟨G⟩ := hG
  obtain ⟨hUnarySum, hUnaryBound⟩ :=
    sourceRGRawSelfCorrection_absoluteMass_le_of_discMass G hρ hSelf
      (sourceRGRawSub full bare) ω ω hDefect
  obtain ⟨hBranchSum, hBranchBound⟩ :=
    sourceRGRawMarkedBranching_absoluteMass_le_of_correctionMass G hρ hBranch
      V hV hSmall full ω ω hFull
  let unary x := ∑' z : JetKernelOneStepCanonicalSelfIndex,
    sourceRGRawColorContraction g 1 z.datum (fun _ => sourceRGRawSub full bare) 2 leg x
  let branch x := ∑' r : ℕ, ∑' z : JetKernelOneStepColorDatum (r + 2),
    ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
      sourceRGRawColorContraction g (r + 2) z (Function.update (fun _ => V.value) i full) 2 leg x
  change Summable (fun x => ‖unary x‖) at hUnarySum
  change Summable (fun x => ‖branch x‖) at hBranchSum
  have hUnaryEq (x : Fin 2 → ℤ × ℤ) :
      (∑' z : JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction g 1 z.datum (fun _ => full) 2 leg x) = unary x :=
    tsum_congr (fun z => T.initialUnary_two_eq_of_sub_bare r z leg x)
  have hrow x : row x = unary x + branch x := by
    change (∑' z : JetKernelOneStepCanonicalSelfIndex,
      sourceRGRawColorContraction g 1 z.datum (fun _ => full) 2 leg x) + branch x = _
    rw [hUnaryEq]
  have hLe (x : Fin 2 → ℤ × ℤ) : ‖row x‖ ≤ ‖unary x‖ + ‖branch x‖ := by
    rw [hrow]
    exact norm_add_le _ _
  have hSummable := Summable.of_nonneg_of_le (fun x => norm_nonneg (row x))
    hLe (hUnarySum.add hBranchSum)
  have hSelf₀ : 0 ≤ selfFactor := by
    have hSelfConst : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      linarith
    dsimp [selfFactor]
    positivity
  have hBranch₀ : 0 ≤ branchFactor := by dsimp [branchFactor]; positivity [G.scale_pos, G.line_pos, G.gram_pos]
  have hU : (∑' x, ‖unary x‖) ≤ selfFactor * s * B * d :=
    hUnaryBound.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hDefectBound G.scale_pos.le) hSelf₀).trans_eq (by ring))
  have hB : (∑' x, ‖branch x‖) ≤ branchFactor * A * M * d := by
    refine hBranchBound.trans ?_
    change s / ρ^2 * (2 * ((c₁ / cΓ) * (V.normAt κ ρ s).toReal) * ∑' z, mass full z) ≤ _
    rw [show s / ρ^2 * (2 * ((c₁ / cΓ) * (V.normAt κ ρ s).toReal) * ∑' z, mass full z) =
      branchFactor * ((V.normAt κ ρ s).toReal * ∑' z, mass full z) by dsimp [branchFactor]; ring]
    have hFull₀ : 0 ≤ ∑' z, mass full z := by
      apply tsum_nonneg
      intro z
      unfold mass hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
      positivity [G.scale_pos]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hOrd hFullBound hFull₀ (ENNReal.toReal_nonneg.trans hOrd)) hBranch₀).trans_eq (by ring)
  refine ⟨hSummable, (hSummable.tsum_le_tsum hLe (hUnarySum.add hBranchSum)).trans ?_⟩
  rw [hUnarySum.tsum_add hBranchSum]
  exact (add_le_add hU hB).trans_eq (by ring)

end TiltedIsing.Impl.RG
