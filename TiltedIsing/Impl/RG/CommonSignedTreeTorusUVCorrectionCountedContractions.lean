-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionAllocation
import Mathlib.Tactic

/-! # Absolute relative mass after summing the labelled allocations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

/-- The counted history sum bounds the native-scale relative norm of
the signed coefficient assembled over every source allocation of the
datum. The comparison uses outgoing jet and spatial weights at the
half scale and restores the connected-order factorial. -/
theorem physicalUVCorrection_allocatedContraction_relativeMass_of_countedRows
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L M sites y) a₀ c ρm < ⊤)
    {κ : ℝ} (hκ : 0 ≤ κ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let pin : Fin d.external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
    let count (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) := Fintype.card {j : Fin m // owner j = i}
    let labels (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :=
      (Fintype.equivFin {j : Fin m // owner j = i}).symm
    let hist (owner : Fin m → Fin (r+1)) :=
      physicalUVCorrectionColorRow O V w κ d pin owner typ (count owner) (labels owner)
    (∀ owner h, Summable (hist owner h)) →
    let row (z : CorrectionRetainedWord pin m) :=
      let word := List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j))
      correctionRetainedWordWeight κ (s/2) z *
        ‖((r+1).factorial : ℂ)⁻¹ * allocate word U
          (fun W => sourceRGRawColorContraction g (r+1) d W d.external
            (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val))‖
    Summable row ∧ (∑' z, row z) ≤
      (((r+1).factorial : ℝ) * (s^2)^r)⁻¹ *
        ∑ owner, sourceAllocationFactor owner * ∑ h, ∑' v, hist owner h v := by
  intro s g w U pin count labels hist hHist row
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let Z := CorrectionRetainedWord pin m
  let K (owner : Fin m → Fin (r+1)) (z : Fin m → Pt) (i : Fin (r+1))
      (a : Fin (d.family.words i).length → JetLeg) (x : Fin (d.family.words i).length → Pt) :=
    sourceRGMixedInitialChild w V (d.mask i) a x
      (fun j => (selectedPatchFourierCoord (z (labels owner i j).val), typ (labels owner i j).val))
  let F (owner : Fin m → Fin (r+1)) (z : Z) :=
    jetKernelOneStepAlternatingContraction d.family g.value (K owner z.2)
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
  let f (owner : Fin m → Fin (r+1)) (z : Z) :=
    (s^2)^r * (correctionRetainedWordWeight κ s z * ‖F owner z‖)
  have hf (owner : Fin m → Fin (r+1)) : Summable (f owner) ∧
      (∑' z, f owner z) ≤ ∑ h, ∑' v, hist owner h v :=
    physicalUVCorrection_colorContraction_relativeMass_of_countedRows Q Kf L M sites y
      O V a₀ c ρm hρm hMarked κ d owner typ (count owner) (labels owner) (hHist owner)
  let cfac := (((r+1).factorial : ℝ) * (s^2)^r)⁻¹
  have hc : 0 ≤ cfac := by unfold cfac; positivity
  let major (z : Z) := cfac * ∑ owner, sourceAllocationFactor owner * f owner z
  have hMajor : Summable major :=
    (summable_sum (s := Finset.univ) (fun owner _ => (hf owner).1.mul_left _)).mul_left _
  have hBound (z : Z) : row z ≤ major z := by
    let e (j : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (z.2 j), typ j)
    have h := physicalUVCorrection_allocate_ofFn_eq_countedContractions_of_markedNorm O w V a₀ c
      ρm hρm hMarked d e (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
    have hEq : allocate (List.ofFn e) U (fun W => sourceRGRawColorContraction g (r+1) d W d.external
        (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)) =
        ∑ owner, (sourceAllocationFactor owner : ℂ) * F owner z := h
    have hW : correctionRetainedWordWeight κ (s/2) z ≤ correctionRetainedWordWeight κ s z := by
      unfold correctionRetainedWordWeight
      dsimp only
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (show s/2 ≤ s by linarith) _) _
        (Real.exp_nonneg _) (by positivity)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_right (show s/2 ≤ s by linarith) Metric.diam_nonneg
    change correctionRetainedWordWeight κ (s/2) z *
      ‖((r+1).factorial : ℂ)⁻¹ *
        allocate (List.ofFn e) U (fun W => sourceRGRawColorContraction g (r+1) d W d.external
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val))‖ ≤ _
    rw [hEq, norm_mul, norm_inv, Complex.norm_natCast]
    have hW₀ : 0 ≤ correctionRetainedWordWeight κ s z := by
      unfold correctionRetainedWordWeight
      positivity
    have hF₀ : 0 ≤ ((r+1).factorial : ℝ)⁻¹ := by positivity
    have hSum : ‖∑ owner, (sourceAllocationFactor owner : ℂ) * F owner z‖ ≤
        ∑ owner, sourceAllocationFactor owner * ‖F owner z‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro owner _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sourceAllocationFactor_le_one owner).1]
    refine (mul_le_mul hW (mul_le_mul_of_nonneg_left hSum hF₀) (by positivity) hW₀).trans_eq ?_
    unfold major f cfac
    have hs' : (s^2)^r ≠ 0 := by positivity
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    field_simp
  have hRow : Summable row := hMajor.of_nonneg_of_le
    (fun z => by unfold row correctionRetainedWordWeight; positivity) hBound
  refine ⟨hRow, (hRow.tsum_le_tsum hBound hMajor).trans ?_⟩
  unfold major
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun o _ => (hf o).1.mul_left _)]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Finset.sum_le_sum
  intro owner _
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hf owner).2 (sourceAllocationFactor_le_one owner).1

end TiltedIsing.Impl.RG.Packet3

