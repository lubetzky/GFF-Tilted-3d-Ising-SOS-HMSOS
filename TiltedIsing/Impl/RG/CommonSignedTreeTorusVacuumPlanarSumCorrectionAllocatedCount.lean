-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumCount
import Mathlib.Tactic

/-! # Relative mass of the expanded allocated correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal NNReal

/-- The nonnegative allocated envelope is summed on the same relative
word as the retained-profile bound. Every allocation remains present
with the connected and source factorials. -/
theorem vacuumPlanar_allocatedEnvelope_relativeMass_of_countedRows
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (hMarked : firstBulkSourceMarkedNorm w a c ρm < ⊤)
    {κ : ℝ} (hκ : 0 ≤ κ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let pin : Fin d.external := ⟨0,lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
    let labels (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :=
      (Fintype.equivFin {j : Fin m // owner j = i}).symm
    let hist (owner : Fin m → Fin (r+1)) :=
      physicalUVCorrectionColorRow O V w κ d pin owner typ
        (fun i => Fintype.card {j : Fin m // owner j = i}) (labels owner)
    (∀ owner h, Summable (hist owner h)) →
    let row (z : CorrectionRetainedWord pin m) :=
      let e := List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j),typ j))
      correctionRetainedWordWeight κ (s/2) z *
        vacuumPlanarAllocatedCorrectionEnvelope g d U e d.external
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
    Summable row ∧ (∑' z, row z) ≤
      (((r+1).factorial : ℝ) * (s^2)^r)⁻¹ *
        ∑ owner, sourceAllocationFactor owner * ∑ h, ∑' z, hist owner h z := by
  intro s g U pin labels hist hHist row
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let Z := CorrectionRetainedWord pin m
  let K (owner : Fin m → Fin (r+1)) (marks : Fin m → Pt) (i : Fin (r+1))
      (a : Fin (d.family.words i).length → JetLeg) (x : Fin (d.family.words i).length → Pt) :=
    sourceRGMixedInitialChild w V (d.mask i) a x
      (fun j => (selectedPatchFourierCoord (marks (labels owner i j).val), typ (labels owner i j).val))
  let F (owner : Fin m → Fin (r+1)) (z : Z) :=
    vacuumPlanarCorrectionDatumEnvelope d.family g.value (K owner z.2)
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
  let f (owner : Fin m → Fin (r+1)) (z : Z) := (s^2)^r * (correctionRetainedWordWeight κ s z * F owner z)
  have hf (owner : Fin m → Fin (r+1)) : Summable (f owner) ∧
      (∑' z, f owner z) ≤ ∑ h, ∑' z, hist owner h z :=
    vacuumPlanar_colorEnvelope_relativeMass_of_countedRows O V w hw a c ρm hρm hMarked
      κ d owner typ _ (labels owner) (hHist owner)
  let fac := (((r+1).factorial : ℝ) * (s^2)^r)⁻¹
  have hfac : 0 ≤ fac := by unfold fac; positivity
  let major (z : Z) := fac * ∑ owner, sourceAllocationFactor owner * f owner z
  have hMajor : Summable major :=
    (summable_sum (s := Finset.univ) (fun owner _ => (hf owner).1.mul_left _)).mul_left _
  have hRow (z : Z) : row z ≤ major z := by
    let e (j : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (z.2 j), typ j)
    have hEq : vacuumPlanarAllocatedCorrectionEnvelope g d U (List.ofFn e)
        d.external (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) =
        ((r+1).factorial : ℝ)⁻¹ * ∑ owner, sourceAllocationFactor owner * F owner z :=
      vacuumPlanar_allocatedEnvelope_ofFn_eq_counted O V w a c ρm hρm hMarked d e
        (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
    have hW : correctionRetainedWordWeight κ (s/2) z ≤ correctionRetainedWordWeight κ s z := by
      unfold correctionRetainedWordWeight
      dsimp only
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (show s/2 ≤ s by linarith) _) _
        (Real.exp_nonneg _) (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (by linarith) Metric.diam_nonneg)) hκ)
    change correctionRetainedWordWeight κ (s/2) z *
      vacuumPlanarAllocatedCorrectionEnvelope g d U (List.ofFn e) d.external
        (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) ≤ _
    rw [hEq]
    have hSum : 0 ≤ ∑ owner, sourceAllocationFactor owner * F owner z :=
      Finset.sum_nonneg fun owner _ => mul_nonneg (sourceAllocationFactor_le_one owner).1
        (tsum_nonneg fun _ => norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right hW (mul_nonneg (by positivity) hSum)).trans_eq ?_
    unfold major f fac
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    field_simp
  have hSum := hMajor.of_nonneg_of_le
    (fun z => by unfold row correctionRetainedWordWeight vacuumPlanarAllocatedCorrectionEnvelope; positivity) hRow
  refine ⟨hSum,(hSum.tsum_le_tsum hRow hMajor).trans ?_⟩
  unfold major
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun owner _ => (hf owner).1.mul_left _)]
  apply mul_le_mul_of_nonneg_left _ hfac
  apply Finset.sum_le_sum
  intro owner _
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hf owner).2 (sourceAllocationFactor_le_one owner).1

end TiltedIsing.Impl.RG.Packet3

