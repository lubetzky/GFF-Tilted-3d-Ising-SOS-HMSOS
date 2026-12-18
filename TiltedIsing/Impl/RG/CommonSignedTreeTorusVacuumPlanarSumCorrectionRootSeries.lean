-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
import Mathlib.Tactic

/-! # Relative series over the actual expanded correction roots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51

private theorem vacuumPlanar_allocatedEnvelope_eq_sector
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U : SourceWord → Raw)
    (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    (vacuumPlanarAllocatedCorrectionEnvelope g d U e n α x : ℂ) =
      sourceRGRawSector (fun a z =>
        (vacuumPlanarAllocatedCorrectionEnvelope g d U e d.external a z : ℂ)) n α x := by
  by_cases h : n = d.external
  · subst n
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  · have hZero (owner : Fin e.length → Fin (r+1)) :
        vacuumPlanarCorrectionColorEnvelope g d (fun i => U (subword e owner i)) n α x = 0 := by
      let B (a : Fin d.external → JetLeg) (z : Fin d.external → Pt) : ℂ :=
        vacuumPlanarCorrectionDatumEnvelope d.family g.value
          (sourceRGRawMaskedInput d.family d.mask fun i => U (subword e owner i)) a z
      change sourceRGRawSector B n α x = 0
      unfold sourceRGRawSector
      rw [dite_eq_right h]
    unfold sourceRGRawSector
    rw [dite_eq_right h]
    simp only [vacuumPlanarAllocatedCorrectionEnvelope, hZero, norm_zero, mul_zero,
      Finset.sum_const_zero, Complex.ofReal_zero]

private theorem vacuumPlanar_expandedDatum_allDegree
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (κ : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let K (e : SourceWord) : Raw := fun n α x =>
      (vacuumPlanarAllocatedCorrectionEnvelope g d U e n α x : ℂ)
    Summable (vacuumPlanarExpandedAllocatedDatumRow O V w κ d typ) →
    Summable (correctionSectorRow K typ κ ρ (s/2)) ∧
      (∑' u, correctionSectorRow K typ κ ρ (s/2) u) =
        vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ d typ := by
  intro s g U K hRow
  let A (e : SourceWord) (a : Fin d.external → JetLeg) (z : Fin d.external → Pt) :=
    (vacuumPlanarAllocatedCorrectionEnvelope g d U e d.external a z : ℂ)
  have hK : K = fun e => sourceRGRawSector (n := d.external) (fun a z => A e a z) := by
    funext e n a z
    exact vacuumPlanar_allocatedEnvelope_eq_sector g d U e n a z
  have hNative (z : CorrectionRetainedWord ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ m) :
      vacuumPlanarExpandedAllocatedDatumRow O V w κ d typ z =
        correctionRetainedWordWeight κ (s/2) z *
          ‖(1 : ℂ) * A (List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j)))
            (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖ := by
    unfold A vacuumPlanarExpandedAllocatedDatumRow
    dsimp only
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by
      unfold vacuumPlanarAllocatedCorrectionEnvelope
      positivity)]
    rfl
  have hs : 0 ≤ s/2 := (div_pos (div_pos O.shell.dStar.property (by positivity)) (by positivity)).le
  have h := correctionSectorRow_sameDegree d.nonconstant A typ κ hρ hs 1 (hRow.congr hNative)
  simp only [one_mul] at h
  rw [hK]
  refine ⟨h.1, ?_⟩
  refine h.2.trans ?_
  change (ρ ^ d.external * (s/2) ^ ((d.external : ℝ)/2 - 2)) *
    (∑' z : CorrectionRetainedWord ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩ m,
      correctionRetainedWordWeight κ (s/2) z *
        ‖A (List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j)))
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖) =
    (ρ ^ d.external * (s/2) ^ ((d.external : ℝ)/2 - 2)) *
      ∑' z, vacuumPlanarExpandedAllocatedDatumRow O V w κ d typ z
  exact congrArg (_ * ·) (tsum_congr fun z => by simpa only [one_mul] using (hNative z).symm)

/-- The carry, unary contact and all branching roots are jointly
summable as soon as their counted relative datum masses are summable. -/
theorem vacuumPlanar_correctionSectorRoots_summable_of_datumSums
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (κ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    Summable (correctionSectorRow U typ κ ρ (s/2)) →
    (∀ r (d : JetKernelOneStepColorDatum (r+1)),
      Summable (vacuumPlanarExpandedAllocatedDatumRow O V w κ d typ)) →
    Summable (fun i : JetKernelOneStepCanonicalSelfIndex =>
      vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.datum typ) →
    Summable (fun i : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) =>
      vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.2 typ) →
    Summable (fun u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g U typ κ ρ (s/2) u.1 u.2) := by
  intro s g U hCarry hDatum hSelf hBranch
  let Z := Σ n, CorrectionPositiveWord n m
  let row (i : OrderedFieldRoot) (z : Z) := vacuumPlanarCorrectionSectorRoot g U typ κ ρ (s/2) z i
  let A {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :
      SourceWord → Raw := fun e n α x => (vacuumPlanarAllocatedCorrectionEnvelope g d U e n α x : ℂ)
  have hs : 0 < s/2 := div_pos (div_pos O.shell.dStar.property (by positivity)) (by positivity)
  have hCarry' : Summable (row (.inl ())) :=
    hCarry.congr (fun z => (mul_assoc _ _ _).symm)
  have hEq {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (z : Z) :
      correctionSectorRow (A d) typ κ ρ (s/2) z =
        ((ρ ^ (z.1+2) * (s/2) ^ (((z.1+2 : ℕ) : ℝ)/2-2)) * correctionRetainedWordWeight κ (s/2) z.2) *
          vacuumPlanarAllocatedCorrectionEnvelope g d U
            (List.ofFn (fun j => (selectedPatchFourierCoord (z.2.2 j),typ j)))
            (z.1+2) (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val) := by
    unfold A correctionSectorRow correctionRelativeSourceMass
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by
      unfold vacuumPlanarAllocatedCorrectionEnvelope
      positivity), ← mul_assoc]
  have hUnary (i : JetKernelOneStepCanonicalSelfIndex) :
      Summable (row (.inr (.inl i))) ∧ (∑' z, row (.inr (.inl i)) z) =
        vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.datum typ := by
    have h := vacuumPlanar_expandedDatum_allDegree O V w κ hρ.le i.datum typ (hDatum 0 i.datum)
    exact ⟨h.1.congr (hEq i.datum), (tsum_congr (fun z => (hEq i.datum z).symm)).trans h.2⟩
  have hBranch' (i : Σ k : ℕ, JetKernelOneStepColorDatum (k+2)) :
      Summable (row (.inr (.inr i))) ∧ (∑' z, row (.inr (.inr i)) z) =
        vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ i.2 typ := by
    rcases i with ⟨r,d⟩
    have h := vacuumPlanar_expandedDatum_allDegree O V w κ hρ.le d typ (hDatum (r+1) d)
    exact ⟨h.1.congr (hEq d), (tsum_congr (fun z => (hEq d z).symm)).trans h.2⟩
  have h₀ (i : OrderedFieldRoot) (z : Z) : 0 ≤ row i z := by
    rcases i with u | (i | i)
    · unfold row vacuumPlanarCorrectionSectorRoot vacuumPlanarCorrectionRootEnvelope correctionRetainedWordWeight
      positivity
    · unfold row vacuumPlanarCorrectionSectorRoot vacuumPlanarCorrectionRootEnvelope
        vacuumPlanarAllocatedCorrectionEnvelope correctionRetainedWordWeight
      positivity
    · unfold row vacuumPlanarCorrectionSectorRoot vacuumPlanarCorrectionRootEnvelope
        vacuumPlanarAllocatedCorrectionEnvelope correctionRetainedWordWeight
      positivity
  have hS (i : OrderedFieldRoot) : Summable (row i) := by
    rcases i with u | (i | i)
    · cases u
      exact hCarry'
    · exact (hUnary i).1
    · exact (hBranch' i).1
  have hTotal : Summable (fun i : OrderedFieldRoot => ∑' z, row i z) := by
    apply Summable.sum
    · exact Summable.of_finite
    · apply Summable.sum
      · exact hSelf.congr (fun i => (hUnary i).2.symm)
      · exact hBranch.congr (fun i => (hBranch' i).2.symm)
  have hp := (summable_prod_of_nonneg (fun u : OrderedFieldRoot × Z => h₀ u.1 u.2)).mpr ⟨hS,hTotal⟩
  exact (Equiv.prodComm Z OrderedFieldRoot).summable_iff.mpr hp

end TiltedIsing.Impl.RG.Packet3

