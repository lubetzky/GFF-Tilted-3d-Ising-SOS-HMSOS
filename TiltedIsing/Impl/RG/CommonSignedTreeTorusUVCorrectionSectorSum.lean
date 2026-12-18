-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionOrderedSum
import Mathlib.Tactic

/-! # Reindexing the contracted correction by its outgoing sector -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51

/-- A relative marked word whose field length is at least two. -/
abbrev CorrectionPositiveWord (n m : ℕ) := CorrectionRetainedWord (0 : Fin (n+2)) m

/-- The weighted root of one raw sector, with the source offsets carried
along independently of the degree of the field word. -/
@[expose] noncomputable def correctionSectorRow {m : ℕ}
    (K : SourceWord → Raw) (typ : Fin m → Fin 3) (κ ρ s : ℝ)
    (u : Σ n, CorrectionPositiveWord n m) : ℝ :=
  (ρ ^ (u.1+2) * s ^ (((u.1+2 : ℕ) : ℝ)/2 - 2)) *
    correctionRelativeSourceMass K (0 : Fin (u.1+2)) typ κ s u.2

private theorem correctionSectorRow_sameDegree {f m : ℕ}
    (hf : 2 ≤ f) (A : SourceWord → (Fin f → JetLeg) → (Fin f → Pt) → ℂ)
    (typ : Fin m → Fin 3) (κ : ℝ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (a : ℂ) :
    let pin : Fin f := ⟨0, by omega⟩
    let K : SourceWord → Raw := fun e => sourceRGRawSector (fun α x => a * A e α x)
    let row (z : CorrectionRetainedWord pin m) :=
      correctionRetainedWordWeight κ s z *
        ‖a * A (List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j)))
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖
    Summable row →
    Summable (correctionSectorRow K typ κ ρ s) ∧
      (∑' u, correctionSectorRow K typ κ ρ s u) =
        (ρ ^ f * s ^ ((f : ℝ)/2 - 2)) * ∑' z, row z := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, f = n + 2 := ⟨f-2, by omega⟩
  intro pin K row hRow
  let G (k : ℕ) (z : CorrectionPositiveWord k m) := correctionSectorRow K typ κ ρ s ⟨k,z⟩
  let E := ρ ^ (n+2) * s ^ (((n+2 : ℕ) : ℝ)/2 - 2)
  have hEq (z : CorrectionPositiveWord n m) : G n z = E * row z := by
    have hsec (e : SourceWord) (α : Fin (n+2) → JetLeg) (x : Fin (n+2) → Pt) :
        K e (n+2) α x = a * A e α x := by
      unfold K sourceRGRawSector
      rw [dite_eq_left (rfl : n+2 = n+2)]
    unfold G correctionSectorRow correctionRelativeSourceMass
    dsimp only
    rw [hsec]
    rfl
  have hZero {k : ℕ} (hk : k ≠ n) (z : CorrectionPositiveWord k m) : G k z = 0 := by
    have hsec (e : SourceWord) (α : Fin (k+2) → JetLeg) (x : Fin (k+2) → Pt) :
        K e (k+2) α x = 0 := by
      unfold K sourceRGRawSector
      rw [dite_eq_right (show k+2 ≠ n+2 by omega)]
    unfold G correctionSectorRow correctionRelativeSourceMass
    dsimp only
    rw [hsec, norm_zero, mul_zero, mul_zero]
  have hGS (k : ℕ) : Summable (G k) := by
    by_cases hk : k = n
    · subst k
      exact (hRow.mul_left E).congr (fun z => (hEq z).symm)
    · exact (summable_zero : Summable fun _ : CorrectionPositiveWord k m => (0 : ℝ)).congr
        (fun z => (hZero hk z).symm)
  have hT (k : ℕ) : (∑' z, G k z) = if k = n then E * ∑' z, row z else 0 := by
    by_cases hk : k = n
    · subst k
      rw [ite_eq_left (rfl : n = n)]
      rw [tsum_congr hEq, tsum_mul_left]
      rfl
    · simp only [hZero hk, tsum_zero, ite_eq_right hk]
  have hTS : Summable (fun k => ∑' z, G k z) :=
    (hasSum_ite_eq n (E * ∑' z, row z)).summable.congr (fun k => (hT k).symm)
  have hS : Summable (correctionSectorRow K typ κ ρ s) :=
    (summable_sigma_of_nonneg (fun u => by
      unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
      positivity)).mpr ⟨hGS,hTS⟩
  refine ⟨hS, ?_⟩
  rw [hS.tsum_sigma]
  exact (tsum_congr hT).trans (tsum_ite_eq n _)

/-- A canonical datum contributes only to its actual outgoing field
degree. Its all-degree relative mass is the counted mass, with every
source and retained field offset on the same summation carrier. -/
theorem correctionSectorRow_summable_eq_datumMass_of_summable
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let K (e : SourceWord) : Raw := fun n α x =>
      ((r+1).factorial : ℂ)⁻¹ * allocate e U
        (fun W => sourceRGRawColorContraction g (r+1) d W n α x)
    Summable (physicalUVCorrectionAllocatedDatumRow O V w κ d typ) →
    Summable (correctionSectorRow K typ κ ρ (s/2)) ∧
      (∑' u, correctionSectorRow K typ κ ρ (s/2) u) =
        physicalUVCorrectionAllocatedDatumMass O V w κ ρ d typ := by
  intro s g U K hRow
  let A (e : SourceWord) (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :=
    allocate e U (fun W => jetKernelOneStepAlternatingContraction d.family g.value
      (sourceRGRawMaskedInput d.family d.mask W) α x)
  let a := ((r+1).factorial : ℂ)⁻¹
  have hK (e : SourceWord) : K e = sourceRGRawSector (fun α x => a * A e α x) := by
    funext n α x
    have hsec (W : Fin (r+1) → Raw) :
        sourceRGRawColorContraction g (r+1) d W n α x =
          sourceRGRawSector (n := d.external) (jetKernelOneStepAlternatingContraction d.family g.value
            (sourceRGRawMaskedInput d.family d.mask W)) n α x := rfl
    unfold K
    by_cases hn : n = d.external
    · subst n
      have hself (B : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
          sourceRGRawSector B d.external α x = B α x := by
        unfold sourceRGRawSector
        rw [dite_eq_left (rfl : d.external = d.external)]
      rw [hself]
      apply congrArg (a * ·)
      unfold A
      apply congrArg (allocate e U)
      funext W
      rw [hsec, hself]
      rfl
    · have hz (B : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
          sourceRGRawSector B n α x = 0 := by unfold sourceRGRawSector; rw [dite_eq_right hn]
      rw [hz, show (fun W => sourceRGRawColorContraction g (r+1) d W n α x) = fun _ => 0 from
        funext fun W => (hsec W).trans (hz _)]
      simp [allocate]
  have hEq : K = fun e => sourceRGRawSector (fun α x => a * A e α x) := funext hK
  have hNative : ∀ z, physicalUVCorrectionAllocatedDatumRow O V w κ d typ z =
      correctionRetainedWordWeight κ (s/2) z *
        ‖a * A (List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j)))
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖ := by
    intro z
    let e := List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j))
    change correctionRetainedWordWeight κ (s/2) z *
      ‖K e d.external (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖ = _
    rw [hK, sourceRGRawSector, dite_eq_left (rfl : d.external = d.external)]
  have hs : 0 ≤ s/2 := (div_pos (div_pos O.shell.dStar.property (by positivity)) (by positivity)).le
  have h := correctionSectorRow_sameDegree d.nonconstant A typ κ hρ hs a (hRow.congr hNative)
  dsimp only at h
  rw [hEq]
  refine ⟨h.1, h.2.trans ?_⟩
  unfold physicalUVCorrectionAllocatedDatumMass
  rw [show physicalUVCorrectionAllocatedDatumRow O V w κ d typ = _ from funext hNative]
  rfl

end TiltedIsing.Impl.RG.Packet3

