-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionTranslate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
import Mathlib.Tactic

/-! # Absolute relative sectors of the complete correction envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51

/-- The nonnegative engineering row of one expanded correction root
on the original relative outgoing-field and source-position carrier. -/
@[expose] noncomputable def vacuumPlanarCorrectionSectorRoot
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    {m : ℕ} (typ : Fin m → Fin 3) (κ ρ s : ℝ)
    (z : Σ n, CorrectionPositiveWord n m) (i : OrderedFieldRoot) : ℝ :=
  let word := List.ofFn (fun j => (selectedPatchFourierCoord (z.2.2 j),typ j))
  (ρ^(z.1+2) * s^(((z.1+2 : ℕ) : ℝ)/2-2)) * correctionRetainedWordWeight κ s z.2 *
    vacuumPlanarCorrectionRootEnvelope gc E word (z.1+2) (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val) i

private theorem vacuumPlanar_rootEnvelope_nonneg
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    (u : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (i : OrderedFieldRoot) :
    0 ≤ vacuumPlanarCorrectionRootEnvelope gc E u n α x i := by
  rcases i with _ | (d | ⟨r,d⟩)
  · exact norm_nonneg _
  · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
    positivity
  · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
    positivity

/-- Summation in either order gives the same engineering sector mass
for the expanded coefficient envelope. This keeps the carry, unary
contact and all branching correction roots in one positive series. -/
theorem vacuumPlanar_correctionSector_summable_of_expandedRoots
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    {m : ℕ} (typ : Fin m → Fin 3) (κ : ℝ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s)
    (h : Summable (fun u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s u.1 u.2)) :
    Summable (correctionSectorRow (vacuumPlanarCorrectedCoefficientEnvelope gc E) typ κ ρ s) ∧
      (∑' z, correctionSectorRow (vacuumPlanarCorrectedCoefficientEnvelope gc E) typ κ ρ s z) =
        ∑' u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot,
          vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s u.1 u.2 := by
  let row := vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s
  have h₀ (z : Σ n, CorrectionPositiveWord n m) (i : OrderedFieldRoot) : 0 ≤ row z i := by
    unfold row vacuumPlanarCorrectionSectorRoot
    dsimp only
    apply mul_nonneg
    · unfold correctionRetainedWordWeight
      positivity
    · exact vacuumPlanar_rootEnvelope_nonneg _ _ _ _ _ _ _
  have hf := (summable_prod_of_nonneg (fun u : (Σ n, CorrectionPositiveWord n m) × OrderedFieldRoot =>
    h₀ u.1 u.2)).mp h
  have he (z : Σ n, CorrectionPositiveWord n m) :
      (∑' i, row z i) = correctionSectorRow (vacuumPlanarCorrectedCoefficientEnvelope gc E) typ κ ρ s z := by
    unfold row vacuumPlanarCorrectionSectorRoot correctionSectorRow correctionRelativeSourceMass
      vacuumPlanarCorrectedCoefficientEnvelope
    dsimp only
    rw [tsum_mul_left, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg
      (vacuumPlanar_rootEnvelope_nonneg _ _ _ _ _ _))]
    ring
  exact ⟨hf.2.congr he, (h.tsum_prod.trans (tsum_congr he)).symm⟩

/-- Joint relative sector mass also gives the pointwise summability of
all correction roots at arbitrary original retained positions. -/
theorem vacuumPlanar_correctionRoots_summable_of_relativeSectorMass
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    (κ : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hE : ∀ t u n α x, ‖E (u.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α
      (fun j => x j+t)‖ = ‖E u n α x‖)
    (e : SourceWord) (n : ℕ) (α : Fin (n+2) → JetLeg) (x : Fin (n+2) → Pt)
    (h : let typ (j : Fin e.length) := (e.get j).2
      Summable (fun u : (Σ n, CorrectionPositiveWord n e.length) × OrderedFieldRoot =>
        vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s u.1 u.2)) :
    Summable (vacuumPlanarCorrectionRootEnvelope gc E e (n+2) α x) := by
  let t := -x 0
  let f (u : CoefficientRgEdge) : CoefficientRgEdge := (u.1 + selectedPatchFourierCoord t,u.2)
  let z : CorrectionPositiveWord n e.length :=
    (⟨fun j => (α j,x j+t),add_neg_cancel _⟩,
      fun j => selectedPatchFourierCoord (f (e.get j)).1)
  let typ (j : Fin e.length) := (e.get j).2
  have he : List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j),typ j)) = e.map f := by
    have h (j : Fin e.length) : (selectedPatchFourierCoord (z.2 j),typ j) = f (e.get j) := by
      apply Prod.ext
      · change selectedPatchFourierCoord (selectedPatchFourierCoord _) = _
        ext <;> simp [selectedPatchFourierCoord]
      · rfl
    exact (congrArg List.ofFn (funext h)).trans (List.ofFn_getElem_eq_map e f)
  have hnonneg (u : (Σ k, CorrectionPositiveWord k e.length) × OrderedFieldRoot) :
      0 ≤ vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s u.1 u.2 := by
    unfold vacuumPlanarCorrectionSectorRoot correctionRetainedWordWeight
    exact mul_nonneg (by positivity) (vacuumPlanar_rootEnvelope_nonneg _ _ _ _ _ _ _)
  have hf := ((summable_prod_of_nonneg hnonneg).mp h).1 ⟨n,z⟩
  let W := (ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2)) * correctionRetainedWordWeight κ s z
  have hW : 0 < W := by unfold W correctionRetainedWordWeight; positivity
  have hR (i : OrderedFieldRoot) :
      vacuumPlanarCorrectionSectorRoot gc E typ κ ρ s ⟨n,z⟩ i =
        W * vacuumPlanarCorrectionRootEnvelope gc E e (n+2) α x i := by
    unfold vacuumPlanarCorrectionSectorRoot
    dsimp only
    rw [he]
    exact congrArg (W * ·) (vacuumPlanarCorrectionRootEnvelope_translate_of_input gc E t f (hE t) e _ α x i)
  exact (summable_mul_left_iff hW.ne').mp (hf.congr hR)

end TiltedIsing.Impl.RG.Packet3

