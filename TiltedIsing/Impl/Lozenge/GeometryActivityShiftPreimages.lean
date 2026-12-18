-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityShift

/-!
# Translation of constrained one-step preimages

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: translating all columns, their transverse coordinates,
and their prescribed charges preserves the constrained defect problem.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem diagonalShiftSpin_phasePath (k : ℤ) (σ : Cube → Bool) (b : Bool) (x y : Cube)
    (h : footprintPhasePath σ b x y) :
    footprintPhasePath (diagonalShiftSpin k σ) b (x - (k, k, k)) (y - (k, k, k)) := by
  induction h with
  | refl => exact .refl
  | @tail y z h hyz ih =>
    apply ih.tail
    refine ⟨by simpa [diagonalShiftSpin] using hyz.1,
      by simpa [diagonalShiftSpin] using hyz.2.1, ?_⟩
    simpa [TiltedIsing.StarAdj, Prod.ext_iff, Prod.sub_def] using hyz.2.2

theorem diagonalShiftSpin_phaseTail (k : ℤ) (σ : Cube → Bool) (b : Bool) (x : Cube)
    (h : footprintPhaseTail σ b x) :
    footprintPhaseTail (diagonalShiftSpin k σ) b (x - (k, k, k)) := by
  cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · obtain ⟨v, R, hx, hy, hz, htail⟩ := h
    refine ⟨v - (k, k), R - k, ?_, ?_, ?_, ?_⟩
    · simpa [Prod.sub_def] using congrArg (fun n => n - k) hx
    · simpa [Prod.sub_def] using congrArg (fun n => n - k) hy
    · change R - k ≤ x.2.2 - k; omega
    · intro z hz
      simpa [diagonalShiftSpin, Prod.add_def, Prod.sub_def] using htail (z + k) (by omega)
  · obtain ⟨v, L, hx, hy, hz, htail⟩ := h
    refine ⟨v - (k, k), L - k, ?_, ?_, ?_, ?_⟩
    · simpa [Prod.sub_def] using congrArg (fun n => n - k) hx
    · simpa [Prod.sub_def] using congrArg (fun n => n - k) hy
    · change x.2.2 - k < L - k; omega
    · intro z hz
      simpa [diagonalShiftSpin, Prod.add_def, Prod.sub_def] using htail (z + k) (by omega)

theorem diagonalShiftSpin_noBubble (k : ℤ) (σ : Cube → Bool) (h : PlaneNoBubble σ) :
    PlaneNoBubble (diagonalShiftSpin k σ) := by
  refine ⟨diagonalShiftSpin_ends k σ h.1, ?_, ?_⟩
  · intro c hc
    obtain ⟨y, hp, hy⟩ := h.2.1 (c + (k, k, k)) hc
    refine ⟨y - (k, k, k), ?_, diagonalShiftSpin_phaseTail k σ true y hy⟩
    simpa only [footprintPhasePath, OccupiedPath, VacantPath, add_sub_cancel_right] using diagonalShiftSpin_phasePath k σ true _ _ hp
  · intro c hc
    obtain ⟨y, hp, hy⟩ := h.2.2 (c + (k, k, k)) hc
    refine ⟨y - (k, k, k), ?_, diagonalShiftSpin_phaseTail k σ false y hy⟩
    simpa only [footprintPhasePath, OccupiedPath, VacantPath, add_sub_cancel_right] using diagonalShiftSpin_phasePath k σ false _ _ hp

theorem diagonalShiftSpin_sosSpin (k : ℤ) (h : Square → ℤ) :
    diagonalShiftSpin k (sosSpin h) = sosSpin (diagonalShiftHeight k h) := by
  funext c
  simp [diagonalShiftSpin, diagonalShiftHeight, sosSpin, Prod.add_def, lt_sub_iff_add_lt]

theorem diagonalShiftSpin_charge (k : ℤ) (σ : Cube → Bool) (h : Square → ℤ)
    (hσ : IsAdmissiblePreimage σ h) (x : Square) :
    charge (column (diagonalShiftSpin k σ) x) = diagonalShiftHeight k h x := by
  have hq := charge_shift (column σ (x + (k, k))) (hσ.1.1 _) (-k)
  rw [diagonalShiftSpin_column]
  have hc : charge (column σ (x + (k, k))) = h (x + (k, k)) := hσ.2 _
  simpa only [sub_neg_eq_add, neg_neg, hc, sub_eq_add_neg, diagonalShiftHeight] using hq

theorem diagonalShiftSpin_support (k : ℤ) (σ : Cube → Bool) (D : Finset Square)
    (hs : defectSupport σ = (D : Set Square)) :
    defectSupport (diagonalShiftSpin k σ) = (diagonalShiftSupport k D : Set Square) := by
  ext x
  simp only [defectSupport, Set.mem_setOf_eq, diagonalShiftSpin_dots, Finset.mem_coe,
    mem_diagonalShiftSupport]
  exact Set.ext_iff.mp hs (x + (k, k))

/-- Diagonal shifts preserve admissibility, charge, exact support,
energy, and the two additional transverse monotonicities. -/
theorem diagonalShiftSpin_mem (k : ℤ) (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ HMSOSOneStepPreimages h D E) :
    diagonalShiftSpin k σ ∈ HMSOSOneStepPreimages (diagonalShiftHeight k h)
      (diagonalShiftSupport k D) E := by
  have hNB : PlaneNoBubble (diagonalShiftSpin k σ) :=
    diagonalShiftSpin_noBubble k σ ⟨hσ.1.1.1.1, hσ.1.1.1.2.1, hσ.1.1.1.2.2.1⟩
  have hout : ∀ x, x ∉ diagonalShiftSupport k D →
      column (diagonalShiftSpin k σ) x = column (sosSpin (diagonalShiftHeight k h)) x := by
    intro x hx
    rw [← diagonalShiftSpin_sosSpin, diagonalShiftSpin_column, diagonalShiftSpin_column]
    have hx' : x + (k, k) ∉ D := by simpa only [mem_diagonalShiftSupport] using hx
    rw [oneStepPreimage_column_outside hσ.1 hx']
  have hpert : FiniteSOSPerturbation (diagonalShiftSpin k σ) (diagonalShiftHeight k h) := by
    apply finiteSOSPerturbation_of_finite_column_support _ _ hNB.1
    apply (diagonalShiftSupport k D).finite_toSet.subset
    intro x hx
    by_contra hn
    exact hx (hout x hn)
  have hadm : AdmissibleOneStep (diagonalShiftSpin k σ) := by
    apply (admissibleOneStep_iff_planeNoBubble _).mpr
    refine ⟨hNB, ?_⟩
    intro b b' hb hb'
    exact planeNoBubble_samePlaquetteComponent _ _ hpert hNB hb hb'
  refine ⟨⟨⟨hadm, diagonalShiftSpin_charge k σ h hσ.1.1⟩,
    diagonalShiftSpin_support k σ D hσ.1.2.1, ?_⟩, ?_⟩
  · rw [diagonalShiftSpin_excess]
    exact hσ.1.2.2
  · have hstep (c : Cube) (i : Fin 3) :
        stepCube c i + (k, k, k) = stepCube (c + (k, k, k)) i := by
      fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.add_def] <;> ring
    constructor
    · intro c
      simpa only [diagonalShiftSpin, hstep] using hσ.2.1 (c + (k, k, k))
    · intro c
      simpa only [diagonalShiftSpin, hstep] using hσ.2.2 (c + (k, k, k))

end
end TiltedIsing.Impl.Lozenge
