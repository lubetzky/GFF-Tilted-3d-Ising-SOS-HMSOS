-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticeActivity

/-!
# Translation of constrained one-step preimages

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: translating all columns, their transverse coordinates,
and their prescribed charges preserves the constrained defect problem.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem latticeShiftSpin_phasePath (v : Cube) (σ : Cube → Bool) (b : Bool) (x y : Cube)
    (h : footprintPhasePath σ b x y) :
    footprintPhasePath (latticeShiftSpin v σ) b (x - v) (y - v) := by
  induction h with
  | refl => exact .refl
  | @tail y z h hyz ih =>
    apply ih.tail
    refine ⟨by simpa [latticeShiftSpin] using hyz.1,
      by simpa [latticeShiftSpin] using hyz.2.1, ?_⟩
    simpa [TiltedIsing.StarAdj, Prod.ext_iff, Prod.sub_def] using hyz.2.2

theorem latticeShiftSpin_phaseTail (v : Cube) (σ : Cube → Bool) (b : Bool) (x : Cube)
    (h : footprintPhaseTail σ b x) :
    footprintPhaseTail (latticeShiftSpin v σ) b (x - v) := by
  cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · obtain ⟨u, R, hx, hy, hz, htail⟩ := h
    refine ⟨u - (v.1, v.2.1), R - v.2.2, ?_, ?_, ?_, ?_⟩
    · simpa [Prod.sub_def] using congrArg (fun n => n - v.1) hx
    · simpa [Prod.sub_def] using congrArg (fun n => n - v.2.1) hy
    · change R - v.2.2 ≤ x.2.2 - v.2.2; omega
    · intro z hz
      simpa [latticeShiftSpin, Prod.add_def, Prod.sub_def] using htail (z + v.2.2) (by omega)
  · obtain ⟨u, L, hx, hy, hz, htail⟩ := h
    refine ⟨u - (v.1, v.2.1), L - v.2.2, ?_, ?_, ?_, ?_⟩
    · simpa [Prod.sub_def] using congrArg (fun n => n - v.1) hx
    · simpa [Prod.sub_def] using congrArg (fun n => n - v.2.1) hy
    · change x.2.2 - v.2.2 < L - v.2.2; omega
    · intro z hz
      simpa [latticeShiftSpin, Prod.add_def, Prod.sub_def] using htail (z + v.2.2) (by omega)

theorem latticeShiftSpin_noBubble (v : Cube) (σ : Cube → Bool) (h : PlaneNoBubble σ) :
    PlaneNoBubble (latticeShiftSpin v σ) := by
  refine ⟨latticeShiftSpin_ends v σ h.1, ?_, ?_⟩
  · intro c hc
    obtain ⟨y, hp, hy⟩ := h.2.1 (c + v) hc
    refine ⟨y - v, ?_, latticeShiftSpin_phaseTail v σ true y hy⟩
    simpa only [footprintPhasePath, OccupiedPath, VacantPath, add_sub_cancel_right] using latticeShiftSpin_phasePath v σ true _ _ hp
  · intro c hc
    obtain ⟨y, hp, hy⟩ := h.2.2 (c + v) hc
    refine ⟨y - v, ?_, latticeShiftSpin_phaseTail v σ false y hy⟩
    simpa only [footprintPhasePath, OccupiedPath, VacantPath, add_sub_cancel_right] using latticeShiftSpin_phasePath v σ false _ _ hp

theorem latticeShiftSpin_sosSpin (v : Cube) (h : Square → ℤ) :
    latticeShiftSpin v (sosSpin h) = sosSpin (latticeShiftHeight v h) := by
  funext c
  simp [latticeShiftSpin, latticeShiftHeight, sosSpin, Prod.add_def, lt_sub_iff_add_lt]

theorem latticeShiftSpin_charge (v : Cube) (σ : Cube → Bool) (h : Square → ℤ)
    (hσ : IsAdmissiblePreimage σ h) (x : Square) :
    charge (column (latticeShiftSpin v σ) x) = latticeShiftHeight v h x := by
  have hq := charge_shift (column σ (x + (v.1, v.2.1))) (hσ.1.1 _) (-v.2.2)
  rw [latticeShiftSpin_column]
  have hc : charge (column σ (x + (v.1, v.2.1))) = h (x + (v.1, v.2.1)) := hσ.2 _
  simpa only [sub_neg_eq_add, neg_neg, hc, sub_eq_add_neg, latticeShiftHeight] using hq

theorem latticeShiftSpin_support (v : Cube) (σ : Cube → Bool) (D : Finset Square)
    (hs : defectSupport σ = (D : Set Square)) :
    defectSupport (latticeShiftSpin v σ) = (latticeShiftSupport v D : Set Square) := by
  ext x
  simp only [defectSupport, Set.mem_setOf_eq, latticeShiftSpin_dots, Finset.mem_coe,
    mem_latticeShiftSupport]
  exact Set.ext_iff.mp hs (x + (v.1, v.2.1))

/-- Lattice translations preserve admissibility, charge, exact support,
energy, and the two additional transverse monotonicities. -/
theorem latticeShiftSpin_mem (v : Cube) (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ HMSOSOneStepPreimages h D E) :
    latticeShiftSpin v σ ∈ HMSOSOneStepPreimages (latticeShiftHeight v h)
      (latticeShiftSupport v D) E := by
  have hNB : PlaneNoBubble (latticeShiftSpin v σ) :=
    latticeShiftSpin_noBubble v σ ⟨hσ.1.1.1.1, hσ.1.1.1.2.1, hσ.1.1.1.2.2.1⟩
  have hout : ∀ x, x ∉ latticeShiftSupport v D →
      column (latticeShiftSpin v σ) x = column (sosSpin (latticeShiftHeight v h)) x := by
    intro x hx
    rw [← latticeShiftSpin_sosSpin, latticeShiftSpin_column, latticeShiftSpin_column]
    have hx' : x + (v.1, v.2.1) ∉ D := by simpa only [mem_latticeShiftSupport] using hx
    rw [oneStepPreimage_column_outside hσ.1 hx']
  have hpert : FiniteSOSPerturbation (latticeShiftSpin v σ) (latticeShiftHeight v h) := by
    apply finiteSOSPerturbation_of_finite_column_support _ _ hNB.1
    apply (latticeShiftSupport v D).finite_toSet.subset
    intro x hx
    by_contra hn
    exact hx (hout x hn)
  have hadm : AdmissibleOneStep (latticeShiftSpin v σ) := by
    apply (admissibleOneStep_iff_planeNoBubble _).mpr
    refine ⟨hNB, ?_⟩
    intro b b' hb hb'
    exact planeNoBubble_samePlaquetteComponent _ _ hpert hNB hb hb'
  refine ⟨⟨⟨hadm, latticeShiftSpin_charge v σ h hσ.1.1⟩,
    latticeShiftSpin_support v σ D hσ.1.2.1, ?_⟩, ?_⟩
  · rw [latticeShiftSpin_excess]
    exact hσ.1.2.2
  · have hstep (c : Cube) (i : Fin 3) :
        stepCube c i + v = stepCube (c + v) i := by
      fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.add_def] <;> ring
    constructor
    · intro c
      simpa only [latticeShiftSpin, hstep] using hσ.2.1 (c + v)
    · intro c
      simpa only [latticeShiftSpin, hstep] using hσ.2.2 (c + v)

end
end TiltedIsing.Impl.Lozenge
