-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
import Mathlib.Tactic

/-! # Reduction of the spanning hypothesis to the mask monomials 

`Packet9StagedPresentationSpans H` (finite presentation cost of every low-mode positive even
projection) follows from the statement `Packet9StagedMaskPresentable` that every monomial of the
mask is exactly presented by finitely many finite-variation kernels: the cost is a gauge, so the
presentation of a general vector is the finite linear combination of those of the monomials
(subadditivity and homogeneity, `FiniteWindowStagedSeminorm`). The remaining content is
the Fourier inversion: the plain words of Dirac kernels span the monomials of the mask (proved in
`FiniteWindowStagedMaskWords`). -/

@[expose] public section

open MeasureTheory TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Fourier inversion on the mask (proved in `FiniteWindowStagedMaskWords`): every
monomial of the low-mode positive even mask is the exact value of a finite presentation. -/
def Packet9StagedMaskPresentable : Prop :=
  ∀ (w : Window) (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))),
    stagedLowModeMask w S →
    ∃ l : List (StagedTerm w), stagedListValue l = Pi.single S 1

theorem StagedTerm.mass_ne_top {w : Window} (H : ℝ) (j : ℕ) (t : StagedTerm w) :
    t.mass H j ≠ ⊤ := by
  haveI := t.finite_variation
  unfold StagedTerm.mass
  exact ENNReal.mul_ne_top enorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

theorem stagedListMass_ne_top {w : Window} (H : ℝ) (j : ℕ) (l : List (StagedTerm w)) :
    stagedListMass H j l ≠ ⊤ := by
  induction l with
  | nil => simp [stagedListMass]
  | cons t l ih =>
    simp only [stagedListMass, List.map_cons, List.sum_cons] at ih ⊢
    exact ENNReal.add_ne_top.2 ⟨StagedTerm.mass_ne_top H j t, ih⟩

open Classical in
theorem stagedLowModeProjection_eq_sum (w : Window) (y : PreparedCoords w) :
    stagedLowModeProjection w y =
      ∑ S ∈ (Finset.univ.filter fun S => stagedLowModeMask w S),
        y S • (Pi.single S 1 : PreparedCoords w) := by
  classical
  funext S'
  rw [stagedLowModeProjection_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases h : stagedLowModeMask w S' <;> simp [h]

/-- The spanning hypothesis follows from the presentability of the mask monomials. -/
theorem packet9StagedPresentationSpans_of_maskPresentable (hmask : Packet9StagedMaskPresentable)
    (H : ℝ) : Packet9StagedPresentationSpans H := by
  classical
  intro w j y
  have hS : ∀ S ∈ (Finset.univ.filter fun S => stagedLowModeMask w S),
      stagedNuExt w H j (Pi.single S 1 : PreparedCoords w) ≠ ⊤ := by
    intro S hS
    obtain ⟨l, hl⟩ := hmask w S (Finset.mem_filter.1 hS).2
    exact ne_top_of_le_ne_top (stagedListMass_ne_top H j l) (stagedNuExt_le H j l hl)
  rw [stagedLowModeProjection_eq_sum]
  generalize (Finset.univ.filter fun S => stagedLowModeMask w S) = s at hS
  induction s using Finset.induction_on with
  | empty => simp [stagedNuExt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ne_top_of_le_ne_top ?_ (stagedNuExt_add_le w H j _ _)
    refine ENNReal.add_ne_top.2 ⟨?_, ih fun S hS' => hS S (Finset.mem_insert_of_mem hS')⟩
    rw [stagedNuExt_smul]
    exact ENNReal.mul_ne_top enorm_ne_top (hS a (Finset.mem_insert_self a s))

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
