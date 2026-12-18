-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneShell
import Mathlib.Tactic

/-! # Native mode multiplicity in the prepared kinetic branch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PhysicalT3Successor

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Two Fourier modes of the same flavour give the same ordered
kinetic site word with its original black and white sites. The mode
is still present in the amplitude of each occurrence. -/
theorem physicalT3KineticSiteWord_diag_eq_of_sameFlavor {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (i j : Fin G.modes)
    (h : (G.grid i).1 = (G.grid j).1) (x : Fin 2 → Q[T]) :
    physicalT3KineticSiteWord G i i x = physicalT3KineticSiteWord G j j x := by
  funext b
  fin_cases b <;>
    simp [physicalT3KineticSiteWord, physicalT3KineticModeWord, physicalT3AssignedSlotLabel, h]

/-- The full diagonal fibre at a fixed receiving word is the character
group of that flavour. Both site positions and the two derivative
labels are fixed by the word; only the native frequency can vary. -/
@[expose] noncomputable def physicalT3PreparedKineticFibreEquiv
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (f : Fin 2)
    (χ₀ : AddChar Q[T] ℂ) (x : Fin 2 → Q[T]) :
    let i₀ := G.grid.symm (f, χ₀)
    let v : QuotientWord T := ⟨2, physicalT3KineticSiteWord G i₀ i₀ x⟩
    PreparedDiagonalOccurrence G [] v ≃ AddChar Q[T] ℂ := by
  intro i₀ v
  let Fibre := PreparedDiagonalOccurrence G [] v
  let lift (χ : AddChar Q[T] ℂ) : Fibre := by
    let i := G.grid.symm (f, χ)
    refine ⟨(i, x), rfl, ?_⟩
    change (⟨2, physicalT3KineticSiteWord G i i x⟩ : QuotientWord T) = v
    rw [physicalT3KineticSiteWord_diag_eq_of_sameFlavor G i i₀ (by simp [i, i₀]) x]
  refine ⟨fun a => (G.grid a.val.1).2, lift, ?_, fun χ => ?_⟩
  · intro a
    let i := a.val.1
    let y := a.val.2
    have hword : physicalT3KineticSiteWord G i i y = physicalT3KineticSiteWord G i₀ i₀ x :=
      (Sigma.mk.inj_iff.mp a.property.2).2.eq
    have hy : y = x :=
      funext fun b => congrArg (fun w => (w b).2) hword
    have hb := congrArg (fun w => (w (0 : Fin 2)).1.1.val) hword
    simp only [physicalT3KineticSiteWord, physicalT3KineticModeWord, Matrix.cons_val_zero,
      physicalT3AssignedSlotLabel, Equiv.symm_apply_apply, jetBlackLabel] at hb
    have hf : (G.grid i).1 = f := by
      simp only [i₀, Equiv.apply_symm_apply] at hb
      exact Fin.ext (by omega)
    apply Subtype.ext
    apply Prod.ext
    · change G.grid.symm (f, (G.grid i).2) = i
      rw [← hf, Prod.mk.eta, Equiv.symm_apply_apply]
    · exact hy.symm
  · change (G.grid (G.grid.symm (f, χ))).2 = χ
    rw [Equiv.apply_symm_apply]

/-- The independent signed torus kinetic coefficient can be summed at
the fixed receiving word before comparing with the single plane
coordinate. Every mode still carries its native multiplier. -/
theorem physicalT3PreparedKineticFibre_sum_eq_characterSum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (f : Fin 2)
    (χ₀ : AddChar Q[T] ℂ) (x : Fin 2 → Q[T]) (D : Fin G.modes → ℂ) :
    let i₀ := G.grid.symm (f, χ₀)
    let v : QuotientWord T := ⟨2, physicalT3KineticSiteWord G i₀ i₀ x⟩
    preparedDiagonalSiteCoefficient G D [] v =
      ∑ χ : AddChar Q[T] ℂ, preparedDiagonalSiteWeight G D (G.grid.symm (f, χ)) x := by
  intro i₀ v
  rw [preparedDiagonalSiteCoefficient_eq_occurrenceSum]
  let e := physicalT3PreparedKineticFibreEquiv G f χ₀ x
  exact (e.symm.sum_comp (fun a : PreparedDiagonalOccurrence G [] v =>
    preparedDiagonalSiteWeight G D a.val.1 a.val.2)).symm

/-- The native S-10 kinetic fibre has two distinct labelled occurrences
at the same receiving word, whereas the P-3b kinetic insertion has one
address at each coordinate. A raw kinetic-to-kinetic equivalence
therefore fails before the signed sum over torus modes. -/
theorem physicalT3PreparedKineticFibre_no_planeSingleEquiv
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (f : Fin 2)
    (χ η : AddChar Q[T] ℂ) (hχη : χ ≠ η) (x : Fin 2 → Q[T]) (c : ℂ) :
    let i := G.grid.symm (f, χ)
    let v : QuotientWord T := ⟨2, physicalT3KineticSiteWord G i i x⟩
    ¬ Nonempty (PreparedDiagonalOccurrence G [] v ≃ (PhysicalT3PlaneRows.single c).Index) := by
  intro i v
  rintro ⟨e⟩
  let t := (physicalT3PreparedKineticFibreEquiv G f χ x).symm.trans e
  exact hχη (t.injective (@Subsingleton.elim Unit inferInstance (t χ) (t η)))

end TiltedIsing.Impl.RG.Packet3

