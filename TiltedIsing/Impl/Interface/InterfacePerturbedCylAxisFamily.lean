-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylAxisStage

/-! # Families of defects in direction `i`: patch combination and additivity of the excess

The patch combination of a separated family of defects in direction `i` over the cylinder of `P`
is the rotation of the patch combination of the rotated family, and the excess of the combination
is the sum of the excesses (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], the energy telescoping of the
successive sum over the period lattice `Γ_M`). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {R : Cube → Bool}

/-- The patch combination commutes with the rotation of the frame. -/
theorem combineCylAxisDefectFamily_rot (F : Finset (CylAxisDefect P i R))
    (hF : CylAxisDefectFamilySeparated F)
    (hp : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration)) :
    combineCylAxisDefectFamily (cylRot i P) 2 (axisRotatedConfig i R) (cylRotFamily F)
        (cylRotFamily_separated hF) =
      axisRotatedConfig i (combineCylAxisDefectFamily P i R F hF) := by
  funext c'
  have hpt : axisPlanePoint 2 c' = axisPlanePoint i (axisUnrotateCube i c') :=
    axisPlanePoint_two_unrotate c'
  by_cases h : ∃ d ∈ F, axisPlanePoint i (axisUnrotateCube i c') ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hc⟩ := h
    have h1 := combineCylAxisDefectFamily_eq_on_support (cylRotFamily F)
      (cylRotFamily_separated hF) (cylRotDefect d (hp d hd))
      (mem_cylRotFamily.mpr ⟨d, ⟨hd, hp d hd⟩, rfl⟩) c' (by
        change axisPlanePoint 2 c' ∈ cylAxisSupportLift P i d.support
        rw [hpt]; exact hc)
    have h2 := combineCylAxisDefectFamily_eq_on_support F hF d hd (axisUnrotateCube i c') hc
    rw [h1]
    change d.configuration (axisUnrotateCube i c') =
      combineCylAxisDefectFamily P i R F hF (axisUnrotateCube i c')
    rw [h2]
  · push_neg at h
    change _ = combineCylAxisDefectFamily P i R F hF (axisUnrotateCube i c')
    rw [combineCylAxisDefectFamily_eq_off_support F hF _ h]
    have h' : ∀ d' ∈ cylRotFamily F,
        axisPlanePoint 2 c' ∉ cylAxisSupportLift (cylRot i P) 2 d'.support := by
      intro d' hd'
      obtain ⟨d, hd, rfl⟩ := mem_cylRotFamily.mp hd'
      change axisPlanePoint 2 c' ∉ cylAxisSupportLift P i d.support
      rw [hpt]
      exact h d hd.1
    rw [combineCylAxisDefectFamily_eq_off_support (cylRotFamily F) (cylRotFamily_separated hF)
      c' h']
    rfl

/-- The excess of a separated family of defects in direction `i` is the sum of the excesses. -/
theorem cylAxisFamily_energy (hno : CylNoVerticalPeriod (cylRot i P))
    (hfin : CylFiniteIndex (cylRot i P)) (hper : CylPeriodic P R) (hends : HasFiberEnds i R)
    (hanti : AntitoneIn i R) (F : Finset (CylAxisDefect P i R))
    (hne : ∀ d ∈ F, d.support.Nonempty)
    (hp : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration))
    (hsep : CylAxisDefectFamilySeparated F) :
    (cylEnergy P (combineCylAxisDefectFamily P i R F hsep) : ℝ) - cylEnergy P R =
      ∑ d ∈ F, ((cylEnergy P d.configuration : ℝ) - cylEnergy P R) := by
  have hne' : ∀ d' ∈ cylRotFamily F, d'.support.Nonempty := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := mem_cylRotFamily.mp hd'
    exact hne d hd.1
  have h := cylVerticalFamily_energy hno hfin (cylPeriodic_rot hper) (hasVerticalEnds_rot hends)
    (antitoneIn_two_rot hanti) (cylRotFamily F) hne' (cylRotFamily_separated hsep)
  rw [combineCylAxisDefectFamily_rot F hsep hp, cylEnergy_rot, cylEnergy_rot] at h
  rw [h]
  unfold cylRotFamily
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have : ∀ d : {d : CylAxisDefect P i R // PlaneNoBubble (axisRotatedConfig i d.configuration)},
      ((cylEnergy (cylRot i P) (cylRotDefect d.1 d.2).configuration : ℝ) - cylEnergy P R) =
      (cylEnergy P d.1.configuration : ℝ) - cylEnergy P R := by
    intro d
    change ((cylEnergy (cylRot i P) (axisRotatedConfig i d.1.configuration) : ℝ) -
      cylEnergy P R) = _
    rw [cylEnergy_rot]
  rw [Finset.sum_congr rfl (fun d _ => this d)]
  exact Finset.sum_subtype_of_mem
    (fun d : CylAxisDefect P i R => ((cylEnergy P d.configuration : ℝ) - cylEnergy P R)) hp

end
end TiltedIsing.Impl.Interface
end
