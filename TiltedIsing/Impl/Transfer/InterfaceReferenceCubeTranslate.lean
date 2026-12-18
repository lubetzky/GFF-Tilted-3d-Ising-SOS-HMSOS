-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceStationarityReduction
public import TiltedIsing.Impl.Transfer.InterfacePalmHistoryExplicit
public import TiltedIsing.Impl.Interface.InterfaceReferenceCubeTilted

/-! # Translation covariance of the reference surface and of the reference cube

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the reference cube over a diagonal site, the origin of the
relative coordinates of the joint carrier) and the proof of Proposition 6.19 [`prop:physical-interface-law`] (translation of interfaces).  For a
cube translation `w` of a diagonal history `D`, the reference surface of the translated history is the
translate of the reference surface of `D` by `w + (j,j,j)` for some diagonal renormalization `j` (the
strip renormalization of the orbit correspondence), and the reference cube over the shifted site is
the shifted reference cube.  These are the reference-data inputs of the covariance of the encoder
(`InterfaceEncoderTranslationCovariant`); the covariance itself is not proved here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The occupied parameters over the shifted site of a translated spin field. -/
theorem referenceOccupiedParams_cubeTranslate (φ : Cube → Bool) (w : Cube) (x : ℤ × ℤ) :
    referenceOccupiedParams (physicalInterfaceCubeTranslate w φ) (x + diagProj w) =
      (fun k => k + w.2.2) '' referenceOccupiedParams φ x := by
  ext k
  simp only [referenceOccupiedParams, Set.mem_setOf_eq, physicalInterfaceCubeTranslate,
    Set.mem_image]
  constructor
  · intro hk
    refine ⟨k - w.2.2, ?_, by ring⟩
    have e := diagonalFibrePoint_add_diagProj x w (k - w.2.2)
    rw [sub_add_cancel] at e
    rw [e, add_sub_cancel_right] at hk
    exact hk
  · rintro ⟨j, hj, rfl⟩
    rw [diagonalFibrePoint_add_diagProj, add_sub_cancel_right]
    exact hj

/-- **Covariance of the reference cube under cubic translation**: the reference cube of the
translated field over the shifted site is the translate of the reference cube (at every site of the
occupied locus, which is every site for a tilted configuration). -/
theorem referenceCube_cubeTranslate (φ : Cube → Bool) (w : Cube) (x : ℤ × ℤ)
    (hne : (referenceOccupiedParams φ x).Nonempty)
    (hbdd : BddAbove (referenceOccupiedParams φ x)) :
    referenceCube (physicalInterfaceCubeTranslate w φ) (x + diagProj w) =
      referenceCube φ x + w := by
  have hparam : referenceCubeParam (physicalInterfaceCubeTranslate w φ) (x + diagProj w) =
      referenceCubeParam φ x + w.2.2 := by
    unfold referenceCubeParam
    rw [referenceOccupiedParams_cubeTranslate φ w x]
    have hbdd' : BddAbove ((fun k => k + w.2.2) '' referenceOccupiedParams φ x) :=
      ⟨sSup (referenceOccupiedParams φ x) + w.2.2, by
        rintro _ ⟨j, hj, rfl⟩
        exact add_le_add_left (le_csSup hbdd hj) _⟩
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨j, hj, rfl⟩
      exact add_le_add_left (le_csSup hbdd hj) _
    · have hm : sSup (referenceOccupiedParams φ x) ∈ referenceOccupiedParams φ x :=
        Int.csSup_mem hne hbdd
      exact le_csSup hbdd' ⟨_, hm, rfl⟩
  unfold referenceCube
  rw [hparam, diagonalFibrePoint_add_diagProj]

/-- The reference surface of a diagonal history is the three-stage image of its interface. -/
theorem interfaceReferenceSurface_eq_image (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    (interfaceReferenceSurface D.1).1 = D.2.2.1.image := by
  obtain ⟨p, rfl⟩ := (interfacePairEquiv n Θ₁ Θ₂).surjective D
  have h := congrArg InterfacePhysicalHistory.reference (interfaceHistoryRead_eq_tetrisHistory p.2)
  exact h

/-- **Covariance of the reference surface**: for every cube translation `w` of a diagonal history `D`
there is a diagonal renormalization `j` with
`ref(tau_w D) = tau_{w + (j,j,j)} ref(D)` (the translate of the interface is brought back into the
volume strip by the diagonal action `(j,j,j)`). -/
theorem interfaceReferenceSurface_translate (w : Cube) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    ∃ j : ℤ, (interfaceReferenceSurface (interfaceDiagonalTranslate n Θ₁ Θ₂ w D).1).1 =
      physicalInterfaceCubeTranslate (w + (j, j, j)) (interfaceReferenceSurface D.1).1 := by
  let D' := interfaceDiagonalTranslate n Θ₁ Θ₂ w D
  have h1 : physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D' =
      interfaceOrbitTranslate n Θ₁ Θ₂ w (physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D) := by
    simp [D', interfaceDiagonalTranslate]
  rw [physicalInterfaceDiagonalHistoryOrbit_eq_mk, physicalInterfaceDiagonalHistoryOrbit_eq_mk] at h1
  obtain ⟨k, hk⟩ := Quotient.exact h1
  have hk' : physicalInterfaceCubeTranslateAction w D.2.2.1 =
      physicalInterfaceCubeTranslateAction (k, k, k) D'.2.2.1 := hk
  have hI : D'.2.2.1 = physicalInterfaceCubeTranslateAction ((-k, -k, -k) + w) D.2.2.1 := by
    have := congrArg (physicalInterfaceCubeTranslateAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      (-k, -k, -k)) hk'
    rw [physicalInterfaceCubeTranslateAction_add, physicalInterfaceCubeTranslateAction_add] at this
    have h0 : ((-k, -k, -k) : Cube) + (k, k, k) = (0, 0, 0) := by ext <;> simp
    rw [h0, physicalInterfaceCubeTranslateAction_zero] at this
    exact this.symm
  refine ⟨-k, ?_⟩
  rw [interfaceReferenceSurface_eq_image, interfaceReferenceSurface_eq_image, hI,
    physicalInterfaceImage_cubeTranslate]
  congr 1
  ext <;> simp [add_comm]

/-- **Covariance of the reference cube of a translated diagonal history**: there is a diagonal
renormalization `j` such that, over every site `x`, the reference cube of the translated history over
the shifted site `x + diagProj w` is the reference cube of `D` over `x` translated by `w + (j,j,j)`
(unconditional: every diagonal fibre of the periodic reference has an occupied cube and is bounded
above, `referenceOccupiedParams_nonempty_of_tilted`). -/
theorem interfaceReferenceCube_translate (w : Cube) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    ∃ j : ℤ, ∀ x : ℤ × ℤ,
      referenceCube (interfaceReferenceSurface (interfaceDiagonalTranslate n Θ₁ Θ₂ w D).1).1
          (x + diagProj w) =
        referenceCube (interfaceReferenceSurface D.1).1 x + (w + (j, j, j)) := by
  obtain ⟨j, hj⟩ := interfaceReferenceSurface_translate w D
  refine ⟨j, fun x => ?_⟩
  obtain ⟨K, hK⟩ := (interfaceReferenceSurface D.1).2
  have hne := referenceOccupiedParams_nonempty_of_tilted hK x
  have hbdd := referenceOccupiedParams_bddAbove_of_tilted hK x
  have hdp : diagProj (w + (j, j, j)) = diagProj w := by
    simp [diagProj, Prod.fst_add, Prod.snd_add]
  rw [hj, ← hdp, referenceCube_cubeTranslate _ _ x hne hbdd]

/-! ## Statement

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the reference cube over `x`, the highest occupied cube of the monotone
reference on the diagonal fibre), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (relative coordinates), the proof of Proposition 6.19 [`prop:physical-interface-law`].
Lean: `referenceCube_cubeTranslate` (PROVEN; hypotheses: the fibre over `x` has an occupied cube and is
bounded above), `interfaceReferenceSurface_translate` and `interfaceReferenceCube_translate`
(PROVEN, unconditional; `w` any cube vector, `D` any diagonal history, then `j` depending on `(w, D)`
and the statement is uniform over the sites `x`).  They show that the reference data of the translated
history is the translated reference data, as needed by the covariance of the encoder.  NOT proved: the
covariance of the encoder itself (base field, atoms, groups, enlargement, planar relative pattern). -/

end

end TiltedIsing.Impl.Transfer

end
