-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateHistory
public import TiltedIsing.Impl.Transfer.InterfaceReferenceCubeTranslate

/-! # The translated diagonal history is the translate of its complete history

See the proof of Proposition 6.19 [`prop:physical-interface-law`].  A complete history over a monotone reference is determined by
its interface (`completeHistory_eq_of_interface`: the lower stages are the Tetris images of the
interface, the defect families are determined by their patches).  Hence the complete history of the
cube translate `tau_w D` of a diagonal history `D = (M, X)` is the translate of `X` by `w + (j,j,j)`
over the reference of the translated tiling (`interfacePair_translate`), which reduces the covariance of
the encoder to a statement about `(M, M', X, u)` with `ref(M') = tau_u ref(M)` and `X' = tau_u X`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- A complete history over a fixed monotone reference is determined by its interface. -/
theorem completeHistory_eq_of_interface {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (X Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (h : X.interface = Y.interface) : X = Y := by
  have hS : X.lower.finalSurface = Y.lower.finalSurface := by
    rw [← X.verticalTetris, ← Y.verticalTetris, h]
  have hH : X.lower.intermediate = Y.lower.intermediate := by
    rw [← X.lower.innerTetris, ← Y.lower.innerTetris, hS]
  have hL : X.lower = Y.lower := sosSmallLocality_history_eq_of_surfaces_eq _ _ hH hS
  have hF : HEq X.verticalDefects Y.verticalDefects :=
    sosSmallLocality_axisFamily_heq_of_patch_eq (congrArg twoStepHistory.finalSurface hL) 2 _ _
      X.verticalSeparated Y.verticalSeparated X.verticalNonempty Y.verticalNonempty
      (X.interfaceIsPatch.symm.trans (h.trans Y.interfaceIsPatch))
  exact physicalInterfaceCompleteHistory_eq_of_core_fields X Y hL hF h

/-- The interface of the complete history of a diagonal history is its interface. -/
theorem interfacePairEquiv_symm_interface (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    ((interfacePairEquiv n Θ₁ Θ₂).symm D).2.interface = D.2.2.1.1 := rfl

/-- **The complete history of the translated diagonal history is the translate of the complete
history** (the proof of Proposition 6.19 [`prop:physical-interface-law`]): for every cube vector `w` and every diagonal
history `D`, there is `j : Z` such that, with `u = w + (j,j,j)`, the reference of the translated
tiling is `tau_u` of the reference of the tiling of `D` and the complete history of `tau_w D` is the
`u`-translate of the complete history of `D`.  PROVEN (quantifier order: `w`, `D`, then `j`, the
reference identity, the history identity). -/
theorem interfacePair_translate (w : Cube) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    ∃ (j : ℤ) (hφ : (interfaceReferenceSurface (interfaceDiagonalTranslate n Θ₁ Θ₂ w D).1).1 =
        physicalInterfaceCubeTranslate (w + (j, j, j)) (interfaceReferenceSurface D.1).1),
      ((interfacePairEquiv n Θ₁ Θ₂).symm (interfaceDiagonalTranslate n Θ₁ Θ₂ w D)).2 =
        interfaceTranslateHistory (hφ0' := sosPhysicalImageReference_monotone
          (interfaceDiagonalTranslate n Θ₁ Θ₂ w D).1) (w + (j, j, j)) hφ
          ((interfacePairEquiv n Θ₁ Θ₂).symm D).2 := by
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
  have hu : w + (-k, -k, -k) = (-k, -k, -k) + w := add_comm _ _
  have hint : D'.2.2.1.1 = physicalInterfaceCubeTranslate (w + (-k, -k, -k)) D.2.2.1.1 := by
    rw [hI, hu]
    rfl
  have hφ : (interfaceReferenceSurface D'.1).1 =
      physicalInterfaceCubeTranslate (w + (-k, -k, -k)) (interfaceReferenceSurface D.1).1 := by
    rw [interfaceReferenceSurface_eq_image, interfaceReferenceSurface_eq_image, hI, ← hu,
      physicalInterfaceImage_cubeTranslate]
  refine ⟨-k, hφ, ?_⟩
  apply completeHistory_eq_of_interface
  rw [interfacePairEquiv_symm_interface]
  exact hint

/-! ## Statement

Source: the proof of Proposition 6.19 [`prop:physical-interface-law`] (whose rooting statements are those of `prop:history-rooting` at depth three, where "The weight is invariant under translating all stages together"), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
Lean: `interfacePair_translate` (PROVEN): for every `w : Cube` and every diagonal history `D` there is
`j : ℤ` such that, with `u = w + (j,j,j)`, the reference of the translated tiling is `tau_u` of the reference
of the tiling of `D` and the complete history of the translated diagonal history is
`interfaceTranslateHistory u _` of the complete history of `D`.  Quantifier order: `w`, `D`, then `j`, the
reference identity, the history identity.  `completeHistory_eq_of_interface`: two complete histories over
the same monotone reference with the same interface are equal (the lower stages are the Tetris images
of the interface, the defect families are determined by their patches).  No premises, no constants. -/

end

end TiltedIsing.Impl.Transfer

end
