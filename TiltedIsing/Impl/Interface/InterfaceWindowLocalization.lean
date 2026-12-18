-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWindowLowerLocalization
public import TiltedIsing.Impl.Interface.InterfaceBoxChart

/-! # Localization of window histories on the box chart, from the third stage

See the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].  The localization
`InterfaceHistoryLocalized K ch` of a complete history on a chart has three clauses: the two lower
stages agree with the reference `φ` off the sheet, and the interface agrees with `φ` off the sheet.
The two lower clauses are `interfaceWindow_lower_localization` (PROVEN).  The third clause splits as
`interface = finalSurface` off the sheet (the third stage, `InterfaceThirdStageLocalized`) and
`finalSurface = φ` off the sheet (the lower clause).  This module proves the assembly
`interfaceWindow_localized_of_thirdStage`:

PROVEN UNDER FURTHER ASSUMPTIONS: the box localization of every window history, assuming
`InterfaceThirdStageLocalized` (the third-stage statement, NOT proved here).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **The third stage of a history is localized on a finite sheet `S`** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]): the interface
agrees with the final surface of the lower stages off the quotient image of `S`. -/
def InterfaceThirdStageLocalized (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (S : Finset Cube) :
    Prop :=
  ∀ c : Cube, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (S : Set Cube) →
    K.interface c = K.lower.finalSurface c

/-- **Box localization of a window history, from the third stage.** Fix a torus with
`c n ≤ Θ₁, Θ₂`, a coordinate box `[L, U]` of widths at most `w` with `w + 14 < c n`, and a window `W` of
faces each of which is the quotient of a reference face based in the box.  A complete history whose old
base footprints lie in `W` is localized on the box chart `interfaceBoxChart`, provided its third stage
is localized on the box window.  PROVEN UNDER FURTHER ASSUMPTIONS (`h3`, the third stage). -/
theorem interfaceWindow_localized_of_thirdStage (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w + 14 < c * (n : ℝ))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox L U ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hK : K.FootprintsIn (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))))
    (h3 : InterfaceThirdStageLocalized K (planarHistory_boxWindow L U)) :
    InterfaceHistoryLocalized K (interfaceBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U w hw hn) := by
  let A := planarHistory_windowFaceMask φ.1 (planarHistory_cubeBox L U)
  have hAmem (q : OrientedReferenceFace) : q ∈ A ↔
      q.1.1 ∈ planarHistory_cubeBox L U ∧ q ∈ orientedReferenceFaces φ.1 :=
    planarHistory_mem_windowFaceMask _ _ q
  have hlow := interfaceWindow_lower_localization (φ := φ) (hφ := hφ) A
    (fun q hq => ((hAmem q).mp hq).2) L U
    (fun q hq => (planarHistory_mem_cubeBox L U q.1.1).mp ((hAmem q).mp hq).1)
    (fun i => interfaceBox_transverseEmbedding n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U w hw (by linarith)
      (i.castAdd 1))
    W (fun q hq => by
      obtain ⟨r, hr, hrb, hrq⟩ := hWbox q hq
      exact ⟨r, (hAmem r).mpr ⟨hrb, hr⟩, hrq⟩) K hK
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact hlow x hx
  · exact (h3 x hx).trans (hlow x hx).2

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceWindow_localized_of_thirdStage`

Source: `lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]), the anchoring the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].
Lean: a torus with `c n ≤ Θ₁, Θ₂`, a coordinate box `[L, U]` with widths at most `w` and `w + 14 < c n` (the
constants of `interfaceBoxChart`), a window `W` of faces each based in the box (`hWbox`), a complete
history `K` whose old base footprints lie in `W` (`hK`), conclusion
`InterfaceHistoryLocalized K (interfaceBoxChart ...)` (the definition of
`InterfacePerturbedPlanarHistoryLift`).  Quantifier order: torus, constants, box, window, history.
PROVEN UNDER FURTHER ASSUMPTIONS: `h3 : InterfaceThirdStageLocalized K (planarHistory_boxWindow L U)`.  The two
lower clauses are `interfaceWindow_lower_localization` (proved).  `hK` is discharged for a window history by
`(interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).2`.
-/
