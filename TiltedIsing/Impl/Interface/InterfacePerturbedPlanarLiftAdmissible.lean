-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarVerticalLift
public import TiltedIsing.Impl.Interface.FirstFiberBudgetPressure
public import TiltedIsing.Impl.Sos.SmallLocalityFamilyLift

/-! # Planar admissibility of a localized lift of a bubble-free periodic configuration

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], part 3
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: "Transport a same-sign first-exit path, including its possible edge-step, using the anchored coordinates. Its finite portion within the support is unchanged; its first exterior cube has the same spin and lies on an unchanged column of the transported graph `𝒮`. Continue vertically there to the appropriate end").

A periodic bubble-free configuration `σ` (a finite tilted carrier with `IsBubbleFree`) is a
`PlaneNoBubble` configuration on the covering plane (`interfaceBubbleFree_planeNoBubble`). Its
localized lift `interfaceLiftSpin φ σ S` (the configuration on the chosen sheet `S`, the reference `φ`
elsewhere) is admissible on the plane as soon as the lift of the reference `F` of the same stage is
an SOS spin: the first-exit argument
`interfacePerturbedPlanarVerticalLift_admissible_of_firstExit` applies with the columns changed
relative to the lifted reference as the support, and the injectivity of the physical projection on
the cylinder over the transverse chart `V` transfers values between the periodic and the planar side.
No bound on the heights of the changed cubes is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- The localized lift of a periodic configuration `σ` to the plane: `σ` on the chosen sheet `S`, the
reference `φ` elsewhere. Pointwise form of `LocalCopy.lift`. -/
def interfaceLiftSpin (φ σ : Cube → Bool) (S : Set Cube) : Cube → Bool :=
  fun x => if x ∈ S then σ x else φ x

theorem interfaceLiftSpin_of_mem {φ σ : Cube → Bool} {S : Set Cube} {x : Cube} (hx : x ∈ S) :
    interfaceLiftSpin φ σ S x = σ x := by simp [interfaceLiftSpin, hx]

theorem interfaceLiftSpin_of_notMem {φ σ : Cube → Bool} {S : Set Cube} {x : Cube} (hx : x ∉ S) :
    interfaceLiftSpin φ σ S x = φ x := by simp [interfaceLiftSpin, hx]

/-- Pointwise form of `LocalCopy.lift`: lifting a localized periodic surface is `interfaceLiftSpin`. -/
theorem interfaceLiftSpin_eq_lift (φ X : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube)
    (hX : ∀ c : Cube, qCube c ∉ qCube '' S → X.1 c = φ.1 c) :
    (LocalCopy.lift qCube (sosSmallLocality_surfaceSpin φ) S
      (sosSmallLocality_localizedSurfaceState φ X S hX)).1 = interfaceLiftSpin φ.1 X.1 S := rfl

/-- **The localized lift of a bubble-free periodic configuration is admissible on the plane.**
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].) Hypotheses: `σ` localized on the projected sheet (`hσloc`: off the
projected sheet it is the reference), plane-no-bubble as a configuration on the cover
(`hσ`; this is `interfaceBubbleFree_planeNoBubble` for a bubble-free finite tilted carrier), the lift of
the stage reference `F` is an SOS spin (`hF`), and the transverse chart: `V` injects into the transverse torus, contains the squares of the sheet and the `∗`-
neighbours of the squares of the sheet. -/
theorem interfaceLiftSpin_admissible
    (φ σ F : Cube → Bool) (S : Set Cube) (V : Set Square)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) V)
    (hSV : S ⊆ axisPlanePoint 2 ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint 2 '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hσloc : ∀ c : Cube, qCube c ∉ qCube '' S → σ c = φ c)
    (hσ : PlaneNoBubble σ)
    (hF : ∃ h : Square → ℤ, interfaceLiftSpin φ F S = sosSpin h) :
    AdmissibleOneStep (interfaceLiftSpin φ σ S) := by
  obtain ⟨h, hh⟩ := hF
  have hinj := sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ 2 V hV
  let J := interfaceLiftSpin φ σ S
  let D : Set Square := {x | ∃ z, J (x.1, x.2, z) ≠ interfaceLiftSpin φ F S (x.1, x.2, z)}
  -- values of `σ` and `J` agree on every cube over `V`
  have hVagree : ∀ c : Cube, squareOfCube c ∈ V → σ c = J c := by
    intro c hc
    by_cases hcS : c ∈ S
    · exact (interfaceLiftSpin_of_mem hcS).symm
    · refine (hσloc c ?_).trans (interfaceLiftSpin_of_notMem hcS).symm
      rintro ⟨s, hs, hsc⟩
      exact hcS (hinj (hSV hs) hc hsc ▸ hs)
  have hDV : ∀ x ∈ D, x ∈ axisPlanePoint 2 '' S := by
    rintro x ⟨z, hz⟩
    by_cases hmem : (x.1, x.2, z) ∈ S
    · exact ⟨_, hmem, rfl⟩
    · exact absurd ((interfaceLiftSpin_of_notMem hmem).trans
        (interfaceLiftSpin_of_notMem hmem).symm) hz
  refine interfacePerturbedPlanarVerticalLift_admissible_of_firstExit σ J D h hσ ?_ ?_ ?_
  · intro c hc
    exact hVagree c (by
      obtain ⟨s, hs, hsc⟩ := hDV _ hc
      exact hsc ▸ hSV hs)
  · intro c hc
    have hcol : J c = interfaceLiftSpin φ F S c := by
      by_contra hne
      exact hc ⟨c.2.2, hne⟩
    exact hcol.trans (congrFun hh c)
  · intro c d hc hd hadj
    have hcV : squareOfCube c ∈ V := by
      obtain ⟨s, hs, hsc⟩ := hDV _ hc
      exact hsc ▸ hSV hs
    have hdV : squareOfCube d ∈ V := by
      rcases starAdj_squareProjection hadj with heq | hsq
      · exact heq ▸ hcV
      · obtain ⟨s, hs, hsc⟩ := hDV _ hc
        exact hstar _ ⟨s, hs, hsc⟩ _ hsq
    exact hVagree d hdV

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceLiftSpin_admissible`

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (copied components pass the same
admissibility tests, in particular the no-bubble test: first-exit path, unchanged exterior column,
vertical continuation; no restriction on the heights of changed cubes). Lean: for plain spin fields
`φ σ F : Cube → Bool`, a sheet `S` and a transverse chart `V` of the vertical axis (`V` injective into
`AxisSquareTorus n Θ₁ Θ₂ 2`, `S ⊆ axisPlanePoint 2 ⁻¹' V`, `∗`-neighbours of the squares of `S` in `V`),
`σ` equal to `φ` off the projected sheet (`hσloc`), `σ` plane-no-bubble (`hσ`; for a bubble-free finite
tilted carrier this is `interfaceBubbleFree_planeNoBubble`), and the sheet-lift of the stage reference `F`
an SOS spin (`hF`): the sheet-lift `interfaceLiftSpin φ σ S` is `AdmissibleOneStep`. Hypotheses are the
chart data of the two-step lift and the first-exit setting; none is a source premise.
-/
