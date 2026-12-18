-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import Mathlib.Tactic

/-! # One principal image term, torus versus planar (steps (e2) and (★) combined)

For one BBF summand of a projected canonical tuple — a balanced choice `P` of slots,
a tree `S` with history `h`, and a bijection `σ` of the external slots with the legs
of the row `q` — and one lift (input lifts `Z`, output lift `x`) with its joint image
`(γ, β)` (`hγ`, `hβ`, the form produced by `torusFirstStep_bbfLineLiftEquiv_exists`),
the exactly-closing torus term, multiplied by the torus row phase and the torus input
prefactor, is the planar BBF summand of the lifted patches times the boundary
characters of the lift, the two ordering signs of the planar outputs and the planar
input prefactor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: the lifts of a principal image are consistent in
one planar neighbourhood, and "the periodized propagator … multiplied by unit
phases"). The external lines use the leg representatives `torusFirstStepLegRep`. The
identity is proved when every external slot has the colour opposite to its leg
(`hcol`); otherwise the torus term vanishes
(`torusFirstStep_externalImages_prod_eq_zero_of_colour`), and the vanishing of the
planar summand in that case is NOT yet compiled.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- **The torus term of a colour-mismatched slot assignment vanishes.** If one external
slot has the colour flag of its output representative, the product of the external
images is zero. -/
theorem torusFirstStep_externalImages_prod_eq_zero_of_colour
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) {r t : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : Fin t → HexVertex) (β : Fin t → torusFirstStepModePeriodLattice T) (j₀ : Fin t)
    (h : (slot j₀).2 = (o j₀).2) :
    ∏ j, torusFirstStepProjectedExternalImage T L M D y rB rW p hi z (slot j) (o j) (β j) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j₀)
    (torusFirstStepProjectedExternalImage_eq_zero_of_colour T L M D y rB rW p hi z (slot j₀)
      (o j₀) (β j₀) h)

/-- **The principal term identity.** See the module docstring. The torus labels are
`vT ∘ σ` (`vT` the row generators), the planar labels `genW ∘ σ` (`genW` the window
labels of the lifted colour-reversed outputs, `hk`). -/
theorem torusFirstStep_principalTerm_eq [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β₀ : ℝ} {hβ : β₀ ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β₀ hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot
      (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack)
    (a : GaussianOccurrenceFamily (Fin (r + 1))
      (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external))
    (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (x : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, x)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (γ : Fin S.toList.length → torusFirstStepModePeriodLattice T)
    (β : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) → torusFirstStepModePeriodLattice T) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleBlackSlot role hbal i)
    let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleWhiteSlot role hbal j)
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role hbal j)
    let δ (j : Fin (firstTreeRoleCount role .external)) :=
      Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x (σ j)
    let o (j : Fin (firstTreeRoleCount role .external)) := torusFirstStepLegRep T m q (σ j)
    (∀ l, γ l = torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)) →
    (∀ j, β j = torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)) →
    (∀ j, (slot j).2 = !q.1 (σ j)) →
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast := ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext := ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (o j) (β j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar := ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z v).val) (rowIx i) (colIx j)) s h).det
    let Sz v := (Sc v).translate (Z v).val
    let CW : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      Matrix.of fun i j => firstTreePatchCovariance Sz D.cutoff (rowIx i) (colIx j)
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    let vT := torusFirstStepImageRowGenerator T m q
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 *
          firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p v)) / (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) D.cutoff.weights).det)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    torusFirstStepImageTorusRowPhase T y m q * ΦT * (factor * (fast * ext * planar)) =
      (((∏ j, torusFirstStepImageTwist T y m q.1 j (x j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) * ΦP) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
          (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j)) := by
  intro n Sc label idx role rowIx colIx slot δ o hγ hβ hcol rowL colL fast ext cube planar Sz CW eW
    vT K ΦT ΦP factor
  -- the window labels of the lifted outputs, in the form of step (e2)
  have hk' : ∀ j, firstTreeWindowOutput sites dW ((genW ∘ σ) ((Equiv.refl _) j)) =
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2) := by
    intro j
    simp only [Function.comp_apply, Equiv.refl_apply, torusFirstStepImageOutputOccurrence, o, δ]
    rw [torusFirstStepLegRep_add_shift, hk (σ j)]
    rfl
  have H2 := torusFirstStep_projectedSummand_planarLift_legs F T hT L M D hprofile y hy0 hy1 hy2
    (d := torusFirstStepSiteCount T) p hi hsmall a rowIx colIx slot S h (vT ∘ σ) (Equiv.refl _) o
    sites dW (genW ∘ σ) (hgenW.comp σ.injective) Z δ hk' γ β hγ hβ
  dsimp only at H2
  simp only [Function.comp_apply, Equiv.refl_apply] at H2
  have H3 := torusFirstStep_principalImage_phaseProduct_canonical F T hT Q L M p hi hsmall
    D.cutoff.weights y hy0 hy1 hy2 (fun v => (Z v).val) P hbal m q hq x sites dW genW hgenW hk
    σ (fun j => (o j).1 + (δ j).val) (fun j => torusFirstStepLegRep_add_shift T m q x (σ j))
    hcol
  dsimp only at H3
  simp only [Function.comp_apply] at H3
  rw [H2, show ∀ A B C X Y : ℂ, A * B * (C * (X * Y)) = A * B * C * X * Y from
    fun _ _ _ _ _ => by ring, H3]

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStep_principalTerm_eq` — steps (e2) and (★) combined, for one BBF summand
  (choice `P`, `hbal`, family `a`, tree `S`, history `h`), one bijection `σ` of the external
  slots with the legs of the row `q` (`hq`: distinct generators), one lift (input lifts `Z`,
  output lift `x`) and its joint image `(γ, β)` (`hγ`, `hβ`, as produced by
  `torusFirstStep_bbfLineLiftEquiv_exists`), window labels `genW` (`hgenW`, `hk`; supplied by
  `firstTreeWindowLabels_exist`), colour match `hcol`. Lean:
  `rowPhase(q) · ΦT · (factor · (fast · ext · planar)) =
   ((∏ twist(x)) · (oS(wO∘genW) · oS(wT(image genW))) · ΦP) · summandW(Z, genW ∘ σ)`,
  with the torus exterior coordinate on `image (vT ∘ σ)` and the planar summand on
  `image (genW ∘ σ)` (both equal `image vT`, `image genW` by `finset_univ_image_comp_equiv`).
  Premises: those of `torusFirstStep_projectedSummand_planarLift_legs`
  (`hprofile`, unit twists, `hi`, `hsmall` below `n/(18C)`) and of
  `torusFirstStep_principalImage_phaseProduct_canonical`; no constants.
* `torusFirstStep_externalImages_prod_eq_zero_of_colour` — item (e3)(iv), torus side.
-/

