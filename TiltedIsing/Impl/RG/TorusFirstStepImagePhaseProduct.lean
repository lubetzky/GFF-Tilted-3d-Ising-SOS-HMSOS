-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotProduct
public import TiltedIsing.Impl.RG.TorusFirstStepImageOutputPhase
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPlanarSummand
import Mathlib.Tactic

/-! # The product of the unit phases of a principal image (step (c), item (★))

`torusFirstStep_projectedSummand_planarLift_legs` writes an exactly closing summand of
the torus BBF expansion of a projected canonical tuple as the leg sign
`coordT · coordW`, the row, column and external phases `∏gB · ∏gW · ∏g`, and the
planar BBF summand of the lifted patches. Here these phases, together with the torus
row phase and the torus input prefactor, are multiplied out: the product is the
boundary character of the lift of the legs, the two ordering signs of the planar
output, and the planar input prefactor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: the periodized propagator
is the sum of its planar images "multiplied by unit phases", and the phases of a
principal image are those of the planar lift).

* `monomialCoord_pair_equiv`: reindexing both words of the leg sign by one bijection
  of the external slots with the legs does not change it.
* `torusFirstStep_principalImage_phaseProduct`: the generic product (any balanced
  choice of slots of any supports, any lifts of the inputs).
* `torusFirstStep_principalImage_phaseProduct_canonical`: the same with the torus and
  planar input prefactors of a canonical tuple of embedded patterns.
* `torusFirstStep_windowSupportSign_eq`: the support sign of the lifted outputs is the
  ordering sign of the window tuple of their labels.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The image of a finite family composed with a bijection is the image of the
family. -/
theorem finset_univ_image_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] (f : β → γ) (σ : α ≃ β) :
    Finset.univ.image (f ∘ σ) = Finset.univ.image f := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨σ a, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨σ.symm b, by rw [Equiv.apply_symm_apply]⟩

/-- **The leg sign does not depend on the order of the external slots.**
Reindexing both words of the product of two exterior coordinates by one bijection
`σ` of the slots with the legs leaves the product unchanged (the two coordinates
each change by the sign of `σ`). -/
theorem monomialCoord_pair_equiv {d d' t m : ℕ} (u : Fin m → Fin (2 * d))
    (u' : Fin m → Fin (2 * d')) (σ : Fin t ≃ Fin m)
    (U : Finset (Fin (2 * d))) (U' : Finset (Fin (2 * d'))) :
    (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (u (σ j)) 1)) *
        (monomialBasis d').coord U'
          (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (u' (σ j)) 1)) =
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (u i) 1)) *
        (monomialBasis d').coord U'
          (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (u' i) 1)) := by
  have htm : t = m := by simpa using Fintype.card_congr σ
  subst htm
  rw [monomialCoord_perm u σ, monomialCoord_perm u' σ]
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  linear_combination ((monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun i => Pi.single (u i) 1)) *
    (monomialBasis d').coord U'
      (ExteriorAlgebra.ιMulti ℂ t (fun i => Pi.single (u' i) 1))) * hs

/-- **(★), generic form: the unit phases of a principal image.** Fix inputs with
slot counts `n v`, supports `Sc v` lifted by `Z v`, a balanced choice `P` of their
slots, an ordered row `q` with distinct legs, a lift `xo` of its nonroot legs, distinct
window labels `genW` of the lifted colour-reversed outputs (`hk`), and a bijection `σ`
of the external slots with the legs such that external slot `j` sits at the lifted leg
`σ j` (`how`) and has the colour opposite to that leg (`hcol`, the only colour with a
nonzero external line). Then the torus row phase, the leg sign of
`torusFirstStep_projectedSummand_planarLift_legs` (with the words `vT ∘ σ`, `genW ∘ σ`)
and the row, column and external phases `∏gB · ∏gW · ∏g` of the summand multiply to
the boundary characters of the lift, the two ordering signs of the planar outputs,
and the product over all slots of all inputs of the slot phases at the zero lift. -/
theorem torusFirstStep_principalImage_phaseProduct [LinearOrder FieldOccurrence]
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    {r : ℕ} (n t : Fin (r + 1) → ℕ)
    (Sc : ∀ v, SelectedPatchSupport (n v) (t v)) (Z : Fin (r + 1) → HexCoord)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .fastBlack)
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (xo : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .external) ≃
      Fin (m + 2))
    (ow : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .external) → HexCoord)
    (how : ∀ j, ow j = Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) (σ j))
    (hcol : ∀ j, (firstTreeInputSlotLabel (firstTreePatchWord n)
        (firstTreeRoleExternalSlot (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) hbal j)).2 =
        !q.1 (σ j)) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleBlackSlot role hbal i)
    let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleWhiteSlot role hbal j)
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role hbal j)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      (τ (R (((Sc (firstTreePatchEnum n (rowIx i)).1).translate
        (Z (firstTreePatchEnum n (rowIx i)).1)).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      τ (R (Z (firstTreePatchEnum n (colIx j)).1)) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
          (firstTreePatchEnum n (colIx j)).2
    let g (j : Fin (firstTreeRoleCount role .external)) :=
      torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2
        (slot j).2 (ow j) * torusFirstTreesPlanarOutputSign (genW (σ j))
    let vT := torusFirstStepImageRowGenerator T m q
    let legSign := (monomialBasis (torusFirstStepSiteCount T)).coord
        (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((vT ∘ σ) j) 1)) *
      (monomialBasis dW).coord (Finset.univ.image (genW ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((genW ∘ σ) j) 1))
    torusFirstStepImageTorusRowPhase T y m q * legSign *
        (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) =
      ((∏ j, torusFirstStepImageTwist T y m q.1 j (xo j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) *
        ∏ v, ∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
          torusFirstStepSlotPhase y (Sc v) 0 k false := by
  intro label idx role rowIx colIx slot τ R gB gW g vT legSign
  have hout := torusFirstStep_outputPhase_identity T y m q hq xo sites dW genW hgenW hk
  have hslot := torusFirstStep_bbfSlotPhase_prod y n t Sc Z P hbal
  dsimp only at hout hslot
  set xW : Fin (m + 2) → HexCoord := Fin.cons (α := fun _ => HexCoord) 0
    (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) with hxW
  -- the leg sign does not depend on `σ`
  have hleg : legSign =
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
        (ExteriorAlgebra.ιMulti ℂ (m + 2) (fun i => Pi.single (vT i) 1)) *
      (monomialBasis dW).coord (Finset.univ.image genW)
        (ExteriorAlgebra.ιMulti ℂ (m + 2) (fun i => Pi.single (genW i) 1)) := by
    simp only [legSign]
    rw [finset_univ_image_comp_equiv vT σ, finset_univ_image_comp_equiv genW σ]
    exact monomialCoord_pair_equiv vT genW σ _ _
  -- split each external phase into the slot phase and the inverse gauge of its leg
  have hg (j : Fin (firstTreeRoleCount role .external)) :
      g j = torusFirstStepSlotPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2 (slot j).2 *
        ((torusFirstStepLocalGauge y (xW (σ j), q.1 (σ j)))⁻¹ *
          torusFirstTreesPlanarOutputSign (genW (σ j))) := by
    simp only [g]
    rw [torusFirstStep_externalZeroImagePhase_eq_slotPhase, how j]
    have hc : (!(slot j).2) = q.1 (σ j) := by
      rw [show (slot j).2 = !q.1 (σ j) from hcol j, Bool.not_not]
    rw [hc]
    ring
  have hprodg : ∏ j, g j =
      (∏ j, torusFirstStepSlotPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2
        (slot j).2) *
        ∏ i, ((torusFirstStepLocalGauge y (xW i, q.1 i))⁻¹ *
          torusFirstTreesPlanarOutputSign (genW i)) := by
    rw [Finset.prod_congr rfl (fun j _ => hg j), Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp σ (fun i => (torusFirstStepLocalGauge y (xW i, q.1 i))⁻¹ *
      torusFirstTreesPlanarOutputSign (genW i))
  rw [hleg, hprodg, ← hslot, ← hout]
  ring

/-- **(★): the unit phases of a principal image of a canonical tuple.** For a
canonical tuple `p` of embedded patterns below `n / (18 C)` (inputs lifted by `Z`),
a balanced choice `P` of their slots, a row `q` with distinct legs and its lift `xo`,
distinct window labels `genW` of the lifted colour-reversed outputs (`hk`) and a
colour-matched bijection `σ` of the external slots with the legs (`how`, `hcol`):
the torus row phase, the torus input prefactor
`∏_v (-1)^{n_v} φ_v · ((-1)^{|Q_v|} coef_y(p v)) / det K_v` of
`torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum_canonicalPhase`, the leg
sign and the slot phases `∏gB · ∏gW · ∏g` of
`torusFirstStep_projectedSummand_planarLift_legs` multiply to the boundary
characters of the lift, the two ordering signs of the planar outputs, and the planar
input prefactor `∏_v φ_v · coef_1(p v) / det M_v` of `torusFirstStepBulkLiftedBBFSum`. -/
theorem torusFirstStep_principalImage_phaseProduct_canonical [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (Z : Fin (r + 1) → HexCoord)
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
    (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (xo : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ (ℤ × ℤ)) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) i,
          !q.1 i))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (ow : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) → HexCoord)
    (how : ∀ j, ow j = Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) (σ j))
    (hcol : ∀ j, (firstTreeInputSlotLabel
        (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))
        (firstTreeRoleExternalSlot (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel
            (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          hbal j)).2 = !q.1 (σ j)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleBlackSlot role hbal i)
    let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleWhiteSlot role hbal j)
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role hbal j)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      (τ (R (((Sc (firstTreePatchEnum n (rowIx i)).1).translate
        (Z (firstTreePatchEnum n (rowIx i)).1)).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      τ (R (Z (firstTreePatchEnum n (colIx j)).1)) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
          (firstTreePatchEnum n (colIx j)).2
    let g (j : Fin (firstTreeRoleCount role .external)) :=
      torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2
        (slot j).2 (ow j) * torusFirstTreesPlanarOutputSign (genW (σ j))
    let vT := torusFirstStepImageRowGenerator T m q
    let legSign := (monomialBasis (torusFirstStepSiteCount T)).coord
        (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((vT ∘ σ) j) 1)) *
      (monomialBasis dW).coord (Finset.univ.image (genW ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((genW ∘ σ) j) 1))
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
          (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) w).det)
    torusFirstStepImageTorusRowPhase T y m q * ΦT * legSign *
        (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) =
      ((∏ j, torusFirstStepImageTwist T y m q.1 j (xo j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) * ΦP := by
  dsimp only
  have hgen := torusFirstStep_principalImage_phaseProduct T y
    (fun v => (firstTreeCanonicalInputData L M (p v)).1)
    (fun v => (firstTreeCanonicalInputData L M (p v)).2.1)
    (fun v => (firstTreeCanonicalInputData L M (p v)).2.2) Z P hbal m q hq xo sites dW genW
    hgenW hk σ ow how hcol
  have hpre := torusFirstStep_canonicalTuple_prefactor F T hT Q L M p hi hsmall w y hy0 hy1 hy2
  dsimp only at hgen hpre
  rw [← hpre, show ∀ a b c d : ℂ, a * b * c * d = b * (a * c * d) from fun a b c d => by ring,
    hgen]
  ring

/-! ### Window labels of the lifted outputs -/

/-- The planar occurrence of a vertex determines the vertex. -/
theorem firstTreePlanarOccurrence_injective : Function.Injective firstTreePlanarOccurrence := by
  rintro ⟨x, b⟩ ⟨x', b'⟩ h
  simp only [firstTreePlanarOccurrence, selectedPatchFourierCoord, Prod.mk.injEq] at h
  obtain ⟨hb, h1, h2⟩ := h
  have hx : x = x' := by
    apply Prod.ext
    · simpa using h1
    · simpa using h2
  have hbb : b = b' := by
    cases b <;> cases b' <;> simp_all
  rw [hx, hbb]

/-- The lift `Fin.cons 0 (relImage (q.2, xo))` of the legs of a row lies over the
legs of the row. -/
theorem torusFirstStep_legLift_quotient (T : RGTorusShape) (m : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (xo : Fin (m + 1) → rgPeriodLattice T.basis) (i : Fin (m + 2)) :
    ((Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) i :
          HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
      Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rfl
  · simp only [Fin.cons_succ]
    exact infraredTorusImageEquiv_quotient (rgPeriodLattice T.basis) (q.2 j) (xo j)

/-- **The lifted colour-reversed outputs of a row with distinct legs are
distinct.** -/
theorem torusFirstStep_liftedOutputs_injective (T : RGTorusShape) (m : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (xo : Fin (m + 1) → rgPeriodLattice T.basis) :
    Function.Injective (fun i => firstTreePlanarOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, xo)) i,
          !q.1 i)) := by
  intro i j h
  have h' := firstTreePlanarOccurrence_injective h
  simp only [Prod.mk.injEq, Bool.not_inj_iff] at h'
  obtain ⟨hx, hc⟩ := h'
  apply hq
  rw [torusFirstStepImageRowGenerator_eq_symm, torusFirstStepImageRowGenerator_eq_symm,
    ← torusFirstStep_legLift_quotient T m q xo i, ← torusFirstStep_legLift_quotient T m q xo j,
    hx, hc]

/-- **Window labels of distinct physical outputs.** Distinct physical occurrences
`v` have distinct labels in the window of the size of their support; the labels
are exactly the window labels of the support. -/
theorem firstTreeWindowLabels_exist (sites : ℕ ≃ (ℤ × ℤ)) {m : ℕ}
    (v : Fin m → FieldOccurrence) (hv : Function.Injective v)
    (hphys : FirstTreePhysicalSupport (Finset.univ.image v)) :
    ∃ genW : Fin m → Fin (2 * firstTreeSupportWindowSize sites (Finset.univ.image v)),
      Function.Injective genW ∧
      (∀ i, firstTreeWindowOutput sites _ (genW i) = v i) ∧
      Finset.univ.image genW =
        firstTreeWindowLabels sites (firstTreeSupportWindowSize sites (Finset.univ.image v))
          (Finset.univ.image v) := by
  set d := firstTreeSupportWindowSize sites (Finset.univ.image v)
  have hsub := firstTreePhysicalSupport_subset_window sites _ hphys
  have hex (i : Fin m) : ∃ k : Fin (2 * d), firstTreeWindowOutput sites d k = v i := by
    have hm : v i ∈ firstTreeWindowSupport sites d :=
      hsub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact ⟨k, hk⟩
  choose genW hgen using hex
  refine ⟨genW, fun i j hij => hv ?_, hgen, ?_⟩
  · rw [← hgen i, ← hgen j, hij]
  · ext k
    simp only [firstTreeWindowLabels, Finset.mem_preimage, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hgen i).symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, firstTreeWindowOutput_injective sites d ((hgen i).trans hi)⟩

/-- **The support sign of the lifted outputs** is the ordering sign of the window
tuple of their labels. -/
theorem initialEndpoint_supportSign_of_windowLabels [LinearOrder FieldOccurrence]
    (sites : ℕ ≃ (ℤ × ℤ)) {m : ℕ}
    (v : Fin m → FieldOccurrence)
    (genW : Fin m → Fin (2 * firstTreeSupportWindowSize sites (Finset.univ.image v)))
    (himage : Finset.univ.image genW =
      firstTreeWindowLabels sites (firstTreeSupportWindowSize sites (Finset.univ.image v))
        (Finset.univ.image v)) :
    initialEndpoint_supportSign sites (Finset.univ.image v) =
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites
        (firstTreeSupportWindowSize sites (Finset.univ.image v)) (Finset.univ.image genW)) := by
  rw [himage]
  rfl

/-! ### The leg representatives `o` and the colour-mismatch case -/

/-- The representatives of the legs of a row used for the external lines of the
torus side: the root at the origin, every other leg at the coset representative
`infraredTorusImageEquiv Γ (x, 0)` of its position, each with its colour. -/
@[expose] noncomputable def torusFirstStepLegRep (T : RGTorusShape) (m : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m) (i : Fin (m + 2)) : HexVertex :=
  (Fin.cons (α := fun _ => HexCoord) 0
      (fun k => infraredTorusImageEquiv (rgPeriodLattice T.basis) (q.2 k, 0)) i, q.1 i)

/-- The leg representatives lie over the torus generators of the legs. -/
theorem torusFirstStepLegRep_quotient (T : RGTorusShape) (m : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m) (i : Fin (m + 2)) :
    quotientHex (rgPeriodLattice T.basis) (torusFirstStepLegRep T m q i) =
      torusFirstStepImageSiteEquiv T (torusFirstStepImageRowGenerator T m q i) := by
  rw [torusFirstStepImageRowGenerator_eq_symm, Equiv.apply_symm_apply]
  unfold torusFirstStepLegRep quotientHex
  refine Prod.ext ?_ rfl
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cons_zero]
    rfl
  · simp only [Fin.cons_succ]
    exact infraredTorusImageEquiv_quotient (rgPeriodLattice T.basis) (q.2 k) 0

/-- **(e3)(ii): the representatives shifted by the output lift are the lifted legs.**
The representative of leg `i` plus the shift `(0, x) i` of the output lift `x` is the
lifted leg `Fin.cons 0 (relImage (q.2, x)) i` of `torusFirstStepImageBulkValue`. -/
theorem torusFirstStepLegRep_add_shift (T : RGTorusShape) (m : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (x : Fin (m + 1) → rgPeriodLattice T.basis) (i : Fin (m + 2)) :
    (torusFirstStepLegRep T m q i).1 +
        ((Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x i : rgPeriodLattice T.basis) :
          HexCoord) =
      Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (m + 1)) (q.2, x)) i := by
  unfold torusFirstStepLegRep
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cons_zero, ZeroMemClass.coe_zero, add_zero]
  · simp only [Fin.cons_succ]
    exact (infraredTorusImageEquiv_add (rgPeriodLattice T.basis) (q.2 k) (x k)).symm

/-- **(e3)(iv): the colour-mismatch case.** An external image vanishes when the
slot and the output have the same colour flag: white slots couple only to outputs
of flag `false`, black slots only to outputs of flag `true`. -/
theorem torusFirstStepProjectedExternalImage_eq_zero_of_colour
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : HexVertex) (γ : torusFirstStepModePeriodLattice T) (h : x.2 = o.2) :
    torusFirstStepProjectedExternalImage T L M D y rB rW p hi z x o γ = 0 := by
  unfold torusFirstStepProjectedExternalImage
  rcases o with ⟨o, b⟩
  dsimp only at h ⊢
  subst h
  cases x.2 <;> simp

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStep_principalImage_phaseProduct` (item (★), generic). Source: the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]
  ("the periodized propagator … multiplied by unit phases"; the phases of a principal image
  are those of its planar lift). Lean: for any slot counts `n`, supports `Sc`, input lifts
  `Z`, balanced choice `P`, row `q` with distinct generators (`hq`), output lift `xo`, distinct
  window labels `genW` with `hk`, bijection `σ` of external slots with legs, external positions
  `ow` with `how`, and colour match `hcol`:
  `rowPhase(q) · coordT(vT∘σ)·coordW(genW∘σ) · (∏gB·∏gW)·∏g =
   (∏ twist(xo)) · (oS(wO∘genW) · oS(wT(image genW))) · ∏_v ∏_k slot(v,k,white)·slot(v,k,black)|_{lift 0}`.
  All data are universally quantified; no constants. Premises `hq`, `hgenW`, `hk`, `how`, `hcol`
  are discharged in the assembly: `hq` is the injectivity premise of `htuple`; `hgenW`, `hk` by
  `firstTreeWindowLabels_exist` and `torusFirstStep_liftedOutputs_injective`; `how` by
  `torusFirstStepLegRep_add_shift`; `hcol` by case split (`torusFirstStep_principalTerm_eq`).
* `torusFirstStep_principalImage_phaseProduct_canonical` (item (★)). As above for a canonical
  tuple `p` of embedded patterns below `n/(18C)` (`hi`, `hsmall`, unit twists `hy0–hy2`):
  `rowPhase · ΦT · legSign · (∏gB·∏gW)·∏g = (∏ twist · (oS · oS)) · ΦP`, with
  `ΦT = ∏_v (-1)^{n_v} φ_v · ((-1)^{|Q_v|} coef_y(p v)) / det K_v` (torus input prefactor of
  `torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum_canonicalPhase`) and
  `ΦP = ∏_v φ_v · coef_1(p v) / det M_v` (planar input prefactor of
  `torusFirstStepBulkLiftedBBFSum`).
* `torusFirstStep_liftedOutputs_injective`, `firstTreeWindowLabels_exist`,
  `initialEndpoint_supportSign_of_windowLabels`: item (e3)(i) and recipe step 5 — the lifted
  colour-reversed outputs of a row with distinct generators are distinct, have injective window
  labels `genW` in the window of their support size with `image genW` = the window labels of
  the support, and then `sS(image v) = oS(wT(image genW))`.
* `torusFirstStepLegRep`, `torusFirstStepLegRep_quotient`, `torusFirstStepLegRep_add_shift`:
  item (e3)(ii) — the output representatives `o` (root at the origin, other legs at
  `infraredTorusImageEquiv Γ (x, 0)`) lie over the torus generators (`ho` of step (e1)) and,
  shifted by `(0, x)`, are the lifted legs of `torusFirstStepImageBulkValue`.
* `torusFirstStepProjectedExternalImage_eq_zero_of_colour`: item (e3)(iv) — an external image
  vanishes when the slot and the output have the same colour flag.
-/
