-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageOutputPhase
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedImages
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedExternal
public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotPhases
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import TiltedIsing.Impl.RG.TorusFirstStepImageSlotProduct
import Mathlib.Tactic

/-! # The signed ultraviolet output word at absolute torus positions -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- At arbitrary absolute quotient positions, the output gauges, window
signs and torus ordering sign leave precisely the product of the boundary
characters of the independent output periods. This permits any first
output position while the marked source remains fixed
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVAbsoluteOutputPhase [LinearOrder FieldOccurrence]
    (T : RGTorusShape) (y : Fin 3 → ℂ) {n d : ℕ}
    (o : Fin n → HexVertex) (x : Fin n → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (gen : Fin n → Fin (2 * d))
    (hgen : Function.Injective gen)
    (hk : ∀ i, firstTreeWindowOutput sites d (gen i) =
      firstTreePlanarOccurrence ((o i).1 + (x i).val, !(o i).2)) :
    let v := (torusFirstStepImageSiteEquiv T).symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ o
    let coordT := (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image v)
      (ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.single (v i) 1))
    let coordW := (monomialBasis d).coord (Finset.univ.image gen)
      (ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.single (gen i) 1))
    let gauge := ∏ i, torusFirstStepImageVertexPhase y (o i)
    Function.Injective v →
    (gauge * coordT) * (coordT * coordW) *
        ∏ i, ((torusFirstStepLocalGauge y ((o i).1 + (x i).val, (o i).2))⁻¹ *
          torusFirstTreesPlanarOutputSign (gen i)) =
      (∏ i, torusFirstStepImageBoundaryCharacter T y (o i).2 (x i)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ gen) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites d (Finset.univ.image gen))) := by
  intro v coordT coordW gauge hv
  have hT2 : coordT * coordT = 1 := by
    rw [← pow_two]
    exact monomialCoord_word_sq v hv
  have hW := initialEndpoint_orderingSign_window sites gen hgen
  have hpos (i : Fin n) :
      torusFirstTreesPlanarOutputSign (gen i) = torusFirstStepImageColourSign (o i).2 := by
    rw [torusFirstTreesPlanarOutputSign_of_windowOutput sites (gen i) _ (hk i)]
    unfold torusFirstStepImageColourSign
    cases (o i).2 <;> simp
  have hfactor (i : Fin n) :
      torusFirstStepImageVertexPhase y (o i) *
        ((torusFirstStepLocalGauge y ((o i).1 + (x i).val, (o i).2))⁻¹ *
          torusFirstTreesPlanarOutputSign (gen i)) =
        torusFirstStepImageBoundaryCharacter T y (o i).2 (x i) := by
    rw [hpos, torusFirstStepImageVertexPhase]
    have hc : torusFirstStepImageColourSign (o i).2 * torusFirstStepImageColourSign (o i).2 = 1 := by
      cases (o i).2 <;> simp [torusFirstStepImageColourSign]
    have hg := torusFirstStepLocalGauge_add_period T y (o i).1 (o i).2 (x i)
    change torusFirstStepLocalGauge y ((o i).1 + (x i).val, (o i).2) *
        torusFirstStepImageBoundaryCharacter T y (o i).2 (x i) =
      torusFirstStepLocalGauge y (o i) at hg
    rw [← hg]
    calc
      _ = (torusFirstStepImageColourSign (o i).2 * torusFirstStepImageColourSign (o i).2) *
          ((torusFirstStepLocalGauge y ((o i).1 + (x i).val, (o i).2))⁻¹ *
            torusFirstStepLocalGauge y ((o i).1 + (x i).val, (o i).2)) *
          torusFirstStepImageBoundaryCharacter T y (o i).2 (x i) := by ring
      _ = _ := by rw [hc, inv_mul_cancel₀ (torusFirstStepLocalGauge_ne_zero _ _), one_mul, one_mul]
  have hprod : gauge * (∏ i,
      ((torusFirstStepLocalGauge y ((o i).1 + (x i).val, (o i).2))⁻¹ *
        torusFirstTreesPlanarOutputSign (gen i))) =
      ∏ i, torusFirstStepImageBoundaryCharacter T y (o i).2 (x i) := by
    unfold gauge
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hfactor i
  let s := initialEndpoint_orderingSign
    (initialEndpoint_windowTuple sites d (Finset.univ.image gen))
  have hi : Function.Injective (initialEndpoint_windowTuple sites d (Finset.univ.image gen)) :=
    (firstTreeWindowOutput_injective sites d).comp ((Finset.univ.image gen).orderEmbOfFin rfl).injective
  obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ hi
  have hs : s * s = 1 := by
    unfold s
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  change initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ gen) = coordW * s at hW
  change _ = _ * (initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ gen) * s)
  rw [← hprod, hW, mul_assoc coordW, hs, mul_one]
  let B := ∏ i, ((torusFirstStepLocalGauge y ((o i).1 + (x i).val, (o i).2))⁻¹ *
    torusFirstTreesPlanarOutputSign (gen i))
  change (gauge * coordT) * (coordT * coordW) * B = (gauge * B) * coordW
  calc
    _ = (gauge * (coordT * coordT)) * coordW * B := by ring
    _ = _ := by rw [hT2, mul_one]; ring

/-- The signed phase identity for a balanced BBF history with arbitrary
absolute output representatives. The initial prefactors consume the
remaining product of slot phases. The exterior assignments retain both
ordering signs and every individual output period
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVAbsoluteSlotPhase [LinearOrder FieldOccurrence]
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    {r : ℕ} (n t : Fin (r + 1) → ℕ)
    (Sc : ∀ v, SelectedPatchSupport (n v) (t v)) (Z : Fin (r + 1) → HexCoord)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .fastBlack)
    {m dW : ℕ} (o : Fin m → HexVertex) (x : Fin m → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (genW : Fin m → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence ((o i).1 + (x i).val, !(o i).2))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .external) ≃ Fin m)
    (hcol : ∀ j, (firstTreeInputSlotLabel (firstTreePatchWord n)
        (firstTreeRoleExternalSlot (firstTreeChoiceRole
          (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) hbal j)).2 =
        !(o (σ j)).2) :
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
        (slot j).2 ((o (σ j)).1 + (x (σ j)).val) * torusFirstTreesPlanarOutputSign (genW (σ j))
    let vT := (torusFirstStepImageSiteEquiv T).symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ o
    let torusPhase := (∏ i, torusFirstStepImageVertexPhase y (o i)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
        (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (vT i) 1))
    let legSign := (monomialBasis (torusFirstStepSiteCount T)).coord
        (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((vT ∘ σ) j) 1)) *
      (monomialBasis dW).coord (Finset.univ.image (genW ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single ((genW ∘ σ) j) 1))
    Function.Injective vT →
    torusPhase * legSign *
        (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) =
      ((∏ j, torusFirstStepImageBoundaryCharacter T y (o j).2 (x j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) *
        ∏ v, ∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
          torusFirstStepSlotPhase y (Sc v) 0 k false := by
  intro label idx role rowIx colIx slot τ R gB gW g vT torusPhase legSign hv
  have hout := hmsosSampledUVAbsoluteOutputPhase T y o x sites genW hgenW hk hv
  have hslot := torusFirstStep_bbfSlotPhase_prod y n t Sc Z P hbal
  dsimp only at hout hslot
  let xW (i : Fin m) := (o i).1 + (x i).val
  have hleg : legSign =
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
        (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (vT i) 1)) *
      (monomialBasis dW).coord (Finset.univ.image genW)
        (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (genW i) 1)) := by
    simp only [legSign]
    rw [finset_univ_image_comp_equiv vT σ, finset_univ_image_comp_equiv genW σ]
    exact monomialCoord_pair_equiv vT genW σ _ _
  have hg (j : Fin (firstTreeRoleCount role .external)) :
      g j = torusFirstStepSlotPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2 (slot j).2 *
        ((torusFirstStepLocalGauge y (xW (σ j), (o (σ j)).2))⁻¹ *
          torusFirstTreesPlanarOutputSign (genW (σ j))) := by
    simp only [g]
    rw [torusFirstStep_externalZeroImagePhase_eq_slotPhase]
    have hc : (!(slot j).2) = (o (σ j)).2 := by
      rw [show (slot j).2 = !(o (σ j)).2 from hcol j, Bool.not_not]
    rw [hc]
    ring
  have hprodg : ∏ j, g j =
      (∏ j, torusFirstStepSlotPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2
        (slot j).2) *
        ∏ i, ((torusFirstStepLocalGauge y (xW i, (o i).2))⁻¹ *
          torusFirstTreesPlanarOutputSign (genW i)) := by
    rw [Finset.prod_congr rfl (fun j _ => hg j), Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp σ (fun i => (torusFirstStepLocalGauge y (xW i, (o i).2))⁻¹ *
      torusFirstTreesPlanarOutputSign (genW i))
  rw [hleg, hprodg, ← hslot]
  rw [← hout]
  ring

end TiltedIsing.Impl.Transfer

end
