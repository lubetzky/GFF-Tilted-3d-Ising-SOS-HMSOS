-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPrincipalLift
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedOutputPhase
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # The principal ultraviolet history at arbitrary absolute output sites -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG MeasureTheory
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- The exactly closing term of the joint image sum reads the signed
moving planar BBF term at arbitrary absolute exterior representatives.
The linked fast lines are at the same coherent input lifts in both
rows. The first output representative can lie in any quotient cell.
Its period is fixed for the relative image sum. Colour mismatch kills
the same history in both rows (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVAbsolutePrincipalTerm_eq_of_prefactors [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (F₀ : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F₀.toSmall.s₀.val F₀.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F₀ z x‖))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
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
    {m : ℕ} (out : Fin (m + 2) → HexVertex)
    (x : Fin (m + 1) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence ((out i).1 +
        (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x i).val, !(out i).2))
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
    let o (j : Fin (firstTreeRoleCount role .external)) := out (σ j)
    (∀ l, γ l = torusFirstStep_periodModeEquiv T
      (Z (firstTreePatchEnum n (rowIx ((contractionHistoryBlack h).get
            (Fin.cast (contractionHistoryBlack_length h).symm l)))).1 -
        Z (firstTreePatchEnum n (colIx ((contractionHistoryWhite h).get
            (Fin.cast (contractionHistoryWhite_length h).symm l)))).1)) →
    (∀ j, β j = torusFirstStep_periodModeEquiv T
      (if (slot j).2 then Z (slot j).1.1 - δ j else δ j - Z (slot j).1.1)) →
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let fast := ∏ l,
      let i := firstTreePatchEnum n (rowL l)
      let j := firstTreePatchEnum n (colL l)
      ∑ b, K j.1 b j.2 * hmsosSampledUVPairImage T F₀ z y
        ((Sc j.1).black b) ((Sc i.1).white i.2) (γ l)
    let ext := ∏ j, torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.val)
      (Real.sqrt D.cutoff.d.val) p hi 0 (slot j) (o j) (β j)
    let Sz v := (Sc v).translate (Z v).val
    let rows (i : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (rowIx i)
    let cols (j : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (colIx j)
    let CW : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
      ∑ b, selectedPatchMatrix (Sz (cols j).1) D.cutoff.weights b (cols j).2 *
        dressedSourceFastSpatialMatrixElement F₀ z
          (torusFirstStepModeCoordinates ((Sz (rows i).1).white (rows i).2 -
            (Sz (cols j).1).black b))
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB i := (τ (R ((Sz (rows i).1).white (rows i).2)))⁻¹
    let gW j := τ (R (Z (cols j).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (cols j).1) (cols j).2
    let planar := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex
        (torusFirstStepImageGaugeMatrix gB gW CW) s h).det
    let eW := firstTreePatchConvolutionVector Sz D.cutoff D.profile.toFun D.cutoff.d.val 1
      (firstTreeWindowSite sites dW)
    let vT := (torusFirstStepImageSiteEquiv T).symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ out
    let phase := (∏ i, torusFirstStepImageVertexPhase y (out i)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
        (ExteriorAlgebra.ιMulti ℂ (m + 2) (fun i => Pi.single (vT i) 1))
    let ΦT := prefactors.torus
    let ΦP := prefactors.plane
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    Function.Injective vT →
    phase * ΦT * (factor * (fast * ext * planar)) =
      (((∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2
        (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) * ΦP) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
          (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j)) := by
  intro n Sc label idx role rowIx colIx slot δ o hγ hβ rowL colL K fast ext Sz rows cols CW
    τ R gB gW planar eW vT phase ΦT ΦP factor hv
  let g (j : Fin (firstTreeRoleCount role .external)) :=
    torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1)
      (Z (slot j).1.1).val (slot j).1.2 (slot j).2 ((o j).1 + (δ j).val) *
        torusFirstTreesPlanarOutputSign (genW (σ j))
  have hk' (j : Fin (firstTreeRoleCount role .external)) :
      firstTreeWindowOutput sites dW (genW (σ j)) =
        torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2) := by
    simp only [torusFirstStepImageOutputOccurrence, o, δ]
    exact hk (σ j)
  by_cases hcol : ∀ j, (slot j).2 = !(out (σ j)).2
  · let coordT := (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
      (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    let coordW := (monomialBasis dW).coord (Finset.univ.image (genW ∘ σ))
      (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (genW (σ j)) 1))
    let entry := torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
      (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j))
    have H2 : factor * (fast * ext * planar) * coordW =
        coordT * ((((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) * entry) :=
      hmsosSampledUVProjectedSummand_planarLift F T hT L M D hprofile F₀ z hs y hy0 hy1 hy2
        p hi hsmall a rowIx colIx slot (Finset.univ.image (vT ∘ σ)) S h (vT ∘ σ) o
        sites dW (Finset.univ.image (genW ∘ σ)) (genW ∘ σ) Z δ hk' γ β hγ hβ
    have hsq : coordW * coordW = 1 := by
      rw [← pow_two]
      exact monomialCoord_image_sq (genW ∘ σ) (hgenW.comp σ.injective)
    have hentry : factor * (fast * ext * planar) =
        coordT * coordW * (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) * entry := by
      calc
        _ = (factor * (fast * ext * planar)) * (coordW * coordW) := by rw [hsq, mul_one]
        _ = (factor * (fast * ext * planar) * coordW) * coordW := by ring
        _ = _ := by rw [H2]; ring
    have H3 := hmsosSampledUVAbsoluteSlotPhase T y
      (fun v => (firstTreeCanonicalInputData L M (p v)).1)
      (fun v => (firstTreeCanonicalInputData L M (p v)).2.1)
      (fun v => (firstTreeCanonicalInputData L M (p v)).2.2)
      (fun v => (Z v).val) P hbal out (Fin.cons 0 x) sites genW hgenW hk σ hcol hv
    let wordPhase := (coordT * coordW) * (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j)
    let outPhase :=
      (∏ i, torusFirstStepImageBoundaryCharacter T y (out i).2
        (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x i)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))
    let slotPhase := hmsosSampledUVSlotProduct L M p y
    have hphase₀ : phase * (coordT * coordW) * (((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) =
        outPhase * slotPhase := by
      refine Eq.trans ?_ (Eq.trans H3 ?_)
      · rfl
      · rfl
    have hphase : phase * wordPhase = outPhase * slotPhase :=
      (mul_assoc phase (coordT * coordW) _).symm.trans hphase₀
    have hpre : ΦT * slotPhase = ΦP := prefactors.transport
    change phase * ΦT * (factor * (fast * ext * planar)) = (outPhase * ΦP) * entry
    rw [hentry]
    calc
      _ = (ΦT * (phase * wordPhase)) * entry := by simp only [wordPhase]; ring
      _ = (ΦT * (outPhase * slotPhase)) * entry :=
        congrArg (fun s : ℂ => (ΦT * s) * entry) hphase
      _ = (outPhase * (ΦT * slotPhase)) * entry := by ring
      _ = _ := congrArg (fun s : ℂ => (outPhase * s) * entry) hpre
  · obtain ⟨j, hj⟩ := not_forall.mp hcol
    have hm : (slot j).2 = (o j).2 := by
      change (slot j).2 = (out (σ j)).2
      cases hslot : (slot j).2 <;> cases hleg : (out (σ j)).2 <;>
        simp [hslot, hleg] at hj ⊢
    have hExt : ext = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (torusFirstStepProjectedExternalImage_eq_zero_of_colour T L M D y _ _ p hi 0
        (slot j) (o j) (β j) hm)
    have hZero := torusFirstStepProjectedExternalImage_eq_zero_of_colour T L M D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) p hi Z (slot j)
      ((o j).1 + (δ j).val, (o j).2) 0 hm
    have hLift := torusFirstStep_projectedExternal_zeroImage F T hT L M D hprofile y hy0 hy1 hy2
      p hi hsmall Z (slot j) ((o j).1 + (δ j).val, (o j).2) sites dW (genW (σ j)) (hk' j)
    simp only [one_mul] at hLift
    have hg : g j ≠ 0 := by
      unfold g
      apply mul_ne_zero
      · apply norm_ne_zero_iff.mp
        rw [torusFirstStepProjectedExternalPhase_norm]
        exact one_ne_zero
      · unfold torusFirstTreesPlanarOutputSign
        split_ifs <;> simp
    have hSlot : eW (slot j) (genW (σ j)) = 0 := by
      apply (mul_eq_zero.mp (show g j * eW (slot j) (genW (σ j)) = 0 from
        hLift.symm.trans hZero)).resolve_left hg
    have hEntry : torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
        (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j)) = 0 := by
      unfold torusFirstStepBBFCoordinateSummand
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hSlot]
      simp
    rw [hExt, hEntry]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the exactly closing histories by relative input and output
lifts at an arbitrary first output representative. This equality keeps
the boundary characters, the signed BBF value, and the original
prefactors in the joint sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVAbsolutePrincipalSum_eq_of_prefactors [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
        (hprofile : D.profile = firstParametersProfile)
    (F₀ : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F₀.toSmall.s₀.val F₀.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F₀ z x‖))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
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
    (hS : S ∈ wickSpanningTrees)
    (hc : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    {m : ℕ} (out : Fin (m + 2) → HexVertex)
    (sites : ℕ ≃ HexCoord) (dW : (Fin (m + 1) → rgPeriodLattice T.basis) → ℕ)
    (genW : ∀ x, Fin (m + 2) → Fin (2 * dW x))
    (hgenW : ∀ x, Function.Injective (genW x))
    (hk : ∀ x i, firstTreeWindowOutput sites (dW x) (genW x i) =
      firstTreePlanarOccurrence ((out i).1 +
        (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 x i).val, !(out i).2))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2)) :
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
    let o (j : Fin (firstTreeRoleCount role .external)) := out (σ j)
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let fast (γ : Fin S.toList.length → Γm) := ∏ l,
      let i := firstTreePatchEnum n (rowL l)
      let j := firstTreePatchEnum n (colL l)
      ∑ b, K j.1 b j.2 * hmsosSampledUVPairImage T F₀ z y
        ((Sc j.1).black b) ((Sc i.1).white i.2) (γ l)
    let ext (β : Fin (firstTreeRoleCount role .external) → Γm) := ∏ j,
      torusFirstStepProjectedExternalImage T L M D y
        (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) p hi 0 (slot j) (o j) (β j)
    let Sz (Z : Fin (r + 1) → rgPeriodLattice T.basis) v := (Sc v).translate (Z v).val
    let rows (i : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (rowIx i)
    let cols (j : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (colIx j)
    let CW (Z : Fin (r + 1) → rgPeriodLattice T.basis) : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
      ∑ b, selectedPatchMatrix (Sz Z (cols j).1) D.cutoff.weights b (cols j).2 *
        dressedSourceFastSpatialMatrixElement F₀ z
          (torusFirstStepModeCoordinates ((Sz Z (rows i).1).white (rows i).2 -
            (Sz Z (cols j).1).black b))
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB Z i := (τ (R ((Sz Z (rows i).1).white (rows i).2)))⁻¹
    let gW (Z : Fin (r + 1) → rgPeriodLattice T.basis) j := τ (R (Z (cols j).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (cols j).1) (cols j).2
    let planar Z := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex
        (torusFirstStepImageGaugeMatrix (gB Z) (gW Z) (CW Z)) s h).det
    let eW (Z : Fin (r + 1) → rgPeriodLattice T.basis) (d : ℕ) :=
      firstTreePatchConvolutionVector (Sz Z) D.cutoff D.profile.toFun D.cutoff.d.val 1
        (firstTreeWindowSite sites d)
    let vT := (torusFirstStepImageSiteEquiv T).symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ out
    let phase := (∏ i, torusFirstStepImageVertexPhase y (out i)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
        (ExteriorAlgebra.ιMulti ℂ (m + 2) (fun i => Pi.single (vT i) 1))
    let ΦT := prefactors.torus
    let ΦP := prefactors.plane
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (vT ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    (∀ i, (firstTreePatchEnum n (rowIx i)).1 = a.blackVertex i) →
    (∀ j, (firstTreePatchEnum n (colIx j)).1 = a.whiteVertex j) →
    Function.Injective vT →
    ∃ E : ((Fin (r + 1) → Γ) × (Fin (m + 1) → Γ)) ≃
        ((Fin S.toList.length → Γm) × (Fin (firstTreeRoleCount role .external) → Γm)),
      (∀ Z x,
        (∀ l, (E (Z, x)).1 l = torusFirstStep_periodModeEquiv T
          (Z (firstTreePatchEnum n (rowL l)).1 - Z (firstTreePatchEnum n (colL l)).1)) ∧
        (∀ j, (E (Z, x)).2 j = torusFirstStep_periodModeEquiv T
          (if (slot j).2 then Z (slot j).1.1 - Fin.cons (α := fun _ => Γ) 0 x (σ j)
            else Fin.cons (α := fun _ => Γ) 0 x (σ j) - Z (slot j).1.1))) ∧
      phase * ΦT *
        (factor * ∑' x, fast x.1 * ext x.2 * planar (E.symm x).1) =
      ∑' w : (Fin (r + 1) → Γ) × (Fin (m + 1) → Γ),
        (((∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2
          (Fin.cons (α := fun _ => Γ) 0 w.2 j)) *
          (initialEndpoint_orderingSign (firstTreeWindowOutput sites (dW w.2) ∘ genW w.2) *
            initialEndpoint_orderingSign
              (initialEndpoint_windowTuple sites (dW w.2) (Finset.univ.image (genW w.2))))) *
            ΦP) *
          torusFirstStepBBFCoordinateSummand a (CW w.1) (fun j => eW w.1 (dW w.2) (slot j))
            (Finset.univ.image (genW w.2 ∘ σ)) S h (fun j => genW w.2 (σ j)) := by
  intro n Sc label idx role rowIx colIx slot o rowL colL K Γ Γm fast ext Sz rows cols CW
    τ R gB gW planar eW vT phase ΦT ΦP factor hrow hcol hv
  obtain ⟨E, hE⟩ := torusFirstStep_bbfLineLiftEquiv_exists T n a rowIx colIx hrow hcol
    slot S hS h hc σ
  refine ⟨E, hE, ?_⟩
  have hre : ∑' x, fast x.1 * ext x.2 * planar (E.symm x).1 =
      ∑' w, fast (E w).1 * ext (E w).2 * planar w.1 := by
    rw [← E.tsum_eq]
    simp only [Equiv.symm_apply_apply]
  rw [hre, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun ⟨Z, x⟩ => ?_
  obtain ⟨hγ, hβ⟩ := hE Z x
  have H := hmsosSampledUVAbsolutePrincipalTerm_eq_of_prefactors F T hT L M D hprofile F₀ z hs y hy0 hy1 hy2 p
    hi hsmall prefactors P hbal a S h out x sites (dW x) (genW x) (hgenW x) (hk x) σ Z (E (Z, x)).1
    (E (Z, x)).2 hγ hβ hv
  dsimp (config := { zetaHave := true }) only at H
  dsimp only [ΦT, ΦP, factor, fast, ext, planar, CW, eW, gB, gW, rows, cols, Sz, τ, R,
    phase, vT, K, o, rowL, colL, rowIx, colIx, slot, role, idx, label, Sc, n]
  exact H

end TiltedIsing.Impl.Transfer

end
