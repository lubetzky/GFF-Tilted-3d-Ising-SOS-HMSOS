-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedSelectedPrincipal
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedJointFibre
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExternalScale
import Mathlib.Tactic

/-! # Absolute periods in the selected BBF history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- Shifting the input periods and the output periods by the same
amount preserves the signed principal contraction. The equality
includes all residual sizes and arbitrary balance factors for the
external slots (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPrincipal_reanchor
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    {q k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (slot : Fin k → FirstTreePatchLabel n) (o : Fin k → Bool)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (occ : GaussianOccurrenceFamily V (q + q + k))
    (x : Fin k → HexCoord) (Z : V → rgPeriodLattice T.basis) (δ : Fin k → rgPeriodLattice T.basis)
    (τ : rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    let mat (P : V → Γ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T F z y
        (b (cols j).1 l + (P (cols j).1).val) (w (rows i).1 (rows i).2 + (P (rows i).1).val) 0
    let ext (P : V → Γ) (a : Fin k → Γ) :=
      ∏ j, lastModeUltravioletLiftedExternalEntry K D y cB cW b w
        (slot j) (o j) (x j) (P (slot j).1.1) (a j)
    let coeff (P : V → Γ) (a : Fin k → Γ) :=
      contractionCovarianceProduct (mat P) h * ext P a *
        ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S occ.blackVertex occ.whiteVertex (mat P) s h).det
    coeff (fun v => Z v - τ) (fun j => δ j - τ) = coeff Z δ := by
  intro Γ mat ext coeff
  let rel (v : V) := Z v - τ
  let xrel (j : Fin k) := x j + (δ j - τ).val
  let xabs (j : Fin k) := x j + (δ j).val
  have hZ (v : V) : rel v + τ = Z v := sub_add_cancel _ _
  have hx (j : Fin k) : xrel j + τ.val = xabs j := by
    simp only [xrel, xabs, AddSubgroup.coe_sub]
    abel
  have hs := hmsosSampledUVSelectedPrincipal_commonPeriod K F z D y cB cW b w rows cols slot o S h occ
    rel xrel τ
  dsimp only at hs
  simp only [hZ, hx] at hs
  have hext (P : V → Γ) (a : Fin k → Γ) :
      ext P a = ∏ j, lastModeUltravioletLiftedExternalEntry K D y cB cW b w
        (slot j) (o j) (x j + (a j).val) (P (slot j).1.1) 0 := by
    apply Finset.prod_congr rfl
    intro j _
    simp [lastModeUltravioletLiftedExternalEntry]
  rw [show coeff rel (fun j => δ j - τ) =
    contractionCovarianceProduct (mat rel) h *
      (∏ j, lastModeUltravioletLiftedExternalEntry K D y cB cW b w
        (slot j) (o j) (xrel j) (rel (slot j).1.1) 0) *
      ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S occ.blackVertex occ.whiteVertex (mat rel) s h).det from by
          unfold coeff
          rw [hext]]
  rw [show coeff Z δ =
    contractionCovarianceProduct (mat Z) h *
      (∏ j, lastModeUltravioletLiftedExternalEntry K D y cB cW b w
        (slot j) (o j) (xabs j) (Z (slot j).1.1) 0) *
      ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S occ.blackVertex occ.whiteVertex (mat Z) s h).det from by
          unfold coeff
          rw [hext]]
  exact hs.symm

set_option backward.isDefEq.respectTransparency false in
/-- Read one principal output assignment in the physical planar window.
The torus kernel is in the relative first-output chart and both the
planar input evaluations and the boundary characters use their absolute
periods. All patch and exterior ordering phases occur before the signed
sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPrincipalTerm_eq_absolutePlanarLift [LinearOrder FieldOccurrence]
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
    (δ : Fin (m + 2) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (genW : Fin (m + 2) → Fin (2 * dW))
    (hgenW : Function.Injective genW)
    (hk : ∀ i, firstTreeWindowOutput sites dW (genW i) =
      firstTreePlanarOccurrence ((out i).1 + (δ i).val, !(out i).2))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (rExt : ℝ) :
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
    let τ := δ 0
    let Zrel v := Z v - τ
    let δrel (j : Fin (firstTreeRoleCount role .external)) := δ (σ j) - τ
    let o (j : Fin (firstTreeRoleCount role .external)) := out (σ j)
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let Sz v := (Sc v).translate (Z v).val
    let rows (i : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (rowIx i)
    let cols (j : Fin (firstTreeRoleCount role .fastBlack)) := firstTreePatchEnum n (colIx j)
    let CW : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
      ∑ b, selectedPatchMatrix (Sz (cols j).1) D.cutoff.weights b (cols j).2 *
        dressedSourceFastSpatialMatrixElement F₀ z
          (torusFirstStepModeCoordinates ((Sz (rows i).1).white (rows i).2 -
            (Sz (cols j).1).black b))
    let entry : Matrix (Fin (firstTreeRoleCount role .fastBlack))
        (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
      ∑ b, K (cols j).1 b (cols j).2 * lastMode_movingFastPairImage T F₀ z y
        ((Sc (cols j).1).black b + (Zrel (cols j).1).val)
        ((Sc (rows i).1).white (rows i).2 + (Zrel (rows i).1).val) 0
    let exterior := ∏ j, lastModeUltravioletLiftedExternalEntry K D y
      (rExt / Real.sqrt D.cutoff.d.val) (rExt * Real.sqrt D.cutoff.d.val)
      (fun v => (Sc v).black) (fun v => (Sc v).white) (slot j) (o j).2
      (o j).1 (Zrel (slot j).1.1) (δrel j)
    let planar := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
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
    phase * ΦT * (factor * (contractionCovarianceProduct entry h * exterior) * planar) =
      (rExt : ℂ) ^ (m + 2) * ((((∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2 (δ j)) *
        (initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
          initialEndpoint_orderingSign
            (initialEndpoint_windowTuple sites dW (Finset.univ.image genW)))) * ΦP) *
        torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
          (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j))) := by
  intro n Sc label idx role rowIx colIx slot τ Zrel δrel o K Sz rows cols CW entry exterior planar
    eW vT phase ΦT ΦP factor hv
  let out' (j : Fin (m + 2)) : HexVertex := ((out j).1 + τ.val, (out j).2)
  let δ' (j : Fin (m + 1)) := δ j.succ - τ
  have hδ (j : Fin (m + 2)) : Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 δ' j = δ j - τ := by
    refine Fin.cases ?_ (fun _ => rfl) j
    exact (sub_self (δ 0)).symm
  have hout' (j : Fin (m + 2)) : (out' j).1 +
      (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 δ' j).val = (out j).1 + (δ j).val := by
    rw [hδ]
    simp only [out', AddSubgroup.coe_sub]
    abel
  have hproj (j : Fin (m + 2)) : quotientHex (rgPeriodLattice T.basis) (out' j) =
      quotientHex (rgPeriodLattice T.basis) (out j) := by
    apply (quotientHex_eq_iff _ _ _).mpr
    simpa only [out', add_sub_cancel_left] using And.intro τ.property (rfl : (out j).2 = (out j).2)
  let vT' := (torusFirstStepImageSiteEquiv T).symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ out'
  have hv' : vT' = vT := funext fun j => congrArg (torusFirstStepImageSiteEquiv T).symm (hproj j)
  have hk' (j : Fin (m + 2)) : firstTreeWindowOutput sites dW (genW j) =
      firstTreePlanarOccurrence ((out' j).1 +
        (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 δ' j).val, !(out' j).2) := by
    rw [hout']
    exact hk j
  let g := ∏ j, torusFirstStepImageVertexPhase y (out j)
  let g' := ∏ j, torusFirstStepImageVertexPhase y (out' j)
  let χ := ∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2 (δ j)
  let χ' := ∏ j, torusFirstStepImageBoundaryCharacter T y (out j).2 (δ j - τ)
  let signT := (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
    (ExteriorAlgebra.ιMulti ℂ (m + 2) (fun j => Pi.single (vT j) 1))
  let signW := initialEndpoint_orderingSign (firstTreeWindowOutput sites dW ∘ genW) *
    initialEndpoint_orderingSign (initialEndpoint_windowTuple sites dW (Finset.univ.image genW))
  let planarBBF := torusFirstStepBBFCoordinateSummand a CW (fun j => eW (slot j))
    (Finset.univ.image (genW ∘ σ)) S h (fun j => genW (σ j))
  let unitExterior := ∏ j, lastModeUltravioletLiftedExternalEntry K D y
    (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val)
    (fun v => (Sc v).black) (fun v => (Sc v).white) (slot j) (o j).2
    (o j).1 (Zrel (slot j).1.1) (δrel j)
  let rE := (rExt : ℂ) ^ (m + 2)
  have hrExt : exterior = rE * unitExterior := by
    have hdegree : firstTreeRoleCount role .external = m + 2 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr σ
    unfold exterior
    rw [show rExt / Real.sqrt D.cutoff.d.val = rExt * (1 / Real.sqrt D.cutoff.d.val) by
      simp only [div_eq_mul_inv, one_mul]]
    simp only [lastModeUltravioletLiftedExternalEntry_scale, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, rE, unitExterior,
      hdegree]
  let ref := contractionCovarianceProduct entry h * unitExterior * planar
  let entry' : Matrix (Fin (firstTreeRoleCount role .fastBlack))
      (Fin (firstTreeRoleCount role .fastBlack)) ℂ := fun i j =>
    ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T F₀ z y
      ((Sc (cols j).1).black l + (Z (cols j).1).val)
      ((Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val) 0
  let ext (u : Fin (firstTreeRoleCount role .external) → HexVertex)
      (γ : Fin (firstTreeRoleCount role .external) → rgPeriodLattice T.basis) :=
    ∏ j, lastModeUltravioletLiftedExternalEntry K D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val)
      (fun v => (Sc v).black) (fun v => (Sc v).white) (slot j) (u j).2
      (u j).1 (Z (slot j).1.1) (γ j)
  let det' := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S a.blackVertex a.whiteVertex entry' s h).det
  have hcore : ref = contractionCovarianceProduct entry' h * ext o (δ ∘ σ) * det' :=
    hmsosSampledUVSelectedPrincipal_reanchor K F₀ z D y _ _ (fun v => (Sc v).black)
      (fun v => (Sc v).white) rows cols slot (Prod.snd ∘ o) S h a (Prod.fst ∘ o) Z (δ ∘ σ) τ
  have hext : ext (out' ∘ σ) (Fin.cons 0 δ' ∘ σ) = ext o (δ ∘ σ) := by
    unfold ext
    apply Finset.prod_congr rfl
    intro j _
    have hcolour : (out' (σ j)).2 = (out (σ j)).2 := rfl
    simp only [Function.comp_apply, o, lastModeUltravioletLiftedExternalEntry, hcolour, hout']
  have hinjective : Function.Injective vT' := by rwa [hv']
  have hlift := hmsosSampledUVSelectedPrincipalTerm_eq_planarLift F T hT L M D hprofile F₀ z hs
    y hy0 hy1 hy2 p hi hsmall prefactors P hbal a S h out' δ' sites dW genW hgenW hk' σ Z
    hinjective
  have H : (g' * signT) * ΦT * (factor * ref) = (χ' * signW * ΦP) * planarBBF := by
    rw [hcore, ← hext]
    dsimp only at hlift
    rw [show (torusFirstStepImageSiteEquiv T).symm ∘
      quotientHex (rgPeriodLattice T.basis) ∘ out' = vT from hv'] at hlift
    simpa only [hδ, g', signT, factor, ΦT, ΦP, χ', signW, planarBBF, ext, entry', det',
      out', Function.comp_apply, mul_assoc] using hlift
  have hχ : g * χ' = g' * χ := hmsosSampledUVOutputGauge_reanchor T y out δ τ
  have hg' : g' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    unfold torusFirstStepImageVertexPhase
    apply mul_ne_zero _ (torusFirstStepLocalGauge_ne_zero _ _)
    cases (out' j).2 <;> simp [torusFirstStepImageColourSign]
  have habs : (g * signT) * ΦT * (factor * ref) = (χ * signW * ΦP) * planarBBF := by
    apply mul_left_cancel₀ hg'
    calc
      _ = g * ((g' * signT) * ΦT * (factor * ref)) := by ac_rfl
      _ = g * ((χ' * signW * ΦP) * planarBBF) := congrArg (g * ·) H
      _ = (g * χ') * (signW * ΦP * planarBBF) := by ac_rfl
      _ = _ := by rw [hχ]; ac_rfl
  rw [hrExt]
  change (g * signT) * ΦT * (factor * (contractionCovarianceProduct entry h * (rE * unitExterior)) * planar) =
    rE * ((χ * signW * ΦP) * planarBBF)
  calc
    _ = rE * ((g * signT) * ΦT * (factor * ref)) := by dsimp only [ref]; ac_rfl
    _ = _ := congrArg (rE * ·) habs

end TiltedIsing.Impl.Transfer

end
