-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftDiameter
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortLineMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeMass
import Mathlib.Tactic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortHistoryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortPatchCaps

/-! # Patch masses for the short scalar covariance marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical InnerProductSpace

/-- Every selected-line mark is bounded by the product of the same
short quotient line masses. The marked line additionally spends
the nonprincipal-image winding factor. -/
private theorem physicalFieldRegularShortCovarianceMark_line_le_of_fibreMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (sign : ℂ)
    (a : PhysicalFieldRegularAllocatedHistory D T e k n)
    (u : a.Lifts hT) (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {η : ℝ} (hη : 0 ≤ η) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let _slot := firstTreeInputSlotEnum word
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := a.referenceSlot hT
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let full (l : a.Line) := C (jetKernelOneStepHistoryBlackEmbedding hist l)
      (jetKernelOneStepHistoryWhiteEmbedding hist l)
    let _principal (l : a.Line) := physicalVacuumNativeSiteImage S O j
      (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)) 0
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight η d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let M (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    Summable mass →
    (∀ b w, HasSum (physicalVacuumNativeSiteImage S O j (xB b) (xW w)) (C b w)) →
    ∀ l : a.Line,
      ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign a u (.inr (.inl l))‖ ≤
        Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖sign * (∏ v, alloc v)‖ *
            (∏ l', M l') * ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖) := by
  intro i word slot slots role f bs ws tree hist x xB xW C full principal alloc mass M hf hC l
  have hm (t : a.Line) :
      ‖full t‖ ≤ M t ∧ ‖principal t‖ ≤ M t ∧
      ‖full t - principal t‖ ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) * M t := by
    let b := jetKernelOneStepHistoryBlackEmbedding hist t
    let w := jetKernelOneStepHistoryWhiteEmbedding hist t
    have hb : jetShellSite (xB b) ∈ a.liftedSupport hT u := a.liftedSlot_mem hT u (bs b)
    have hw : jetShellSite (xW w) ∈ a.liftedSupport hT u := a.liftedSlot_mem hT u (ws w)
    have hshort := (a.shortLift_pair_lt hT u hu (xB b) (xW w) hb hw).le
    exact physicalVacuumNativeSite_shortLine_le_of_fibreMass S O j
      (xB b) (xW w) (C b w) hη hshort hf (hC b w)
  let decay := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4))
  have hM (t : a.Line) : 0 ≤ M t := (norm_nonneg _).trans (hm t).1
  have hline := vacuumShortSelectedLine_norm_le_of_imageMass l full principal (hm l).2.2
  have hprod :
      (∏ t ∈ Finset.univ.erase l, ‖if t < l then principal t else full t‖) ≤
        ∏ t ∈ Finset.univ.erase l, M t := by
    apply Finset.prod_le_prod₀ (fun t _ => norm_nonneg _)
    intro t _
    split_ifs
    · exact (hm t).2.1
    · exact (hm t).1
  have h := hline.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.exp_nonneg _) (hM l)))
  rw [mul_assoc, Finset.mul_prod_erase Finset.univ M (Finset.mem_univ l)] at h
  let L (t : a.Line) := physicalVacuumNativeSiteImage S O j
    (x (bs (jetKernelOneStepHistoryBlackEmbedding hist t)))
    (x (ws (jetKernelOneStepHistoryWhiteEmbedding hist t)))
    (torusFirstStep_periodModeEquiv T
      (u.val.1 (f.blackVertex (jetKernelOneStepHistoryBlackEmbedding hist t)) -
        u.val.1 (f.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding hist t))))
  have hL : L = principal := by
    funext t
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j
      (x (bs (jetKernelOneStepHistoryBlackEmbedding hist t)))
      (x (ws (jetKernelOneStepHistoryWhiteEmbedding hist t))) _ _
  let amp := sign * (∏ v, alloc v)
  let residual := outerResidualIntegral tree f.blackVertex f.whiteVertex hist C
  change ‖amp * outerFirstChangedFactor full L l * residual‖ ≤ _
  rw [hL, norm_mul, norm_mul]
  calc
    _ ≤ ‖amp‖ * (decay * ∏ t, M t) * ‖residual‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg amp)) (norm_nonneg residual)
    _ = _ := by ring
/-- Sum the nonprincipal images of a single marked retained-field
cofactor entry while keeping the grouped mixed minor intact. -/
private theorem physicalFieldRegularShortCovarianceMark_residualMass_of_weightedCovariance
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (sign : ℂ)
    (a : PhysicalFieldRegularAllocatedHistory D T e k n)
    (u : a.Lifts hT)
    {w B L : ℝ} (hw : 0 ≤ w)
    (hperiod : ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
      B + L ≤ momentumNorm (γ.val.1, γ.val.2)) :
    let i := a.outer
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := a.referenceSlot hT
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let Γ := rgPeriodLattice T.basis
    let lifted : Matrix (Fin (firstTreeRoleCount role .fastBlack)) (Fin (firstTreeRoleCount role .fastBlack)) ℂ :=
      fun b d => physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws d))
        (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex d)))
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (x : HexCoord) := firstIntegrationSpatialWeight w x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    Summable mass →
    ∀ (b d : Fin (firstTreeRoleCount role .fastBlack - tree.toList.length)),
      let p := contractionResidualBlack hist b
      let q := contractionResidualWhite hist d
      let xB := x (bs p) + (u.val.1 (f.blackVertex p)).val
      let xW := x (ws q) + (u.val.1 (f.whiteVertex q)).val
      let z := torusFirstStepModeCoordinates xB - torusFirstStepModeCoordinates xW
      let spatial := if momentumNorm (z.1,z.2) ≤ B then Real.exp (-w * Real.sqrt L) else 1
      let factor := ‖sign * (∏ v, alloc v) *
          contractionCovarianceProduct lifted hist‖ *
        ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted d (Pi.single b 1)‖
      let row (γ : {γ : Γ // γ ≠ 0}) :=
        physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign a u (.inr (.inr ((b,d),γ)))
      Summable (fun γ => ‖row γ‖) ∧
        (∑' γ, ‖row γ‖) ≤ factor * (spatial * ∑' x, mass x) := by
  intro i slots role f bs ws tree hist x C Γ lifted alloc mass hmass b d p q xB xW z spatial factor row
  let γmap (γ : {γ : Γ // γ ≠ 0}) : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0} :=
    ⟨torusFirstStep_periodModeEquiv T γ.val, fun h =>
      γ.property ((torusFirstStep_periodModeEquiv T).injective (h.trans (map_zero _).symm))⟩
  have hInjective : Function.Injective γmap := by
    intro a b he
    apply Subtype.ext
    exact (torusFirstStep_periodModeEquiv T).injective (congrArg Subtype.val he)
  let image (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :=
    ‖physicalVacuumNativeSiteImage S O j xB xW γ.val‖
  have hImageBound : Summable image ∧ (∑' γ, image γ) ≤ spatial * ∑' x, mass x := by
    by_cases hshort : momentumNorm (z.1,z.2) ≤ B
    · simpa only [spatial, ite_eq_left hshort] using
        physicalVacuumNativeSiteImage_mass_le_of_shortLift S O j xB xW hw hperiod hshort hmass
    · let shift (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) := z + γ.val.val
      have hinj : Function.Injective shift :=
        fun _ _ he => Subtype.ext (Subtype.ext (add_left_cancel he))
      have hle (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :
          image γ ≤ mass (shift γ) := by
        change ‖physicalVacuumNativeSiteImage S O j xB xW γ.val‖ ≤ _
        rw [nativeSiteImage_norm]
        change ‖physicalVacuumNativeLatticeRow S.family S.member O j (shift γ)‖ ≤ _
        apply le_mul_of_one_le_left (norm_nonneg _)
        apply Real.one_le_exp
        exact mul_nonneg hw (Real.sqrt_nonneg _)
      have hShift := hmass.comp_injective hinj
      have hS := hShift.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      refine ⟨hS, ?_⟩
      simp only [spatial, ite_eq_right hshort, one_mul]
      exact (hS.tsum_le_tsum hle hShift).trans
        (tsum_comp_le_tsum_of_inj hmass (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hinj)
  obtain ⟨hImage, hBound⟩ := hImageBound
  have hRow (γ : {γ : Γ // γ ≠ 0}) : ‖row γ‖ = factor * image (γmap γ) := by
    let entry := physicalVacuumNativeSiteImage S O j (x (bs p)) (x (ws q))
      (torusFirstStep_periodModeEquiv T
        (u.val.1 (f.blackVertex p) - u.val.1 (f.whiteVertex q) + γ.val))
    let cofactor := shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist
      C lifted d (Pi.single b 1)
    let line (l : Fin tree.toList.length) :=
      lifted (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l)
    change ‖((sign * (∏ v, alloc v) *
      ∏ l, line l) * (entry * cofactor))‖ = _
    have hprod : (∏ l, line l) = contractionCovarianceProduct lifted hist :=
      (torusFirstStep_contractionCovarianceProduct_eq_selectedLines lifted hist).symm
    have he : ‖entry‖ = image (γmap γ) :=
      nativeSiteImage_norm_add_lifts S O j (x (bs p)) (x (ws q))
        (u.val.1 (f.blackVertex p)) (u.val.1 (f.whiteVertex q)) γ.val
    rw [hprod]
    change ‖(sign * (∏ v, alloc v) *
      contractionCovarianceProduct lifted hist) * (entry * cofactor)‖ =
      (‖sign * (∏ v, alloc v) * contractionCovarianceProduct lifted hist‖ *
        ‖cofactor‖) * image (γmap γ)
    simp only [norm_mul, he]
    ring
  change Summable image at hImage
  change (∑' γ, image γ) ≤ _ at hBound
  have hParts := (hImage.comp_injective hInjective).mul_left factor
  refine ⟨hParts.congr (fun γ => (hRow γ).symm), ?_⟩
  simp_rw [hRow]
  rw [tsum_mul_left]
  have hNonneg : 0 ≤ factor := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((tsum_comp_le_tsum_of_inj hImage (fun _ => norm_nonneg _) hInjective).trans hBound) hNonneg

/-- For the named short residual row, sum the image of the marked
entry in absolute value while retaining the original cofactor and
the same fibre majorant on every selected line. -/
private theorem physicalFieldRegularShortCovarianceMark_residualMass_le_of_fibreMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (sign : ℂ)
    (a : PhysicalFieldRegularAllocatedHistory D T e k n)
    (u : a.Lifts hT) (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {η : ℝ} (hη : 0 ≤ η) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := a.referenceSlot hT
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)

    let q := firstTreeRoleCount role .fastBlack
    let Γ := rgPeriodLattice T.basis
    let P : Matrix (Fin q) (Fin q) ℂ := fun b w => physicalVacuumNativeSiteImage S O j (xB b) (xW w) 0
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight η d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let M (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    Summable mass →
    ∀ (b w : Fin (q - tree.toList.length)),
      let cf := shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P w (Pi.single b 1)
      let row (γ : {g : Γ // g ≠ 0}) := physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign a u
        (.inr (.inr ((b,w),γ)))
      Summable (fun γ => ‖row γ‖) ∧
        (∑' γ, ‖row γ‖) ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖sign * ∏ v, alloc v‖ * (∏ l, M l) *
            ‖cf‖ * ∑' d, mass d) := by
  intro i word slots role f bs ws tree hist x xB xW C q Γ P alloc mass M hf b w cf row
  let B := vacuumTreeSystole T / 4
  let L := 3 * vacuumTreeSystole T / 4
  have hperiod (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
      B + L ≤ momentumNorm (γ.val.1,γ.val.2) := by
    let eqv := torusFirstStep_periodModeEquiv T
    let p := eqv.symm γ
    have hp : p ≠ 0 := by
      intro h
      apply hγ
      rw [← eqv.apply_symm_apply γ, ← show p = eqv.symm γ from rfl, h, map_zero]
    have hlen := (vacuumTreeSystole_spec T).2 p hp
    have he : γ.val = torusFirstStepModeCoordinates p.val :=
      (congrArg Subtype.val (eqv.apply_symm_apply γ)).symm
    rw [show B + L = vacuumTreeSystole T by dsimp [B,L]; ring, he]
    simpa [torusFirstStepModeCoordinates, momentumNorm, rgIntegerDisplacement] using hlen
  have hclose (b w : Fin q) :
      let z := torusFirstStepModeCoordinates (xB b) - torusFirstStepModeCoordinates (xW w)
      momentumNorm (z.1,z.2) ≤ B := by
    exact (a.shortLift_pair_lt hT u hu (xB b) (xW w)
      (a.liftedSlot_mem hT u (bs b)) (a.liftedSlot_mem hT u (ws w))).le
  let lifted : Matrix (Fin q) (Fin q) ℂ := fun b w =>
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w))
      (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w)))
  have hP : lifted = P := by
    ext b w
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs b)) (x (ws w)) _ _
  have hprincipal (l : a.Line) :
      ‖P (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l)‖ ≤ M l := by
    let d := torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
      torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l))
    let Γ' := torusFirstStepModePeriodLattice T
    have hsum : Summable (fun γ : Γ' => mass (d+γ.val)) :=
      hf.comp_injective (fun _ _ h => Subtype.ext (add_left_cancel h))
    change ‖physicalVacuumNativeSiteImage S O j _ _ 0‖ ≤ M l
    rw [physicalVacuumNativeSiteImage_norm_eq]
    refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (hsum.le_tsum 0 fun γ _ => ?_)
    · exact Real.one_le_exp (mul_nonneg hη (Real.sqrt_nonneg _))
    · exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hlines : ‖contractionCovarianceProduct P hist‖ ≤ ∏ l, M l := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hprincipal l)
  let amp := sign * ∏ v, alloc v
  have ho := physicalFieldRegularShortCovarianceMark_residualMass_of_weightedCovariance
    D β ξ hT G cut S O r e j sign a u hη hperiod hf b w
  have hh := hclose (contractionResidualBlack hist b) (contractionResidualWhite hist w)
  dsimp only at hh
  change Summable (fun γ => ‖row γ‖) ∧
    (∑' γ, ‖row γ‖) ≤
      (‖amp * contractionCovarianceProduct lifted hist‖ *
        ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted w (Pi.single b 1)‖) *
      ((if momentumNorm ((torusFirstStepModeCoordinates (xB (contractionResidualBlack hist b)) -
          torusFirstStepModeCoordinates (xW (contractionResidualWhite hist w))).1,
          (torusFirstStepModeCoordinates (xB (contractionResidualBlack hist b)) -
          torusFirstStepModeCoordinates (xW (contractionResidualWhite hist w))).2) ≤ B
        then Real.exp (-η * Real.sqrt L) else 1) * ∑' d, mass d) at ho
  rw [hP, ite_eq_left hh, norm_mul] at ho
  refine ⟨ho.1,?_⟩
  refine ho.2.trans ?_
  have hδ : 0 ≤ Real.exp (-η * Real.sqrt L) * ∑' d, mass d :=
    mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun t => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ‖amp‖ * (∏ l, M l) * ‖cf‖ * (Real.exp (-η * Real.sqrt L) * ∑' d, mass d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlines (norm_nonneg _)) (norm_nonneg _)) hδ
    _ = _ := by dsimp only [L,amp]; ring
/-- At one compatible short history, endpoint marks vanish and the
selected lines and residual entries have the same product of fibre
masses. The residual count is the square of the number of surviving
pairs. The two supplied patch caps apply to the intact determinant
and the grouped cofactor, respectively. -/
private theorem physicalFieldRegularShortCovarianceMark_mass_le_of_patchCaps
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (sign : ℂ)
    (a : PhysicalFieldRegularAllocatedHistory D T e k n)
    (u : a.Lifts hT) (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {η P₀ Gl Gr : ℝ} (hη : 0 ≤ η) (hP₀ : 0 ≤ P₀) (_hGl₀ : 0 ≤ Gl) (_hGr₀ : 0 ≤ Gr) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := a.referenceSlot hT
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)

    let q := firstTreeRoleCount role .fastBlack
    let Γ := rgPeriodLattice T.basis
    let P : Matrix (Fin q) (Fin q) ℂ := fun b w => physicalVacuumNativeSiteImage S O j (xB b) (xW w) 0
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight η d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let M (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    Summable mass →
    (∀ b w, HasSum (physicalVacuumNativeSiteImage S O j (xB b) (xW w)) (C b w)) →
    ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ * P₀ ≤ Gl →
    (∀ b w : Fin (q-tree.toList.length),
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P w (Pi.single b 1)‖ * P₀ ≤ Gr) →
    let row := physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign a u
    Summable (fun u => ‖row u‖) ∧
      (∑' u, ‖row u‖) * P₀ ≤
        Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖sign * ∏ v, alloc v‖ * ∏ l, M l) *
          ((tree.toList.length : ℝ) * Gl +
            ((q-tree.toList.length : ℕ) : ℝ)^2 * ((∑' d, mass d) * Gr)) := by
  intro i word slots role f bs ws tree hist x xB xW C q Γ P alloc mass M hf hC hGl hGr row
  let E₀ := Fin (k+1)
  let L := a.Line
  let R := Fin (q-tree.toList.length)
  let Z := {g : Γ // g ≠ 0}
  let b := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
    (‖sign * ∏ v, alloc v‖ * ∏ l, M l)
  let fr (u : E₀ ⊕ L ⊕ (R × R) × Z) : ℝ := ‖row u‖
  let image (b w : Fin q) (γ : Γ) :=
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
  have hv (v : E₀) : fr (.inl v) = 0 := by
    change ‖vacuumShortLiftChanges tree f.blackVertex f.whiteVertex hist
      (sign) alloc C image u.val.1 (.inl v)‖ = 0
    rw [vacuumShortLiftChanges_endpoint_eq_zero, norm_zero]
  have hl := physicalFieldRegularShortCovarianceMark_line_le_of_fibreMass D β ξ hT G cut S O r e j sign a u hu hη hf hC
  have hr := physicalFieldRegularShortCovarianceMark_residualMass_le_of_fibreMass
    D β ξ hT G cut S O r e j sign a u hu hη hf
  have hMass (x : HexCoord) : 0 ≤ mass x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun l _ => tsum_nonneg fun _ => hMass _))
  have hLine (l : L) : fr (.inr (.inl l)) ≤
      b * ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ := by
    exact (hl l).trans_eq (mul_assoc _ _ _).symm
  have hRes (mark : R × R) : Summable (fun z : Z => fr (.inr (.inr (mark,z)))) ∧
      (∑' z : Z, fr (.inr (.inr (mark,z)))) ≤
        b * ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P mark.2 (Pi.single mark.1 1)‖ *
          ∑' d, mass d := by
    let d := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let f₀ := ‖sign * ∏ v, alloc v‖ * ∏ l, M l
    let c₀ := ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P mark.2 (Pi.single mark.1 1)‖
    have he : d * (f₀ * c₀ * ∑' t, mass t) = b * c₀ * ∑' t, mass t := by
      change d * (f₀ * c₀ * ∑' t, mass t) = ((d*f₀)*c₀) * ∑' t, mass t
      rw [← mul_assoc d, ← mul_assoc d]
    exact ⟨(hr mark.1 mark.2).1,(hr mark.1 mark.2).2.trans_eq he⟩
  have hs : Summable (fun z : (R × R) × Z => fr (.inr (.inr z))) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun r => (hRes r).1,Summable.of_finite⟩
  have hLine' (l : L) : fr (.inr (.inl l)) * P₀ ≤ b * Gl :=
    (mul_le_mul_of_nonneg_right (hLine l) hP₀).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGl hb)
  have hRes' (r : R × R) :
      Summable (fun z : Z => fr (.inr (.inr (r,z))) * P₀) ∧
      (∑' z : Z, fr (.inr (.inr (r,z))) * P₀) ≤ b * ((∑' d, mass d) * Gr) := by
    let t := ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P r.2 (Pi.single r.1 1)‖
    refine ⟨(hRes r).1.mul_right P₀,?_⟩
    rw [tsum_mul_right]
    calc
      _ ≤ (b * t * ∑' d, mass d) * P₀ := mul_le_mul_of_nonneg_right (hRes r).2 hP₀
      _ = b * ((∑' d, mass d) * (t * P₀)) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hGr r.1 r.2) (tsum_nonneg hMass)) hb
  have h := sum_short_marks (fun v => fr v * P₀) (fun _ => mul_nonneg (norm_nonneg _) hP₀)
    (fun v => by rw [hv v,zero_mul]) hLine' hRes'
  rw [tsum_mul_right] at h
  refine ⟨Summable.sum _ Summable.of_finite (Summable.sum _ Summable.of_finite hs), h.2.trans_eq ?_⟩
  change (Fintype.card L : ℝ) * (b * Gl) +
    (Fintype.card R : ℝ)^2 * (b * ((∑' d, mass d) * Gr)) =
      b * ((tree.toList.length : ℝ) * Gl +
        ((q-tree.toList.length : ℕ) : ℝ)^2 * ((∑' d, mass d) * Gr))
  simp only [L,R,PhysicalFieldRegularAllocatedHistory.Line,Fintype.card_fin,mul_add]
  congr 1 <;> ac_rfl
/-- The full projected patch determinant is retained while summing
the short marks at one history. The torus determinant controls the
selected-line marks. The torus/plane cofactor controls the residual
entry marks. Both have the same product of quotient line masses. -/
theorem physicalFieldRegularShortCovarianceMark_mass_mul_patch_le_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (sign : ℂ)
    (a : PhysicalFieldRegularAllocatedHistory D T e k G.modes)
    (u : a.Lifts hT) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (fat : Fin (k+1) → Bool)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ)
    (hshort : a.treeLength hT u < vacuumTreeSystole T / 4) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := a.referenceSlot hT
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)

    let q := firstTreeRoleCount role .fastBlack
    let Γ := rgPeriodLattice T.basis
    let P : Matrix (Fin q) (Fin q) ℂ := fun b w => physicalVacuumNativeSiteImage S O j (xB b) (xW w) 0
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight μ d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let massLine (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    let reference := vacuumRegularLiftReference D T hT e a.1 a.2.1
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (reference.endpoint v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (reference.endpoint v) (reference.embedded v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let missing := ∑ v, Fintype.card (patch v).2.2.Residual
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    (∀ b w, HasSum (physicalVacuumNativeSiteImage S O j (xB b) (xW w)) (C b w)) →
    let price := 4 * Real.exp 4
    let pairs := ∑ v, (patch v).1
    let cap := (Real.exp (2*η*pairs) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) *
      price^(pairs-q+tree.toList.length)
    let row := physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign a u
    2 * (pairs - q) = firstTreeRoleCount role .external ∧
    Summable (fun u => ‖row u‖) ∧
      (∑' u, ‖row u‖) * Kdet ≤
        Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖sign * ∏ v, alloc v‖ * ∏ l, massLine l) *
          (((tree.toList.length : ℝ) + ((q-tree.toList.length : ℕ) : ℝ)^2 * (M * price)) * cap) := by
  intro i word slots role f bs ws tree hist x xB xW C q Γ P alloc mass massLine reference patch patchT
    Kdet missing symbol χs hSpec hmass hf hM hC price pairs cap row
  have hdet₀ : 0 ≤ Kdet := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hprice : 0 ≤ price := by unfold price; positivity
  have hcap : 0 ≤ cap := by unfold cap; positivity
  have hle (x : HexCoord) : ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖ ≤ mass x :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hμ.le (Real.sqrt_nonneg _)))
  have hs := hf.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hPlane := (hs.tsum_le_tsum hle hf).trans hM
  obtain ⟨hcount,hG,hCof₀⟩ := physicalField_regularResidual_patchCaps_of_stencilMass
    D hT G cut S O weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j a
    u L Pmatch fat hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hSpec hs hPlane hmass
  have hCof (b w : Fin (q-tree.toList.length)) :
      ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P w (Pi.single b 1)‖ * Kdet ≤ cap*price := by
    let P' : Matrix (Fin q) (Fin q) ℂ := fun b w =>
      physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w))
        (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w)))
    have he : P' = P := by
      funext b w
      exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs b)) (x (ws w)) _ _
    have hc := hCof₀ b w
    change ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P' w
      (Pi.single b 1)‖ * Kdet ≤ cap * price at hc
    simpa only [he] using hc
  obtain ⟨hS,hbound⟩ := physicalFieldRegularShortCovarianceMark_mass_le_of_patchCaps
    D β ξ hT G cut S O r e j sign a u hshort hμ.le hdet₀ hcap (mul_nonneg hcap hprice) hf hC hG hCof
  have hline (l : a.Line) : 0 ≤ massLine l := tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hFactor : 0 ≤ Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (‖sign * ∏ v, alloc v‖ * ∏ l, massLine l) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun l _ => hline l))
  refine ⟨hcount,hS,hbound.trans (mul_le_mul_of_nonneg_left ?_ hFactor)⟩
  calc
    _ ≤ (tree.toList.length : ℝ) * cap +
        ((q-tree.toList.length : ℕ) : ℝ)^2 * (M * (cap*price)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (mul_nonneg hcap hprice))
        (sq_nonneg _))
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
