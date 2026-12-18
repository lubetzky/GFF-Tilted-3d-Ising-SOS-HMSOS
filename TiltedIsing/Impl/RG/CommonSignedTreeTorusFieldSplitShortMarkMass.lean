-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftDiameter
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortLineMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeMass
import Mathlib.Tactic

/-! # Short field marks spend the nonprincipal reserve before summing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

/-- Every selected-line mark is bounded by the product of the same
short quotient line masses. The marked line additionally spends
the nonprincipal-image winding factor. -/
theorem physicalFieldRegularShortTreeRow_line_le_of_fibreMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (out : Finset (Fin (2*G.modes)))
    (a : PhysicalFieldRegularAllocatedHistory D T e k G.modes)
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
      ‖physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j out a u (.inr (.inl l))‖ ≤
        Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * (∏ v, alloc v)‖ *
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
  let amp := physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * (∏ v, alloc v)
  let residual := outerResidualIntegral tree f.blackVertex f.whiteVertex hist C
  change ‖amp * outerFirstChangedFactor full L l * residual‖ ≤ _
  rw [hL, norm_mul, norm_mul]
  calc
    _ ≤ ‖amp‖ * (decay * ∏ t, M t) * ‖residual‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg amp)) (norm_nonneg residual)
    _ = _ := by ring
/-- Sum the nonprincipal images of a single marked retained-field
cofactor entry while keeping the grouped mixed minor intact. -/
theorem physicalFieldRegularShortTreeRow_residualMass_of_weightedCovariance
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (out : Finset (Fin (2*G.modes)))
    (a : PhysicalFieldRegularAllocatedHistory D T e k G.modes)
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
      let factor := ‖physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * (∏ v, alloc v) *
          contractionCovarianceProduct lifted hist‖ *
        ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted d (Pi.single b 1)‖
      let row (γ : {γ : Γ // γ ≠ 0}) :=
        physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j out a u (.inr (.inr ((b,d),γ)))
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
    change ‖((physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * (∏ v, alloc v) *
      ∏ l, line l) * (entry * cofactor))‖ = _
    have hprod : (∏ l, line l) = contractionCovarianceProduct lifted hist :=
      (torusFirstStep_contractionCovarianceProduct_eq_selectedLines lifted hist).symm
    have he : ‖entry‖ = image (γmap γ) :=
      nativeSiteImage_norm_add_lifts S O j (x (bs p)) (x (ws q))
        (u.val.1 (f.blackVertex p)) (u.val.1 (f.whiteVertex q)) γ.val
    rw [hprod]
    change ‖(physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * (∏ v, alloc v) *
      contractionCovarianceProduct lifted hist) * (entry * cofactor)‖ =
      (‖physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * (∏ v, alloc v) * contractionCovarianceProduct lifted hist‖ *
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
theorem physicalFieldRegularShortTreeRow_residualMass_le_of_fibreMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (out : Finset (Fin (2*G.modes)))
    (a : PhysicalFieldRegularAllocatedHistory D T e k G.modes)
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
      let row (γ : {g : Γ // g ≠ 0}) := physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j out a u
        (.inr (.inr ((b,w),γ)))
      Summable (fun γ => ‖row γ‖) ∧
        (∑' γ, ‖row γ‖) ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * ∏ v, alloc v‖ * (∏ l, M l) *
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
  let amp := physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) out i * ∏ v, alloc v
  have ho := physicalFieldRegularShortTreeRow_residualMass_of_weightedCovariance
    D β ξ hT G cut S O r e j out a u hη hperiod hf b w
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
end TiltedIsing.Impl.RG.Packet3

