-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import Mathlib.Tactic

/-! # The short-lift marks on the revised vacuum index -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- The signed short residual row is the original marked image on the
unique short lift. Its existing patch and image estimates apply to
the same evaluator, including the original forest interpolation. -/
theorem physicalVacuumTreeSplitRow_shortResidual_eq
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (h : a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4)
    (c : let i := a.outer
      let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
      let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
      let R := Fin (firstTreeRoleCount role .fastBlack - i.2.2.1.val.toList.length)
      (R × R) × {γ : rgPeriodLattice T.basis // γ ≠ 0}) :
    physicalVacuumTreeSplitRow D β ξ hT G cut S O r e (.short j a h (.inr (.inr c))) =
      physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (.regular j a (a.shortestLift hT) (.inr (.inr c))) := by
  rfl

/-- The nonprincipal images of a short displacement pay three quarters
of the shortest period, in the actual reflected Fourier coordinates. -/
theorem physicalVacuumNativeSiteImage_mass_le_of_quarterSystole
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x z : HexCoord)
    {a : ℝ} (ha : 0 ≤ a)
    (hshort : let d := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
      momentumNorm (d.1,d.2) ≤ vacuumTreeSystole T / 4)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖)) :
    let f (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :=
      ‖physicalVacuumNativeSiteImage S O j x z γ.val‖
    Summable f ∧ (∑' γ, f γ) ≤ Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      ∑' d : HexCoord, firstIntegrationSpatialWeight a d *
        ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖ := by
  apply physicalVacuumNativeSiteImage_mass_le_of_shortLift S O j x z ha _ hshort hf
  intro γ hγ
  let e := torusFirstStep_periodModeEquiv T
  let p := e.symm γ
  have hp : p ≠ 0 := by
    intro h
    apply hγ
    rw [← e.apply_symm_apply γ, ← show p = e.symm γ from rfl, h, map_zero]
  have hlen := (vacuumTreeSystole_spec T).2 p hp
  have hea : γ.val = torusFirstStepModeCoordinates p.val :=
    (congrArg Subtype.val (e.apply_symm_apply γ)).symm
  rw [show vacuumTreeSystole T / 4 + 3 * vacuumTreeSystole T / 4 = vacuumTreeSystole T by ring, hea]
  simpa [torusFirstStepModeCoordinates, momentumNorm, rgIntegerDisplacement] using hlen

/-- Isolate the selected line difference before estimating the other
selected propagators and the intact residual determinant. -/
theorem vacuumShortSelectedLine_norm_le_of_imageMass
    {n : ℕ} (l : Fin n) (torus plane : Fin n → ℂ)
    {δ : ℝ} (hδ : ‖torus l - plane l‖ ≤ δ) :
    ‖outerFirstChangedFactor torus plane l‖ ≤
      δ * ∏ j ∈ Finset.univ.erase l, ‖if j < l then plane j else torus j‖ := by
  let f (j : Fin n) := if j < l then plane j else if j = l then torus j - plane j else torus j
  unfold outerFirstChangedFactor
  change ‖∏ j, f j‖ ≤ _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ l), norm_mul, norm_prod]
  have hf : f l = torus l - plane l := by simp [f]
  rw [hf]
  apply mul_le_mul hδ _ (Finset.prod_nonneg fun j _ => norm_nonneg _) (le_trans (norm_nonneg _) hδ)
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro j hj
  have hjl := (Finset.mem_erase.mp hj).1
  by_cases h : j < l <;> simp [f, h, hjl]

/-- The signed difference of full and principal covariances spends
the nonprincipal image mass on a short displacement. -/
theorem physicalVacuumNativeSite_sub_principal_le_of_quarterSystole
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x z : HexCoord) (C : ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (hshort : let d := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z
      momentumNorm (d.1,d.2) ≤ vacuumTreeSystole T / 4)
    (hf : Summable (fun d : HexCoord => firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖))
    (hC : HasSum (physicalVacuumNativeSiteImage S O j x z) C) :
    ‖C - physicalVacuumNativeSiteImage S O j x z 0‖ ≤
      Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        ∑' d : HexCoord, firstIntegrationSpatialWeight a d *
          ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖ := by
  let I (γ : torusFirstStepModePeriodLattice T) := physicalVacuumNativeSiteImage S O j x z γ
  let Z := {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}
  have h := hC.summable.tsum_eq_add_tsum_ite 0
  rw [hC.tsum_eq] at h
  have he : (∑' γ : Z, I γ.val) = C - I 0 := by
    refine (tsum_subtype {γ | γ ≠ 0} I).trans ?_
    have hi (γ : torusFirstStepModePeriodLattice T) :
        Set.indicator {γ | γ ≠ 0} I γ = if γ = 0 then 0 else I γ := by
      by_cases hγ : γ = 0 <;> simp [Set.indicator, hγ]
    simp_rw [hi]
    exact (eq_sub_iff_add_eq').mpr h.symm
  have hm := physicalVacuumNativeSiteImage_mass_le_of_quarterSystole S O j x z ha hshort hf
  change ‖C - I 0‖ ≤ _
  rw [← he]
  exact (norm_tsum_le_tsum_norm hm.1).trans hm.2

/-- Every selected-line mark on the actual short fibre uses a
nonprincipal image for that line. All other lines keep their
telescoping factors and the intact torus determinant. -/
theorem physicalVacuumRegularShortTreeRow_line_le_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {η : ℝ} (hη : 0 ≤ η) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slot := firstTreeInputSlotEnum word
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
    let full (l : a.Line) := C (jetKernelOneStepHistoryBlackEmbedding hist l)
      (jetKernelOneStepHistoryWhiteEmbedding hist l)
    let principal (l : a.Line) := physicalVacuumNativeSiteImage S O j
      (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)) 0
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight η d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    Summable mass →
    (∀ b w, HasSum (physicalVacuumNativeSiteImage S O j (xB b) (xW w)) (C b w)) →
    ∀ l : a.Line,
      ‖physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a u (.inr (.inl l))‖ ≤
        ‖physicalVacuumOrderSign (m+1) i * (∏ v, alloc v)‖ *
          (Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) * ∑' d, mass d) *
          (∏ l' ∈ Finset.univ.erase l, ‖if l' < l then principal l' else full l'‖) *
          ‖outerResidualIntegral tree f.blackVertex f.whiteVertex hist C‖ := by
  intro i word slot slots role f bs ws tree hist x xB xW C full principal alloc mass hf hC l
  let b := jetKernelOneStepHistoryBlackEmbedding hist l
  let w := jetKernelOneStepHistoryWhiteEmbedding hist l
  have hb : jetShellSite (xB b) ∈ a.liftedSupport hT u := a.liftedSlot_mem hT u (bs b)
  have hw : jetShellSite (xW w) ∈ a.liftedSupport hT u := a.liftedSlot_mem hT u (ws w)
  have hshort := (a.shortLift_pair_lt hT u hu (xB b) (xW w) hb hw).le
  have hdiff := physicalVacuumNativeSite_sub_principal_le_of_quarterSystole S O j
    (xB b) (xW w) (C b w) hη hshort hf (hC b w)
  let L (l : a.Line) := physicalVacuumNativeSiteImage S O j
    (x (bs (jetKernelOneStepHistoryBlackEmbedding hist l)))
    (x (ws (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    (torusFirstStep_periodModeEquiv T
      (u.val.1 (f.blackVertex (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        u.val.1 (f.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding hist l))))
  have hL : L = principal := by
    funext h
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j
      (x (bs (jetKernelOneStepHistoryBlackEmbedding hist h)))
      (x (ws (jetKernelOneStepHistoryWhiteEmbedding hist h))) _ _
  let amp := physicalVacuumOrderSign (m+1) i * (∏ v, alloc v)
  let residual := outerResidualIntegral tree f.blackVertex f.whiteVertex hist C
  change ‖amp * outerFirstChangedFactor full L l * residual‖ ≤ _
  rw [hL, norm_mul, norm_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (vacuumShortSelectedLine_norm_le_of_imageMass l full principal hdiff)
    (norm_nonneg amp)) (norm_nonneg residual)

end TiltedIsing.Impl.RG.Packet3

