-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeDecay
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights
import Mathlib.Tactic

/-! # Spatial weight of the marked image of a named vacuum row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

private theorem nativeSiteImage_norm
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (w b : HexCoord)
    (γ : torusFirstStepModePeriodLattice T) :
    ‖physicalVacuumNativeSiteImage S O j w b γ‖ =
      ‖physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates w - torusFirstStepModeCoordinates b + γ.val)‖ := by
  have hgauge : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  simp [physicalVacuumNativeSiteImage, torusFirstTreesWhiteSiteGauge,
    torusFirstTreesBlackSiteGauge, torusFirstStepOrientationCharacter_norm, hgauge]

private theorem nativeSiteImage_norm_add_lifts
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (w b : HexCoord)
    (u v γ : rgPeriodLattice T.basis) :
    ‖physicalVacuumNativeSiteImage S O j w b (torusFirstStep_periodModeEquiv T (u - v + γ))‖ =
      ‖physicalVacuumNativeSiteImage S O j (w + u.val) (b + v.val) (torusFirstStep_periodModeEquiv T γ)‖ := by
  rw [nativeSiteImage_norm, nativeSiteImage_norm]
  have h (d : rgPeriodLattice T.basis) :
      (torusFirstStep_periodModeEquiv T d).val = torusFirstStepModeCoordinates d.val := rfl
  simp only [h, map_add, map_sub, AddSubgroup.coe_add, AddSubgroup.coe_sub]
  congr 2
  abel

/-- The mass of the marked images of an actual regular first-change
row is bounded by the weighted covariance mass. On a short lift the
marked image supplies the decay. On a long lift the whole word and
tree path supply the reserve via the path-charge lemma below. The
endpoint product, selected lines and mixed interpolation cofactor are
kept at their actual values, including at unary order.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_residualMass_of_weightedCovariance
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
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
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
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
      let factor := ‖physicalVacuumOrderSign (m+1) i * (∏ v, alloc v) *
          contractionCovarianceProduct lifted hist‖ *
        ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted d (Pi.single b 1)‖
      let row (γ : {γ : Γ // γ ≠ 0}) :=
        physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (.regular j a u (.inr (.inr ((b,d),γ))))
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
    let sign : ℂ := if j = 1 then 1 else -1
    let entry := physicalVacuumNativeSiteImage S O j (x (bs p)) (x (ws q))
      (torusFirstStep_periodModeEquiv T
        (u.val.1 (f.blackVertex p) - u.val.1 (f.whiteVertex q) + γ.val))
    let cofactor := shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist
      C lifted d (Pi.single b 1)
    let line (l : Fin tree.toList.length) :=
      lifted (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l)
    change ‖sign * ((physicalVacuumOrderSign (m+1) i * (∏ v, alloc v) *
      ∏ l, line l) * (entry * cofactor))‖ = _
    have hprod : (∏ l, line l) = contractionCovarianceProduct lifted hist :=
      (torusFirstStep_contractionCovarianceProduct_eq_selectedLines lifted hist).symm
    have hs : ‖sign‖ = 1 := by unfold sign; split <;> simp
    have he : ‖entry‖ = image (γmap γ) :=
      nativeSiteImage_norm_add_lifts S O j (x (bs p)) (x (ws q))
        (u.val.1 (f.blackVertex p)) (u.val.1 (f.whiteVertex q)) γ.val
    rw [hprod, norm_mul, hs, one_mul]
    change ‖(physicalVacuumOrderSign (m+1) i * (∏ v, alloc v) *
      contractionCovarianceProduct lifted hist) * (entry * cofactor)‖ =
      (‖physicalVacuumOrderSign (m+1) i * (∏ v, alloc v) * contractionCovarianceProduct lifted hist‖ *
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

/-- A long distance on a named regular lift spends the diameters of the
complete lifted words and the actual selected lines. The positions of
the two residual slots can be used directly on the left. This also
covers a unary row, where the path lies entirely in its one endpoint.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_regularLift_pathCharge
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) {s R : ℝ} (hs : 0 ≤ s) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let en := firstTreeBalancedRoleEnum role i.2.1.property
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word) en
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    let z (l : Fin (q+q+n)) := rgIntegerDisplacement (torusFirstStepModeCoordinates
      (x (en l) + (u.val.1 (f.owner l)).val))
    ∀ (l l' : Fin (q+q+n)), R ≤ dist (z l) (z l') →
      Real.sqrt (s * R) ≤
        (∑ v, Real.sqrt (s * Metric.diam (Set.range (fun b => z ((f.words v).get b))))) +
        ∑ b : Fin tree.toList.length, Real.sqrt (s * dist
          (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding hist b))))
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding hist b))))) := by
  intro i word slots role en f tree hist q n x z l l' hR
  let H : JetKernelOneStepWickHistories f.blackVertex f.whiteVertex :=
    ⟨i.2.2.1, i.2.2.2.1⟩
  exact jetBBF_metric_winding_charge f H (a.1 0) z s R hs l l' hR

/-- Regular endpoints and selected lines have already been matched on
the common lift. The corresponding first-change rows vanish at both
cutoffs, so the remaining regular mass uses the marked residual
entries. -/
theorem physicalVacuumFirstChange_regularEndpoint_line_eq_zero
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) :
    (∀ v : Fin (k+1), physicalVacuumFirstChangeRow D β ξ hT G cut S O r e
      (.regular j a u (.inl v)) = 0) ∧
    (∀ l : Fin a.outer.2.2.1.val.toList.length, physicalVacuumFirstChangeRow D β ξ hT G cut S O r e
      (.regular j a u (.inr (.inl l))) = 0) := by
  have zeroFactor {N : ℕ} (A : Fin N → ℂ) (i : Fin N) :
      outerFirstChangedFactor A A i = 0 := by
    unfold outerFirstChangedFactor
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  constructor <;> intro i <;>
    simp only [physicalVacuumFirstChangeRow, physicalVacuumRegularFirstChange, vacuumLiftedFirstChange,
      zeroFactor, mul_zero, zero_mul]

/-- A single exponential bound covers both branches of the marked
image mass. On the long branch the complete lifted endpoint words
and selected lines absorb the spatial reserve. On the short branch
the reserve comes from the marked image itself. -/
theorem physicalVacuumFirstChange_regularLift_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) {w B L : ℝ} (hw : 0 ≤ w) (hLB : Real.sqrt 2 * L ≤ B) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let en := firstTreeBalancedRoleEnum role i.2.1.property
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word) en
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    let z (l : Fin (q+q+n)) := rgIntegerDisplacement (torusFirstStepModeCoordinates
      (x (en l) + (u.val.1 (f.owner l)).val))
    let length :=
      (∑ v, Real.sqrt (Metric.diam (Set.range (fun b => z ((f.words v).get b))))) +
      ∑ b : Fin tree.toList.length, Real.sqrt (dist
        (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding hist b))))
        (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding hist b)))))
    ∀ (l l' : Fin (q+q+n)),
      (if momentumNorm (z l - z l') ≤ B then Real.exp (-w * Real.sqrt L) else 1) ≤
        Real.exp (-w * Real.sqrt L) * Real.exp (w * length) := by
  intro i word slots role en f tree hist q n x z length l l'
  by_cases hshort : momentumNorm (z l - z l') ≤ B
  · rw [ite_eq_left hshort]
    exact le_mul_of_one_le_right (Real.exp_nonneg _)
      (Real.one_le_exp (mul_nonneg hw (by dsimp only [length]; positivity)))
  · rw [ite_eq_right hshort, ← Real.exp_add]
    have hd : L ≤ dist (z l) (z l') := by
      rw [dist_eq_norm]
      apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp
      exact hLB.trans ((le_of_not_ge hshort).trans (momentumNorm_le_sqrt_two_mul_productNorm _))
    have hpath : Real.sqrt L ≤ length := by
      have hc := physicalVacuumFirstChange_regularLift_pathCharge D hT e a u
        (s := 1) (R := L) zero_le_one l l' hd
      simpa only [one_mul, length, i, word, slots, role, en, f, tree, hist, q, n, x, z] using hc
    apply Real.one_le_exp
    have h := mul_le_mul_of_nonneg_left hpath hw
    linarith only [h]

end TiltedIsing.Impl.RG.Packet3

