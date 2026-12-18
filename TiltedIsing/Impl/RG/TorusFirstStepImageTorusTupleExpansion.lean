-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseMatch
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
public import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction
public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Tactic

/-! # The torus tuple coefficient of a regular tuple, expanded (item (e3), torus side)

For the comparison of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) the source-free
torus tuple coefficient of a tuple of projected planar patterns is expanded in the same
index as the planar fibre:

* `torusFirstStep_tupleCoefficient_eq_sum_labelSets`: each projected pattern carries the
  torus coefficient `(-1)^{|Q|} Σ_b coef_y(Q, b)` (`torusFirstStepImageTorusBase_projected`,
  the thin/fat split of the source); by multilinearity of the cumulant the tuple
  coefficient, times its cumulant factorial, is the sum over the label sets `S` (the
  inputs with the label `true`) of the cumulant coordinates with the coefficients
  `(-1)^{|Q_v|} coef_y(Q_v, v ∈ S)`. Each of these is a canonical tuple, to which
  `torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum_canonicalPhase` applies.
* `torusFirstStep_siteCumulantCoord_labelSplit`: the multilinear step, in generic form.
* `torusFirstStepBBFCoordinatePermSum` and `torusFirstStepBBFCoordinateSum_eq_permSum`: on
  the support `image v` of distinct generators `v`, the BBF coordinate sum over balanced
  choices, trees, compatible histories and label assignments is the same sum with the
  label assignments replaced by the bijections `σ` of the external slots with the
  generators (`sum_labels_eq_sum_perm`). On the torus side `v` is the row generators; on
  the planar side the window labels of the lifted legs; both sums are then indexed by
  the same `σ`.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The BBF coordinate sum with the label assignments replaced by the bijections of the
external slots with the distinct generators `v` of the support. -/
@[expose] noncomputable def torusFirstStepBBFCoordinatePermSum
    {V : Type*} [Fintype V] [LinearOrder V] {N m d M : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin M → Fin (2 * d)) : ℂ :=
  ∑ P : {P : Finset (Fin N) //
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack},
    let role := firstTreeChoiceRole colour P.1
    let h := P.2
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)
    let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role h) (w ∘ firstTreeRoleWhiteSlot role h)
    let external := e ∘ firstTreeRoleExternalSlot role h
    ∑ S ∈ wickSpanningTrees (V := V),
      ∑ k ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
        ∑ σ : Fin (firstTreeRoleCount role .external) ≃ Fin M,
          torusFirstStepBBFCoordinateSummand f C' external (Finset.univ.image v) S k (v ∘ σ)

/-- **Label assignments reduce to bijections in the whole BBF sum.** On the support of
distinct generators `v`, the BBF coordinate sum is its permutation form. -/
theorem torusFirstStepBBFCoordinateSum_eq_permSum
    {V : Type*} [Fintype V] [LinearOrder V] {N m d M : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin M → Fin (2 * d)) (hv : Function.Injective v) :
    torusFirstStepBBFCoordinateSum C a colour b w e (Finset.univ.image v) =
      torusFirstStepBBFCoordinatePermSum C a colour b w e v := by
  unfold torusFirstStepBBFCoordinateSum torusFirstStepBBFCoordinatePermSum
  refine Finset.sum_congr rfl fun P _ => ?_
  dsimp only
  refine Finset.sum_congr rfl fun S _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  exact sum_labels_eq_sum_perm v hv _ fun label hc =>
    torusFirstStepBBFCoordinateSummand_eq_zero_of_coord _ _ _ _ _ _ _ hc

/-- **The thin/fat label split of a cumulant coordinate.** If the coefficient of every
site input is `(-1)^{k_v} Σ_b c_v(b)`, the cumulant coordinate is the sum over the label
sets `S` of the coordinates with the coefficients `(-1)^{k_v} c_v(v ∈ S)`. -/
theorem torusFirstStep_siteCumulantCoord_labelSplit {T : RGTorusShape} {V : Type*}
    [Fintype V] [LinearOrder V] {d : ℕ}
    (G : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P' : V → RGTorusPattern T) (k : V → ℕ) (c : V → Bool → ℂ) (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant G
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P' v)
          ((-1 : ℂ) ^ k v * ∑ b, c v b))) =
      ∑ S : Finset V, (monomialBasis d).coord U (gaussianCovarianceJointCumulant G
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P' v)
          ((-1 : ℂ) ^ k v * c v (decide (v ∈ S))))) := by
  have h1 : ∀ v, torusFirstTreesPhysicalSiteInput D y rB rW out (P' v)
      ((-1 : ℂ) ^ k v * ∑ b, c v b) =
      ((-1 : ℂ) ^ k v * c v true + (-1 : ℂ) ^ k v * c v false) •
        torusFirstTreesPhysicalSiteInput D y rB rW out (P' v) 1 := by
    intro v
    simp only [torusFirstTreesPhysicalSiteInput, Fintype.sum_bool, smul_smul, mul_one, mul_add]
  simp only [h1]
  rw [torusFirstStep_cumulantCoordinate_eq_sum_scalarSplit]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : ∀ v, (S.piecewise (fun v => (-1 : ℂ) ^ k v * c v true)
      (fun v => (-1 : ℂ) ^ k v * c v false) v) •
        torusFirstTreesPhysicalSiteInput D y rB rW out (P' v) 1 =
      torusFirstTreesPhysicalSiteInput D y rB rW out (P' v)
        ((-1 : ℂ) ^ k v * c v (decide (v ∈ S))) := by
    intro v
    by_cases hv : v ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hv, torusFirstTreesPhysicalSiteInput,
        smul_smul, mul_one, hv, decide_true]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hv, torusFirstTreesPhysicalSiteInput,
        smul_smul, mul_one, hv, decide_false]
  simp only [h2]

/-- **The torus tuple coefficient over label sets.** For a tuple of projections of planar
patterns `Q_v` (embedded chart `hchart` and support `hi`, projected size below `c_* n`),
the source-free torus tuple coefficient times its cumulant factorial is the sum over the
label sets `S ⊆ Fin (r + 1)` of the cumulant coordinates of the physical site inputs with
the canonical coefficients `(-1)^{|Q_v|} coef_y(Q_v, v ∈ S)`. -/
theorem torusFirstStep_tupleCoefficient_eq_sum_labelSets
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (P v) : Set HexVertex))
    (hsmall : ∀ v, (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T (P v) (hi v)) : ℝ) <
      F.cstar * (T.scale : ℝ))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    torusFirstStepImageTupleCoefficient F β ξ hT D y
        ⟨r, fun v => Sum.inl (torusFirstTrees_projectPlanarPattern T (P v) (hi v))⟩ U *
        ((r + 1).factorial : ℂ) =
      ∑ S : Finset (Fin (r + 1)), (monomialBasis (torusFirstStepSiteCount T)).coord U
        (gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
          (fun v => torusFirstTreesPhysicalSiteInput D y (1 / Real.sqrt D.cutoff.d.1)
            (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
            (torusFirstTrees_projectPlanarPattern T (P v) (hi v))
            ((-1 : ℂ) ^ rgPlanarPatternSize (P v) *
              firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (P v, decide (v ∈ S))))) := by
  have hfac : ((r + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hb (v : Fin (r + 1)) := torusFirstStepImageTorusBase_projected F T hT hβ hξ Q
    D.cutoff.weights y (P v) (hchart v) (hi v) (hsmall v)
  dsimp only at hb
  unfold torusFirstStepImageTupleCoefficient torusFirstTreesActualSiteTupleCoefficient
  rw [div_mul_cancel₀ _ hfac]
  dsimp only
  simp only [hb, torusFirstTreesInputPattern]
  exact torusFirstStep_siteCumulantCoord_labelSplit _ D y _ _ _ _ _
    (fun v b => firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (P v, b)) U

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStepBBFCoordinatePermSum` (definition) — the BBF coordinate sum over
  balanced choices, spanning trees, compatible histories and bijections
  `σ : Fin t ≃ Fin M` of the external slots with the generators `v`, each summand taken
  at the labels `v ∘ σ` on the support `image v`.
* `torusFirstStepBBFCoordinateSum_eq_permSum` — for injective `v`:
  `torusFirstStepBBFCoordinateSum C a colour b w e (image v) =
   torusFirstStepBBFCoordinatePermSum C a colour b w e v`. No other premise.
* `torusFirstStep_siteCumulantCoord_labelSplit` — generic multilinearity: if every site
  input has coefficient `(-1)^{k_v} Σ_b c_v(b)`, the cumulant coordinate is
  `Σ_{S ⊆ V}` of the coordinates with coefficients `(-1)^{k_v} c_v(v ∈ S)`. No premises.
* `torusFirstStep_tupleCoefficient_eq_sum_labelSets` — for planar patterns `Q_v` with
  embedded chart and support and projected size `< c_* n` (the premises of
  `torusFirstStepImageTorusBase_projected`):
  `coefT(⟨r, Sum.inl ∘ proj Q⟩, U) · (r+1)! = Σ_{S ⊆ Fin (r+1)} coord_U(cumulant(G,
   v ↦ siteInput(proj Q_v, (-1)^{|Q_v|} coef_y(Q_v, v ∈ S))))`, with the normalisation
  `rB = 1/√d`, `rW = √d` and outputs `torusFirstStepImageSiteEquiv T` of the tuple
  coefficient. No constants.
-/
