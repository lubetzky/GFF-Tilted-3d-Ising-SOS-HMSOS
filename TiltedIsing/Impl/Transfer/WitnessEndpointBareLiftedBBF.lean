-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareGroupedBBF
import TiltedIsing.Impl.RG.ReferenceUVFormalVacuumCancellation
import Mathlib.Tactic

/-! # Anchored marked rows in the compensated bare-shell BBF derivative -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem witnessBareSiteCoefficient_empty {T : RGTorusShape} {k : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (hY : SpatialKernelColourBalanced out Y) :
    (∑ v : WitnessBareSiteWords k, if witnessBareSiteWord out v = [] then
      witnessBareSiteCoefficient y rB rW out Y v else 0) = (monomialBasis k).coord ∅ Y := by
  have hEven := witnessEndpoint_even_of_colourBalanced out Y hY
  rw [Fintype.sum_sigma, Finset.sum_eq_single (∅ : Finset (Fin (2 * k)))]
  · let v₀ : Fin (∅ : Finset (Fin (2 * k))).card → Fin 2 := fun i => Fin.elim0 i
    rw [Finset.sum_eq_single v₀]
    · have hw : witnessBareSiteWord out ⟨∅, v₀⟩ = [] := by simp [witnessBareSiteWord]
      rw [ite_eq_left hw]
      unfold witnessBareSiteCoefficient
      dsimp only
      rw [Finset.prod_eq_one, mul_one]
      intro i _
      exact Fin.elim0 i
    · intro v _ hne
      exact (hne (funext fun i => Fin.elim0 i)).elim
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro U _ hU
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : Even U.card
    · unfold witnessBareSiteWord
      rw [ite_eq_left h, ite_eq_right]
      intro he
      have hz : U.card = 0 := by
        simpa only [List.length_ofFn, List.length_nil] using congrArg List.length he
      exact hU (Finset.card_eq_zero.mp hz)
    · have hcoeff : witnessBareSiteCoefficient y rB rW out Y ⟨U, v⟩ = 0 := by
        unfold witnessBareSiteCoefficient
        dsimp only
        rw [Module.Basis.coord_apply, hEven U h, zero_mul]
      simp [hcoeff]
  · simp

/-- A scalar input has zero connected BBF polynomial in orders with
at least two vertices. -/
theorem bareBBFWordPolynomial_eq_zero_of_empty
    {L : Type*} {r m d : ℕ} (hr : 0 < r) (C : Matrix (Fin m) (Fin m) ℂ)
    (words : Fin (r + 1) → List L) (heven : ∀ i, Even (words i).length)
    (black : L → Bool) (idx : L → Fin m) (field : L → GeneratorSpace d)
    (i : Fin (r + 1)) (hi : words i = []) :
    let lab := firstTreeInputSlotLabel words
    finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
      (idx ∘ lab) (idx ∘ lab) (field ∘ lab) = 0 := by
  intro lab
  rw [finiteVolumeBBFWordPolynomial_eq_cumulant C _ (firstTreeInputWordFamily_even words heven)]
  let v (l : L) : GeneratorSpace m × GeneratorSpace d :=
    ((if black l then blackVector (idx l) else whiteVector (idx l)), field l)
  have hv : firstTreeOriginalFastVectors (black ∘ lab) (idx ∘ lab) (idx ∘ lab) +
      (fun j => (0, (field ∘ lab) j)) = v ∘ lab := by
    funext j
    simp [firstTreeOriginalFastVectors, v, Function.comp_def]
  rw [hv]
  let : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  refine referenceUV_gaussianCovarianceJointCumulant_eq_zero_of_scalar
    C _ (fun k => ?_) i j hj.symm 1 ?_
  · rw [GaussianOccurrenceFamily.insertion_eq, parityMap_ιMulti]
    rw [(firstTreeInputWordFamily_even words heven k).neg_one_pow, one_smul]
  · rw [firstTreeInputWordFamily_insertion, hi]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The marked root in the actual compensated bare-shell derivative
is the absolutely summable lift of the insertion. Its position and
degree weights are controlled by the insertion's original anchored norm.
The empty ordered word reads the insertion's scalar coefficient.
For nonlinear orders every vertex word can be taken nonempty,
as a scalar block cancels in the joint cumulant (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMatchedDispersion.bareMarkedLogOrder_hasDerivAt_liftedMarkedBBF_of_anchoredNorm
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ξ : Ξ) (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (c : ℝ) {n k d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k)
    (hY : SpatialKernelColourBalanced outQ Y) (r : ℕ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (x₀ : HexCoord)
    (hx₀ : (x₀ : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * k) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (outQ j).1)
    (α c₀ c₁ κ ℓ s : ℝ) (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ α) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let g := criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let a (i : FiniteVolumeBBFGrid Γ) := witnessMovingCompensatingJet
      (sourceFastSetup S.family S.member) (torusFirstStepActualModeMomentum y i.2⁻¹)
    let moment := firstSourceExternalMomentSeries
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
      (witnessSpatialInteraction D β ξ hT cut y c out)
    let U := firstSourceOrdinaryLogCoefficient moment
    (∀ B, Summable (fun j => ‖(monomialBasis n).coord B (U j)‖)) →
    let W := ∑' j, U j
    let W₀ := W - grassmannScalarPart n W • 1
    let V := ExteriorAlgebra.map
      (lastModeSpatialGridMap y (c / rW) (c * rW) out grid p) W₀ +
        bilinearForm d (Matrix.diagonal (a ∘ grid))
    let Qgrid := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW outQ grid p) Y
    let I := (WitnessBareSiteWords n ⊕ (FiniteVolumeBBFGrid Γ × Q[Γ] × Q[Γ])) ⊕
      WitnessBareSiteWords k
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim (Sum.elim (witnessBareSiteWord out) fun i =>
        [((jetBlackLabel i.1.1, JetMultiIndex.zero), i.2.1),
         ((jetWhiteLabel i.1.1, JetMultiIndex.zero), i.2.2)]) (witnessBareSiteWord outQ)
    let volume : ℂ := Fintype.card Q[Γ]
    let ordinary : I → ℂ := Sum.elim
      (Sum.elim (witnessBareSiteCoefficient y (c / rW) (c * rW) out W₀)
        (fun i => a i.1 / volume * ((i.1.2 i.2.1)⁻¹ * i.1.2 i.2.2))) (fun _ => 0)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let field (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let e := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    let idx := e.symm ∘ finiteVolumeBBFSiteLeg Γ
    let pairing := Matrix.of fun l m => finiteVolumeBBFGridPairing Γ τ g (e l) (e m)
    let K (words : Fin (r + 1) → List (JetLeg × Q[Γ])) :=
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial pairing (firstTreeInputWordFamily words)
        (black ∘ label) (idx ∘ label) (idx ∘ label) (field ∘ label)
    let X (l : Fin (2 * k)) := Fin (l.val + 1) → JetLeg × HexCoord
    let project (l : Fin (2 * k)) (v : X l) :=
      fun i => ((v i).1, ((v i).2 : Q[Γ]))
    let Wgt (pivot : (l : Fin (2 * k)) → Fin (l.val + 1)) (l : Fin (2 * k)) (v : X l) :=
      (s ^ 2)⁻¹ * (jetPositionWeight (κ + ℓ) s (fun i => (v i).2 - (v (pivot l)).2) *
        jetKernelOneStepLineWeight κ s (-torusFirstStepModeCoordinates x₀ - (v (pivot l)).2))
    ∃ row : (l : Fin (2 * k)) → X l → ℂ,
      let rootCoefficient (z : List (JetLeg × Q[Γ])) :=
        if h : 0 < z.length ∧ z.length ≤ 2 * k then
          let l : Fin (2 * k) := ⟨z.length - 1, by omega⟩
          ∑' v : {v : X l // List.ofFn (project l v) = z}, row l v.val
        else if z = [] then (monomialBasis k).coord ∅ Y else 0
      (∀ l, Even (l.val + 1) → ∀ z,
        Summable (fun v : {v : X l // project l v = z} => ‖row l v.val‖)) ∧
      (∀ pivot, (∀ l, Summable (fun v => Wgt pivot l v * ‖row l v‖)) ∧
        ‖(monomialBasis k).coord ∅ Y‖ + ∑ l : Fin (2 * k), (s ^ 2 * c₁ ^ (l.val + 1)) *
          (∑' v, Wgt pivot l v * ‖row l v‖) ≤ singleInsertionNorm outQ α c₀ x Y) ∧
      let shell (t : ℂ) := finiteVolumeBBFGridLogCoefficient
        (finiteVolumeBBFGridCovariance Γ τ grid g) LinearMap.id (V + t • Qgrid) (r + 1)
      let term (j : Fin (r + 1)) (u : Fin r → I) (z : List (JetLeg × Q[Γ])) :=
        (rootCoefficient z * ∏ i, ordinary (u i)) • K (j.insertNth z (word ∘ u))
      HasDerivAt shell
        (((r + 1).factorial : ℂ)⁻¹ • ∑ j, ∑ u, ∑ z ∈ Finset.univ.image (witnessBareSiteWord outQ),
          term j u z) 0 ∧
      (0 < r → HasDerivAt shell
        (((r + 1).factorial : ℂ)⁻¹ • ∑ j,
          ∑ u ∈ Finset.univ.filter (fun u => ∀ i, word (u i) ≠ []),
            ∑ z ∈ (Finset.univ.image (witnessBareSiteWord outQ)).erase [], term j u z) 0) := by
  intro Γ p τ g rB rW a moment U hsum W W₀ V Qgrid I word volume ordinary black field e idx pairing K
    X project Wgt
  obtain ⟨row, hrow, hmass⟩ :=
    witnessEndpoint_bareSignedRows_of_anchoredNorm y cut outQ grid p Y hY x x₀ hx₀ base hbase
      α c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha
  refine ⟨row, fun l h z => (hrow l h z).2, hmass, ?_⟩
  let rootCoefficient (z : List (JetLeg × Q[Γ])) :=
    if h : 0 < z.length ∧ z.length ≤ 2 * k then
      let l : Fin (2 * k) := ⟨z.length - 1, by omega⟩
      ∑' v : {v : X l // List.ofFn (project l v) = z}, row l v.val
    else if z = [] then (monomialBasis k).coord ∅ Y else 0
  have h := M.bareMarkedLogOrder_hasDerivAt_groupedMarkedBBF_of_summable S ξ hT cut c out outQ grid Y hY r hsum
  let shell (t : ℂ) := finiteVolumeBBFGridLogCoefficient
    (finiteVolumeBBFGridCovariance Γ τ grid g) LinearMap.id (V + t • Qgrid) (r + 1)
  let term (j : Fin (r + 1)) (u : Fin r → I) (z : List (JetLeg × Q[Γ])) :=
    (rootCoefficient z * ∏ i, ordinary (u i)) • K (j.insertNth z (word ∘ u))
  let supp := Finset.univ.image (witnessBareSiteWord outQ)
  have hfull : HasDerivAt shell
      (((r + 1).factorial : ℂ)⁻¹ • ∑ j, ∑ u, ∑ z ∈ supp, term j u z) 0 := by
    refine h.congr_deriv (congrArg (fun Z : Algebra d => (((r + 1).factorial : ℂ)⁻¹) • Z) ?_)
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro z hz
    change ((∑ v : WitnessBareSiteWords k, if witnessBareSiteWord outQ v = z then
        witnessBareSiteCoefficient y rB rW outQ Y v else 0) * _) • _ =
      (rootCoefficient z * _) • _
    refine congrArg (fun c : ℂ => (c * ∏ i, ordinary (u i)) •
      K (j.insertNth z (word ∘ u))) ?_
    by_cases he : z = []
    · subst z
      simpa [rootCoefficient] using witnessBareSiteCoefficient_empty y rB rW outQ Y hY
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hz
    have hm : Even z.length ∧ z.length ≤ 2 * k := by
      rw [← hv]
      unfold witnessBareSiteWord
      split_ifs with hv
      · refine ⟨by simpa only [List.length_ofFn] using hv, ?_⟩
        simpa only [List.length_ofFn, Fintype.card_fin] using v.1.card_le_univ
      · simp
    have hzpos : 0 < z.length := List.length_pos_iff.mpr he
    have hlen : 0 < z.length ∧ z.length ≤ 2 * k := ⟨hzpos, hm.2⟩
    let l : Fin (2 * k) := ⟨z.length - 1, by omega⟩
    have hl : l.val + 1 = z.length := by dsimp [l]; omega
    let w (i : Fin (l.val + 1)) := z.get (finCongr hl i)
    have hw : List.ofFn w = z := by
      apply List.ext_get
      · simp [hl]
      · intro i hi₁ hi₂
        rw [List.get_ofFn]
        rfl
    have hwEven : Even (l.val + 1) := hl.symm ▸ hm.1
    have hF : (∑ v : WitnessBareSiteWords k, if witnessBareSiteWord outQ v = z then
        witnessBareSiteCoefficient y rB rW outQ Y v else 0) =
        ∑' v : {v : X l // project l v = w}, row l v.val := by
      simpa only [hw] using (hrow l hwEven w).1.tsum_eq.symm
    rw [hF]
    unfold rootCoefficient
    rw [dite_eq_left hlen]
    let E : {v : X l // project l v = w} ≃ {v : X l // List.ofFn (project l v) = z} :=
      Equiv.subtypeEquivRight fun v => by rw [← hw, List.ofFn_inj]
    exact E.tsum_eq (fun v => row l v.val)
  refine ⟨hfull, ?_⟩
  intro hr
  have hBareEven {a : ℕ}
      (vertices : Fin (2 * a) → QuotientHexVertex (rgPeriodLattice T.basis))
      (v : WitnessBareSiteWords a) : Even (witnessBareSiteWord vertices v).length := by
    unfold witnessBareSiteWord
    split_ifs with he
    · simpa only [List.length_ofFn] using he
    · simp
  have hword (i : I) : Even (word i).length := by
    rcases i with (i | i) | i
    · exact hBareEven out i
    · exact (show Even 2 from ⟨1, rfl⟩)
    · exact hBareEven outQ i
  have hzero (j : Fin (r + 1)) (u : Fin r → I) (z : List (JetLeg × Q[Γ]))
      (hz : z ∈ supp) (i : Fin (r + 1))
      (hi : @Fin.insertNth r (fun _ => List (JetLeg × Q[Γ])) j z (word ∘ u) i = []) :
      term j u z = 0 := by
    let words : Fin (r + 1) → List (JetLeg × Q[Γ]) := j.insertNth z (word ∘ u)
    have hzEven : Even z.length := by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hz
      rw [← hv]
      exact hBareEven outQ v
    have hEven : ∀ l, Even (words l).length := by
      intro l
      refine j.succAboveCases (α := fun i => Even (words i).length) ?_ ?_ l
      · simpa only [words, Fin.insertNth_apply_same] using hzEven
      · intro i
        simpa only [words, Fin.insertNth_apply_succAbove, Function.comp_apply] using hword (u i)
    change (_ : ℂ) • K words = 0
    have hk : K words = 0 :=
      bareBBFWordPolynomial_eq_zero_of_empty hr pairing words hEven black idx field i hi
    rw [hk, smul_zero]
  refine hfull.congr_deriv (congrArg (fun X : Algebra d => (((r + 1).factorial : ℂ)⁻¹) • X) ?_)
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ u ∈ Finset.univ.filter (fun u => ∀ i, word (u i) ≠ []),
        ∑ z ∈ supp, term j u z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u _ hu
      have hnot : ¬ ∀ i, word (u i) ≠ [] := fun hh =>
        hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      apply Finset.sum_eq_zero
      intro z hz
      apply hzero j u z hz (j.succAbove i)
      rw [Fin.insertNth_apply_succAbove]
      exact not_not.mp hi
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      symm
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro z hz hmem
      have hnil : z = [] := by
        by_contra h
        exact hmem (Finset.mem_erase.mpr ⟨h, hz⟩)
      apply hzero j u z hz j
      rw [Fin.insertNth_apply_same]
      exact hnil

end TiltedIsing.Impl.Transfer
