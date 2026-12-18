-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
public import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
public import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
public import TiltedIsing.Impl.Reference.GMT17PrintedTopJetTerms
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import all TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
import Mathlib.Tactic

/-! # The two ordered conserving germs and the signed first-step certificate -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter Topology
open scoped BigOperators

private theorem rootedDiagonal_mem_range (w : RootedTopWord 0) :
    w ∈ Set.range (kineticRootedWord 0) ↔ (fun i => (w.val i).2) = (fun _ => 0) := by
  constructor
  · rintro ⟨r, rfl⟩
    funext i
    fin_cases i <;> rfl
  · intro hc
    refine ⟨-(w.val 1).1, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · exact Prod.ext w.property.symm (congrFun hc 0).symm
    · exact Prod.ext (neg_neg _) (congrFun hc 1).symm

private theorem topNativeOrderedDensity_diagonal (K : PlaneKernel) (p : FreeMomenta 1) :
    topNativeOrderedDensity K (d := 0) (fun _ => 0) (conservingMomenta p) =
      latticeOrderedDiagonal K p := by
  classical
  let f (w : RootedTopWord 0) := topProbeWeight (d := 0) (fun _ => 0) (conservingMomenta p) w *
    (∏ j, fermiPhase (w.val j).2 (w.val j).1) * K 0 w.val
  have hs : Function.support f ⊆ Set.range (kineticRootedWord 0) := by
    intro w h
    rw [rootedDiagonal_mem_range]
    by_contra hn
    apply h
    simp [f, topProbeWeight, hn]
  have he : (∑' w, f w) = ∑' r, f (kineticRootedWord 0 r) := by
    rw [← tsum_subtype_eq_of_support_subset hs]
    exact ((Equiv.ofInjective _ (kineticRootedWord_injective 0)).tsum_eq
      (fun w => f w.val)).symm
  unfold topNativeOrderedDensity latticeOrderedDiagonal
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat]
  change (2 : ℂ) * (∑' w, f w) = _
  rw [he]
  apply congrArg ((2 : ℂ) * ·)
  refine tsum_congr fun r => ?_
  have hc : (fun i => (((kineticRootedWord 0 r).val i).2)) = fun _ => 0 :=
    (rootedDiagonal_mem_range _).mp ⟨r, rfl⟩
  simp only [f, topProbeWeight, hc, ite_true]
  change (∏ i : Fin 2, positionCharacter (-conservingMomenta p i) ((kineticRootedWord 0 r).val i).1) *
    (∏ i : Fin 2, fermiPhase ((kineticRootedWord 0 r).val i).2 ((kineticRootedWord 0 r).val i).1) *
      K 0 (kineticRootedWord 0 r).val = _
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  change positionCharacter (-conservingMomenta p 0) 0 *
      positionCharacter (-p 0) (-r) * (fermiPhase 0 0 * fermiPhase 0 (-r)) * K 0 _ = _
  have hchar : positionCharacter (-p 0) (-r) = positionCharacter (p 0) r := by
    simp [positionCharacter]
  have hphase : fermiPhase 0 (-r) = fermiPhase 0 r := by
    simp [fermiPhase, fermiPoint, positionCharacter]
  rw [hchar, hphase]
  simp [planeRootedQuadratic, kineticRootedWord, fermiPhase, positionCharacter, mul_assoc]

private theorem rootedQuartic_mem_range (w : RootedTopWord 1) :
    w ∈ Set.range (quarticRootedWord 1) ↔ (fun i => (w.val i).2) = id := by
  constructor
  · rintro ⟨r, rfl⟩
    rfl
  · intro hc
    refine ⟨((w.val 1).1, (w.val 2).1, (w.val 3).1), Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · exact Prod.ext w.property.symm (congrFun hc 0).symm
    · exact Prod.ext rfl (congrFun hc 1).symm
    · exact Prod.ext rfl (congrFun hc 2).symm
    · exact Prod.ext rfl (congrFun hc 3).symm

private def quarticPositionsEquiv : Position × Position × Position ≃
    {x : Fin 4 → Position // x 0 = 0} where
  toFun x := ⟨![0, x.1, x.2.1, x.2.2], rfl⟩
  invFun x := (x.val 1, x.val 2, x.val 3)
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun i => by fin_cases i <;> first | rfl | exact x.property.symm)

private def quarticRepin (σ : Equiv.Perm (Fin 4)) :
    Equiv.Perm {x : Fin 4 → Position // x 0 = 0} where
  toFun x := ⟨fun i => x.val (σ.symm i) - x.val (σ.symm 0), sub_self _⟩
  invFun x := ⟨fun i => x.val (σ i) - x.val (σ 0), sub_self _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp only
    simp only [Equiv.symm_apply_apply, x.property, zero_sub]
    abel
  right_inv x := by
    apply Subtype.ext
    funext i
    dsimp only
    simp only [Equiv.apply_symm_apply, x.property, zero_sub]
    abel

private theorem quarticConserving_phase (p : FreeMomenta 3) (x : Position) :
    (∏ i : Fin 4, fermiPhase i x * positionCharacter (-conservingMomenta p i) x) = 1 := by
  simp only [fermiPhase, ← positionCharacter_add_momentum, ← sub_eq_add_neg]
  rw [← positionCharacter_sum_momenta, Finset.sum_sub_distrib, sum_fermiPoint_quartic]
  have hz : ∑ i, conservingMomenta p i = 0 := by
    rw [Fin.sum_univ_succ]
    change -(∑ i, p i) + ∑ i, p i = 0
    exact neg_add_cancel _
  rw [hz, sub_zero]
  exact positionCharacter_reciprocal (1, 1) x

private noncomputable def quarticOrderedTerm (K : PlaneKernel) (p : FreeMomenta 3)
    (x : Position × Position × Position) : ℂ :=
  let w := localizedQuarticWord x.1 x.2.1 x.2.2 1
  K 1 w * ∏ i, fermiPhase (w i).2 (w i).1 * positionCharacter (-conservingMomenta p i) (w i).1

private theorem topNativeOrderedDensity_quartic_ordered (K : PlaneKernel) (p : FreeMomenta 3) :
    topNativeOrderedDensity K (d := 1) id (conservingMomenta p) =
      24 * ∑' x, quarticOrderedTerm K p x := by
  classical
  let f (w : RootedTopWord 1) := topProbeWeight (d := 1) id (conservingMomenta p) w *
    (∏ j, fermiPhase (w.val j).2 (w.val j).1) * K 1 w.val
  have hs : Function.support f ⊆ Set.range (quarticRootedWord 1) := by
    intro w h
    rw [rootedQuartic_mem_range]
    by_contra hn
    apply h
    simp [f, topProbeWeight, hn]
  have he : (∑' w, f w) = ∑' x, f (quarticRootedWord 1 x) := by
    rw [← tsum_subtype_eq_of_support_subset hs]
    exact ((Equiv.ofInjective _ (quarticRootedWord_injective 1)).tsum_eq
      (fun w => f w.val)).symm
  unfold topNativeOrderedDensity
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat]
  change (24 : ℂ) * (∑' w, f w) = _
  rw [he]
  apply congrArg ((24 : ℂ) * ·)
  refine tsum_congr fun x => ?_
  have hc : (fun i => (((quarticRootedWord 1 x).val i).2)) = id := rfl
  simp only [f, topProbeWeight, hc, ite_true, quarticOrderedTerm, Finset.prod_mul_distrib,
    quarticRootedWord]
  ac_rfl

private theorem quartic_permutation_eq_repinned (K : PlaneKernel)
    (hA : PlaneAlternating K) (hT : PlaneTranslationInvariant K) (p : FreeMomenta 3)
    (x : Position × Position × Position) (σ : Equiv.Perm (Fin 4)) :
    let w := localizedQuarticWord x.1 x.2.1 x.2.2 σ
    let y := quarticPositionsEquiv.symm (quarticRepin σ (quarticPositionsEquiv x))
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * K 1 w *
      (∏ i, fermiPhase (w i).2 (w i).1 *
        positionCharacter (-(conservingMomenta p (σ i))) (w i).1) =
      quarticOrderedTerm K p y := by
  classical
  intro w y
  let v := w ∘ σ.symm
  let t := -(v 0).1
  let w' := localizedQuarticWord y.1 y.2.1 y.2.2 1
  have hw' : w' = fun i => ((v i).1 + t, (v i).2) := by
    funext i
    have hpos := congrArg (fun r : {x : Fin 4 → Position // x 0 = 0} => r.val i)
      (quarticPositionsEquiv.apply_symm_apply (quarticRepin σ (quarticPositionsEquiv x)))
    apply Prod.ext
    · exact hpos.trans (sub_eq_add_neg _ _)
    · exact (σ.apply_symm_apply i).symm
  have hs : K 1 w' = ((Equiv.Perm.sign σ : ℤ) : ℂ) * K 1 w := by
    rw [hw', hT, show v = w ∘ σ.symm from rfl, hA, Equiv.Perm.sign_symm]
  let g (i : Fin 4) := fermiPhase i (v i).1 * positionCharacter (-conservingMomenta p i) (v i).1
  have hg :
      (∏ i, fermiPhase (w i).2 (w i).1 *
        positionCharacter (-conservingMomenta p (σ i)) (w i).1) = ∏ i, g i := by
    refine (Fintype.prod_equiv σ.symm g _ fun i => ?_).symm
    simp [g, v, w, localizedQuarticWord]
  have hp :
      (∏ i, fermiPhase (w' i).2 (w' i).1 *
        positionCharacter (-conservingMomenta p i) (w' i).1) = ∏ i, g i := by
    rw [hw']
    have hprod (i : Fin 4) : (v i).2 = i := σ.apply_symm_apply i
    simp only [hprod, fermiPhase_add, positionCharacter_add]
    have he (i : Fin 4) :
        (fermiPhase i (v i).1 * fermiPhase i t) *
          (positionCharacter (-conservingMomenta p i) (v i).1 *
            positionCharacter (-conservingMomenta p i) t) =
          g i * (fermiPhase i t * positionCharacter (-conservingMomenta p i) t) := by
      dsimp only [g]
      ring
    simp_rw [he]
    rw [Finset.prod_mul_distrib, quarticConserving_phase, mul_one]
  change _ = K 1 w' * _
  rw [hs, hg, hp]

private theorem topNativeOrderedDensity_quartic (K : PlaneKernel)
    (hA : PlaneAlternating K) (hT : PlaneTranslationInvariant K)
    (h : Summable (fun w : RootedTopWord 1 => rootedTopWeight w * K 1 w.val))
    (p : FreeMomenta 3) :
    topNativeOrderedDensity K (d := 1) id (conservingMomenta p) = latticeOrderedQuartic K p := by
  classical
  let T (σ : Equiv.Perm (Fin 4)) :=
    quarticPositionsEquiv.trans ((quarticRepin σ).trans quarticPositionsEquiv.symm)
  have hs : Summable (quarticOrderedTerm K p) := by
    refine (h.norm.comp_injective (quarticRootedWord_injective 1)).of_norm_bounded fun x => ?_
    simp only [quarticOrderedTerm, norm_mul, norm_prod, norm_fermiPhase_eq_one,
      norm_positionCharacter, mul_one, Finset.prod_const_one, Function.comp_apply, norm_rootedTopWeight]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  rw [topNativeOrderedDensity_quartic_ordered]
  unfold latticeOrderedQuartic
  simp_rw [quartic_permutation_eq_repinned K hA hT p]
  have hp (σ : Equiv.Perm (Fin 4)) :
      Summable (fun x => quarticOrderedTerm K p (quarticPositionsEquiv.symm
        (quarticRepin σ (quarticPositionsEquiv x)))) := hs.comp_injective (T σ).injective
  rw [Summable.tsum_finsetSum (fun σ _ => hp σ)]
  have ht (σ : Equiv.Perm (Fin 4)) :
      (∑' x, quarticOrderedTerm K p (quarticPositionsEquiv.symm (quarticRepin σ
        (quarticPositionsEquiv x)))) = ∑' x, quarticOrderedTerm K p x :=
    (T σ).tsum_eq _
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- The fast part of the first printed step has the two native
conserving germs of (6.17), p. 49, and (6.33), p. 51, on one bare
activity interval. The readout uses the first spatial moment. -/
theorem printed_top_conserving_germs :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ {w : ℝ} {U : Action 1},
      Step a 0 (fun _ => (w, 0)) U →
      let K := planeFastContribution 0 (planeBare a)
      let F : Action 1 := fun d q => U d q - torusPairing q (bareSymbol a d q.color)
      HasConservingGerm (F 1) id (latticeOrderedQuartic K) ∧
      HasConservingGerm (F 0) (fun _ => 0) (latticeOrderedDiagonal K) := by
  obtain ⟨r, hr, h⟩ := rootedTopWick_norm_summable
  refine ⟨r, hr, fun a ha w U hStep => ?_⟩
  have hQuartic := h a ha 1 le_rfl
  have hKinetic := h a ha 0 (by omega)
  have hWeight := rootedTopFastKernel_weighted_summable_of_datum hQuartic
  refine ⟨?_, ?_⟩
  · exact (hStep.topFast_conservingGerm_of_rootedMass hQuartic sum_fermiPoint_quartic).congr
      (Eventually.of_forall fun p => topNativeOrderedDensity_quartic _
        (planeFastContribution_top_alternating a) (planeFastContribution_top_translationInvariant a)
        hWeight p)
  · exact (hStep.topFast_conservingGerm_of_rootedMass hKinetic sum_fermiPoint_diagonal).congr
      (Eventually.of_forall fun p => topNativeOrderedDensity_diagonal _ p)

/-- The actual first step gives both signed native jets by evaluating
the quartic conserving value and the horizontal kinetic derivative
in (6.17), (6.21), and (6.33), pp. 49–51. -/
theorem printed_top_jets :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ {w : ℝ} {U : Action 1} {ell z : ℝ},
      Step a 0 (fun _ => (w, 0)) U → Jets 1 U ell z →
      (ell : ℂ) = (bareCoordinate a : ℂ) + planeEll (planeFastContribution 0 (planeBare a)) ∧
      (z : ℂ) = planeRatio (planeFastContribution 0 (planeBare a)) := by
  obtain ⟨r₁, hr₁, h₁⟩ := printed_top_conserving_germs
  obtain ⟨r₂, hr₂, h₂⟩ := printed_top_jets_of_fast_conservingGerms
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a ha w U ell z hStep hJets
  obtain ⟨hQuartic, hKinetic⟩ := h₁ a (ha.trans (min_le_left _ _)) hStep
  exact h₂ a (ha.trans (min_le_right _ _)) hStep hJets hQuartic hKinetic

/-- A nonzero sufficiently small bare plaquette coupling has a
nonconstant first normalized quartic in every printed trajectory.
Only its first step and its outgoing square divisor enter the proof. -/
theorem first_ne_initial :
    ∃ r > 0, ∀ a : ℝ, 0 < |a| → |a| < r → ∀ w,
      HasPrintedTrajectory a w → w 1 ≠ w 0 := by
  obtain ⟨R, hR, hjets⟩ := printed_top_jets
  obtain ⟨r, hr, hcert⟩ := first_ne_initial_of_printed_top_jets
  have hc : Continuous (fun a : ℝ => |bareCoordinate a|) := by
    unfold bareCoordinate
    fun_prop
  have hb : ∀ᶠ a : ℝ in 𝓝 0, |bareCoordinate a| < R := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa [bareCoordinate] using hR
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨min r δ, lt_min hr hδ, fun a ha har w hw => ?_⟩
  have hsmall : |bareCoordinate a| ≤ R :=
    (hball (by simpa [Metric.mem_ball, Real.dist_eq] using har.trans_le (min_le_right r δ))).le
  exact hcert a ha (har.trans_le (min_le_left r δ)) w hw
    (fun _ _ _ hStep hJets => hjets a hsmall hStep hJets)

end TiltedIsing.Impl.Reference.GMT17Printed
