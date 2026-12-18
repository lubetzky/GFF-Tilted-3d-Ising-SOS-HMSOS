-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRootedStages
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeCodeEquiv

/-! # Restricted site-law equality on a common tiling patch

Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
* The observed sites lie in the half-radius window through `interfaceKernelLawRootedGood`.
* The inverse temperature is fixed before the window radius and period threshold.
  The lower bounds on both slopes give the embedded comparison charts.
* The margin fixes the finite tiling patch shared by the two realizations.
* The conclusion identifies the actual restricted site laws of the two realizations.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem groupDatum_eq_of_relative_fields
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (E : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (E' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (g : InterfaceGroupOf M) (g' : InterfaceGroupOf M') (x : ℤ × ℤ)
    (hc : planarComponent (diagonalLattice n a b) (interfaceGroupTriangles E g) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles E' g') (blackVertex x))
    (hfirst : (interfaceGroupDatum E g x).firstStageChanges =
      (interfaceGroupDatum E' g' x).firstStageChanges)
    (hsecond : (interfaceGroupDatum E g x).secondStageChanges =
      (interfaceGroupDatum E' g' x).secondStageChanges)
    (hthird : interfaceGroupThirdStageSet E g x = interfaceGroupThirdStageSet E' g' x)
    (hexcess : (interfaceGroupDatum E g x).excess = (interfaceGroupDatum E' g' x).excess) :
    interfaceGroupDatum E g x = interfaceGroupDatum E' g' x := by
  have hs : planarRelativeSites (diagonalLattice n a b) (interfaceGroupTriangles E g) x =
      planarRelativeSites (diagonalLattice n' a' b') (interfaceGroupTriangles E' g') x := by
    ext z
    simp only [planarRelativeSites, Set.mem_ofPred_eq, hc]
  have hpattern : (interfaceGroupDatum E g x).pattern = (interfaceGroupDatum E' g' x).pattern := by
    simp only [interfaceGroupDatum, planarRelativePattern, hs]
  have hcolumns : (interfaceGroupDatum E g x).thirdStageColumns =
      (interfaceGroupDatum E' g' x).thirdStageColumns := by
    simp only [interfaceGroupDatum, hthird]
  apply InterfaceJointLimitGroup.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr
  exact ⟨hpattern, hfirst, hsecond, hcolumns, hexcess⟩

/-- In the large-period regime, the finite patch determines the physical
restricted site law. -/
theorem interfaceKernelLawRealizationLaw_eq_of_margin {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (_hc : 0 < c) (_hc1 : c ≤ 1) (r : ℕ),
      ∃ (n₀ m : ℕ), ∀ {margin : ℕ} {A : Finset (ℤ × ℤ)}
        {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
        (q q' : InterfaceKernelLawRealization U β margin A r b),
      n₀ ≤ (q.n : ℕ) → n₀ ≤ (q'.n : ℕ) →
      c * (q.n : ℝ) ≤ q.a → c * (q.n : ℝ) ≤ q.c →
      c * (q'.n : ℝ) ≤ q'.a → c * (q'.n : ℝ) ≤ q'.c →
      m ≤ margin → interfaceKernelLawRootedGood A r →
      interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q' := by
  obtain ⟨β₀, compare⟩ := interfaceKernelLaw_supported_groups_stageRecords_excess_of_margin U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, m, hmatch⟩ := compare β hβ c hc hc1 r
  refine ⟨n₀, m, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' hm hA
  obtain ⟨S, root, ch, ch', hcodeLaw, hloc, hloc', _, hgroups⟩ :=
    hmatch q q' hq hq' ha hb ha' hb' hm hA
  apply interfaceKernelLawRealizationLaw_eq_of_localized_group_codes q q' ch ch' _ _
    hcodeLaw hloc hloc'
  intro G hG G' hG' g hg g' hg' hcode x hx
  obtain ⟨H, hH, K, hK⟩ := hgroups G hG
  let k := K ⟨g, hg⟩
  obtain ⟨hmatched, hfields⟩ := hK ⟨g, hg⟩
  have hsame := interfaceKernelLawGroupCode_image_eq_of_observation_eq ch ch' _ _ {g} {k.1} hmatched
  simp only [Finset.image_singleton, Finset.singleton_inj] at hsame
  have hlocal : ∀ j ∈ H ∪ G', ∀ d ∈ j, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch' := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hloc' H hH j hj
    · exact hloc' G' hG' j hj
  have hk : k.1 = g' := interfaceKernelLawGroupCode_injOn_of_localized ch' _ (H ∪ G') hlocal
    (Finset.mem_union_left _ k.2) (Finset.mem_union_right _ hg') (hsame.symm.trans hcode)
  obtain ⟨hcomp, hfirst, hsecond, hthird, hexcess⟩ := hfields x hx
  change _ = planarComponent _ (interfaceGroupTriangles _ k.1) _ at hcomp
  refine ⟨hcomp.trans (congrArg (fun j => planarComponent (diagonalLattice q'.n q'.a q'.c)
      (interfaceGroupTriangles (interfaceWitnessEnlargement U β q'.M) j) (blackVertex x)) hk), ?_⟩
  have hd := groupDatum_eq_of_relative_fields _ _ g k.1 x hcomp hfirst hsecond hthird hexcess
  exact hd.trans (congrArg (fun j => interfaceGroupDatum (interfaceWitnessEnlargement U β q'.M) j x) hk)

end
end TiltedIsing.Impl.Interface
