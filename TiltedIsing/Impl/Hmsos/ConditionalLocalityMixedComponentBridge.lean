-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedCopyComponents
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedSupportBridge
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMixedRootGeometry
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityGoodCase
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityBadCase
public import TiltedIsing.Impl.RG.CanonicalPeriodicSupportGraph

/-! # Mixed marked-law exceptional components project to the source boundary component

The component construction retains both copy tags on full marked defects. This bridge forgets
the internal mark only after connectivity has been established, and recovers the source support
component joining a footprint over the window to one outside the truncation ball
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.RG.CanonicalPeriodicGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

noncomputable local instance mixedComponentSupportDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Every exceptional component of the actual complete/truncated marked pair projects to a
support-only boundary component meeting the window and leaving the ball. The first sample is
allowed every marked defect, while the second is restricted by the footprint cutoff
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosPeriodicMarkedExceptional_hasBoundaryComponent
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ (hmsosPeriodicMarkedDefectInsideBall φ o r))
    (hbad : gasSwitchExceptional
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) p) :
    ∃ (root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ //
        d ∈ hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val})
      (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
      (M : Finset (HmsosMarkedCopyVertex φ)),
      C = hmsosBoundaryComponent
        (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) root ∧
      (∀ d ∈ hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val,
        PeriodicSupportConnected d.2) ∧
      (∀ d ∈ C, ∃ v ∈ M, hmsosMarkedCopyVertexToSupport v = d) ∧
      (∀ v ∈ M, hmsosMarkedCopyVertexToSupport v ∈ C) ∧
      M ⊆ hmsosMarkedCopyPresent p.1.val.val p.2.val.val ∧
      PeriodicSupportConnected (hmsosBoundaryComponentUnionSupport C) ∧
      hmsosBoundaryComponentMeetsWindow φ C A ∧
        hmsosBoundaryComponentLeavesBall φ C o r := by
  classical
  let F : Finset (HmsosPeriodicMarkedDefect φ) := p.1.val.val
  let G : Finset (HmsosPeriodicMarkedDefect φ) := p.2.val.val
  let P := hmsosMarkedCopyPresent F G
  have hF : (F : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.1.val.property hd he hde
  have hG : (G : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.2.val.property hd he hde
  have hex := (hmsosMarkedCopyExceptional_iff_gasSwitchExceptional φ p
    (hmsosPeriodicMarkedDefectWindowTypes φ A)).mpr hbad
  rcases hex with ⟨v, hv, hvsel, hvnot⟩
  have hvnotM : ¬ hmsosPeriodicMarkedDefectInsideBall φ o r v.2 := by
    intro hvM
    apply hvnot
    exact ⟨Set.mem_univ _, hvM⟩
  rcases (Finset.mem_filter.mp hvsel).2 with ⟨u, hu, huA, hpath⟩
  let root : {w : HmsosMarkedCopyVertex φ // w ∈ P} := ⟨u, hu⟩
  let supportPresent := hmsosMarkedCopySupportPresent F G
  let supportRoot : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ supportPresent} :=
    ⟨hmsosMarkedCopyVertexToSupport u,
      hmsosMarkedCopySupportPresent_mem_of_mem F G hu⟩
  let C := hmsosBoundaryComponent supportPresent supportRoot
  have huComponent : u ∈ hmsosMarkedCopyComponent φ P root :=
    hmsosMarkedCopyComponent_root_mem φ P root
  have hvComponent : v ∈ hmsosMarkedCopyComponent φ P root := by
    simp only [hmsosMarkedCopyComponent, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach]
    exact ⟨⟨v, hv⟩, ⟨True.intro, hpath⟩, rfl⟩
  have huSupport : hmsosMarkedCopyVertexToSupport u ∈ C := by
    exact (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
      F G hF hG root hu).mp huComponent
  have hvSupport : hmsosMarkedCopyVertexToSupport v ∈ C := by
    exact (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
      F G hF hG root hv).mp hvComponent
  have hmeet : hmsosBoundaryComponentMeetsWindow φ C A := by
    rcases huA with ⟨t, ht, htA⟩
    refine ⟨hmsosMarkedCopyVertexToSupport u, huSupport, t, ?_, htA⟩
    simpa [hmsosMarkedCopyVertexToSupport] using ht
  have hleaves : hmsosBoundaryComponentLeavesBall φ C o r := by
    have hout : ∃ t ∈ periodicFootprintPattern φ v.2.support,
        t.1 ∉ hmsosReferenceBall o r ∨
          quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∉
            hmsosReferenceBall o r := by
      change ¬ hmsosFootprintContainedInBall φ v.2.support o r at hvnotM
      rw [hmsosFootprintContainedInBall] at hvnotM
      by_contra hn
      apply hvnotM
      intro t ht
      constructor
      · by_contra hnot
        exact hn ⟨t, ht, Or.inl hnot⟩
      · by_contra hnot
        exact hn ⟨t, ht, Or.inr hnot⟩
    rcases hout with ⟨t, ht, htout⟩
    refine ⟨hmsosMarkedCopyVertexToSupport v, hvSupport, t, ?_, htout⟩
    simpa [hmsosMarkedCopyVertexToSupport] using ht
  have hCsubset : C ⊆ supportPresent :=
    hmsosBoundaryComponent_subset_present supportPresent supportRoot
  let M := hmsosMarkedCopyComponent φ P root
  have hCM : ∀ d ∈ C, ∃ v ∈ M, hmsosMarkedCopyVertexToSupport v = d := by
    intro d hd
    have hdS : d ∈ supportPresent := hCsubset hd
    obtain ⟨v, hvP, hproj⟩ := hmsosMarkedCopySupportPresent_exists F G hdS
    have hvM : v ∈ M := by
      apply (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
        F G hF hG root hvP).mpr
      simpa [hproj] using hd
    exact ⟨v, hvM, hproj⟩
  have hMC : ∀ v ∈ M, hmsosMarkedCopyVertexToSupport v ∈ C := by
    intro v hvM
    exact (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
      F G hF hG root (hmsosMarkedCopyComponent_subset φ P root hvM)).mp hvM
  have hMsubset : M ⊆ P := hmsosMarkedCopyComponent_subset φ P root
  have hsupportPresent : ∀ d ∈ supportPresent, PeriodicSupportConnected d.2 := by
    intro d hd
    obtain ⟨v, hvP, hproj⟩ := hmsosMarkedCopySupportPresent_exists F G hd
    have hconn : PeriodicSupportConnected v.2.support :=
      (periodicSupportConnected_iff_quotientGraph v.2.support).2
        v.2.supportConnected.2
    have hsupp : v.2.support = d.2 := by
      have hs := congrArg Prod.snd hproj
      simpa [hmsosMarkedCopyVertexToSupport] using hs
    simpa [hsupp] using hconn
  have hCconn : PeriodicSupportConnected
      (hmsosBoundaryComponentUnionSupport C) := by
    simpa [C] using hmsosBoundaryComponentUnionSupport_connected
      supportPresent supportRoot hsupportPresent
  exact ⟨supportRoot, C, M, rfl, hsupportPresent, hCM, hMC, hMsubset,
    hCconn, hmeet, hleaves⟩

/-- The support union of a marked exceptional component contains a support square in the fixed
25-square block attached to a triangle of the window. This is the root needed for the mixed thin
support count (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosBoundaryComponentUnionSupport_meets_mixedRootSquares
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (hmeet : hmsosBoundaryComponentMeetsWindow φ C A) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∃ v ∈ hmsosBoundaryComponentUnionSupport C,
        v ∈ hmsosPeriodicMixedRootSquares φ x := by
  classical
  obtain ⟨d, hdC, t, ht, hendpoint⟩ := hmeet
  let x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
    if h : t.1 ∈ A then t.1 else quotientNeighbor _ t.1 t.2
  have hxA : x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    dsimp [x]
    split_ifs with h
    · exact h
    · rcases hendpoint with hleft | hright
      · exact (h hleft).elim
      · exact hright
  have hxFoot : x ∈ periodicPatternSupport n Θ₁ Θ₂
      (periodicFootprintPattern φ d.2) := by
    dsimp [x]
    split_ifs with h
    · exact Finset.mem_biUnion.mpr ⟨t, ht, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨t, ht, by simp [h]⟩
  obtain ⟨v, hvD, hvRoot⟩ :=
    hmsosPeriodicFootprintSupport_meets_rootSquares φ d.2 x hxFoot
  have hvUnion : v ∈ hmsosBoundaryComponentUnionSupport C := by
    simp only [hmsosBoundaryComponentUnionSupport, Finset.mem_biUnion]
    exact ⟨d, hdC, hvD⟩
  exact ⟨x, hxA, v, hvUnion, hvRoot⟩

/-- The supports in a copy-tagged marked component, grouped by copy, form a two-copy support
assignment. -/
noncomputable def hmsosMarkedComponentSupportAssignment {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (M : Finset (HmsosMarkedCopyVertex φ)) :
    Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂)) :=
  fun a => (M.filter fun v => v.1 = a).image fun v => v.2.support

theorem hmsosMarkedComponentSupportAssignment_mem_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (M : Finset (HmsosMarkedCopyVertex φ)) (a : Fin 2)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    D ∈ hmsosMarkedComponentSupportAssignment M a ↔
      ∃ v ∈ M, v.1 = a ∧ v.2.support = D := by
  simp [hmsosMarkedComponentSupportAssignment, Finset.mem_image,
    Finset.mem_filter, and_assoc]

/-- Forgetting the marks in a tagged component recovers the union support of its source support
component. -/
theorem hmsosMarkedComponentSupportAssignment_union
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (M : Finset (HmsosMarkedCopyVertex φ))
    (hCM : ∀ d ∈ C, ∃ v ∈ M, hmsosMarkedCopyVertexToSupport v = d)
    (hMC : ∀ v ∈ M, hmsosMarkedCopyVertexToSupport v ∈ C) :
    hmsosBoundaryComponentUnionSupport C =
      (hmsosMarkedComponentSupportAssignment M 0).biUnion id ∪
        (hmsosMarkedComponentSupportAssignment M 1).biUnion id := by
  classical
  apply Finset.ext
  intro v
  constructor
  · intro hv
    simp only [hmsosBoundaryComponentUnionSupport, Finset.mem_biUnion] at hv
    obtain ⟨d, hdC, hvD⟩ := hv
    obtain ⟨w, hwM, hproj⟩ := hCM d hdC
    have htag : w.1 = d.1 := congrArg Prod.fst hproj
    have hsupport : w.2.support = d.2 := congrArg Prod.snd hproj
    have hvW : v ∈ w.2.support := by simpa [hsupport] using hvD
    have hmem : w.2.support ∈ hmsosMarkedComponentSupportAssignment M w.1 :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M w.1 w.2.support).2
        ⟨w, hwM, rfl, rfl⟩
    have hsum : v ∈ (hmsosMarkedComponentSupportAssignment M w.1).biUnion id :=
      Finset.mem_biUnion.mpr ⟨w.2.support, hmem, hvW⟩
    have htagCases : w.1 = 0 ∨ w.1 = 1 := by
      rcases w with ⟨i, d⟩
      fin_cases i <;> simp
    rcases htagCases with hzero | hone
    · exact Finset.mem_union.mpr (Or.inl (by simpa [hzero] using hsum))
    · exact Finset.mem_union.mpr (Or.inr (by simpa [hone] using hsum))
  · intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨w, hwM, htag, hsupport⟩ :=
        (hmsosMarkedComponentSupportAssignment_mem_iff M 0 D).mp hD
      have hmemC := hMC w hwM
      have hvW : v ∈ w.2.support := by simpa [hsupport] using hvD
      simp only [hmsosBoundaryComponentUnionSupport, Finset.mem_biUnion]
      exact ⟨(w.1, w.2.support), hmemC, hvW⟩
    · obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨w, hwM, htag, hsupport⟩ :=
        (hmsosMarkedComponentSupportAssignment_mem_iff M 1 D).mp hD
      have hmemC := hMC w hwM
      have hvW : v ∈ w.2.support := by simpa [hsupport] using hvD
      simp only [hmsosBoundaryComponentUnionSupport, Finset.mem_biUnion]
      exact ⟨(w.1, w.2.support), hmemC, hvW⟩

/-- Each color's component supports inherit connectedness and hard-core compatibility from the
actual marked sample. -/
theorem hmsosMarkedComponentSupportAssignment_valid
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    (hF : (F : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible)
    (hG : (G : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible)
    (M : Finset (HmsosMarkedCopyVertex φ))
    (hM : M ⊆ hmsosMarkedCopyPresent F G) :
    (∀ a D, D ∈ hmsosMarkedComponentSupportAssignment M a →
      PeriodicSupportConnected D) ∧
    (∀ a, @QuotientActualSupportsCompatible
      (periodicFootprintQuotient n Θ₁ Θ₂)
      (hmsosMarkedComponentSupportAssignment M a)) := by
  classical
  constructor
  · intro a D hD
    obtain ⟨v, hvM, htag, hsupport⟩ :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M a D).mp hD
    have hvP := hM hvM
    have hconn : PeriodicSupportConnected v.2.support := by
      exact (periodicSupportConnected_iff_quotientGraph v.2.support).2
          v.2.supportConnected.2
    simpa [hsupport] using hconn
  · intro a
    change ∀ D ∈ hmsosMarkedComponentSupportAssignment M a,
      ∀ E ∈ hmsosMarkedComponentSupportAssignment M a,
        D ≠ E → ∀ v ∈ D, ∀ w ∈ E,
          ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w
    intro D hD E hE hDE v hv w hw hadj
    obtain ⟨v', hv'M, htagV, hsV⟩ :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M a D).mp hD
    obtain ⟨w', hw'M, htagW, hsW⟩ :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M a E).mp hE
    have hv'P := hM hv'M
    have hw'P := hM hw'M
    have hmarksNe : v'.2 ≠ w'.2 := by
      intro heq
      apply hDE
      have hsuppEq : v'.2.support = w'.2.support :=
        congrArg (fun d : HmsosPeriodicMarkedDefect φ => d.support) heq
      exact hsV.symm.trans (hsuppEq.trans hsW)
    have hcompatible : hmsosPeriodicMarkedDefectsCompatible v'.2 w'.2 := by
      fin_cases a
      · have hvF : v'.2 ∈ F := by
          rcases v' with ⟨tag, d⟩
          have htag' : tag = 0 := htagV
          subst tag
          simpa [hmsosMarkedCopyPresent] using hv'P
        have hwF : w'.2 ∈ F := by
          rcases w' with ⟨tag, d⟩
          have htag' : tag = 0 := htagW
          subst tag
          simpa [hmsosMarkedCopyPresent] using hw'P
        exact hF hvF hwF hmarksNe
      · have hvG : v'.2 ∈ G := by
          rcases v' with ⟨tag, d⟩
          have htag' : tag = 1 := htagV
          subst tag
          simpa [hmsosMarkedCopyPresent] using hv'P
        have hwG : w'.2 ∈ G := by
          rcases w' with ⟨tag, d⟩
          have htag' : tag = 1 := htagW
          subst tag
          simpa [hmsosMarkedCopyPresent] using hw'P
        exact hG hvG hwG hmarksNe
    have hnotTouch :=
      (hmsosPeriodicMarkedDefectsCompatible_iff_not_supportTouch φ v'.2 w'.2).mp hcompatible
    apply hnotTouch
    refine ⟨v, ?_, w, ?_, hadj⟩
    · simpa only [hsV] using hv
    · simpa only [hsW] using hw

/-! The mixed exceptional component gives a rooted support assignment in the two actual samples.
The full mark and copy label remain separate until after the component has been selected. -/
theorem hmsosPeriodicMarkedExceptional_hasRootedAssignment
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ (hmsosPeriodicMarkedDefectInsideBall φ o r))
    (hbad : gasSwitchExceptional
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) p) :
    ∃ (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
      (U : Finset (TransverseTorus n Θ₁ Θ₂))
      (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (v : TransverseTorus n Θ₁ Θ₂)
      (F : HmsosGoodCaseAssignments U),
      hmsosBoundaryComponentMeetsWindow φ C A ∧
      hmsosBoundaryComponentLeavesBall φ C o r ∧
      U = hmsosBoundaryComponentUnionSupport C ∧
      PeriodicSupportConnected U ∧
      x ∈ A ∧ v ∈ U ∧ v ∈ hmsosPeriodicMixedRootSquares φ x ∧
      (∀ D ∈ F.1 0, ∃ d ∈ p.1.val.val, d.support = D) ∧
      (∀ D ∈ F.1 1, ∃ d ∈ p.2.val.val, d.support = D) ∧
      ∃ root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ //
        d ∈ hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val},
        C = hmsosBoundaryComponent
          (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) root ∧
        (∀ d ∈ hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val,
          PeriodicSupportConnected d.2) := by
  classical
  obtain ⟨supportRoot, C, M, hrootC, hsupportPresent, hCM, hMC, hMpresent,
      hCconn, hmeet, hleaves⟩ :=
    hmsosPeriodicMarkedExceptional_hasBoundaryComponent φ A o r p hbad
  let U : Finset (TransverseTorus n Θ₁ Θ₂) :=
    hmsosBoundaryComponentUnionSupport C
  let S := hmsosMarkedComponentSupportAssignment M
  have hFcompat : (p.1.val.val : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.1.val.property hd he hde
  have hGcompat : (p.2.val.val : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.2.val.property hd he hde
  have hvalid := hmsosMarkedComponentSupportAssignment_valid φ
    p.1.val.val p.2.val.val hFcompat hGcompat M hMpresent
  have hunion : (S 0).biUnion id ∪ (S 1).biUnion id = U := by
    exact (hmsosMarkedComponentSupportAssignment_union C M hCM hMC).symm
  let F : HmsosGoodCaseAssignments U := ⟨S, hvalid.1, hvalid.2, hunion.symm⟩
  have hsupport : ∀ d ∈ C, PeriodicSupportConnected d.2 := by
    intro d hd
    obtain ⟨w, hwM, hproj⟩ := hCM d hd
    rcases w with ⟨tag, mark⟩
    have hproj' : (tag, mark.support) = d := by
      simpa [hmsosMarkedCopyVertexToSupport] using hproj
    have hassign : mark.support ∈ S tag :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M tag mark.support).mpr
        ⟨(tag, mark), hwM, rfl, rfl⟩
    have hconn := hvalid.1 tag mark.support hassign
    have hdsupp : mark.support = d.2 := congrArg Prod.snd hproj'
    simpa [hdsupp] using hconn
  have hUconn : PeriodicSupportConnected U := by
    simpa [U] using hCconn
  obtain ⟨x, hxA, v, hvU, hvRoot⟩ :=
    hmsosBoundaryComponentUnionSupport_meets_mixedRootSquares φ C A hmeet
  have hfirst : ∀ D ∈ F.1 0, ∃ d ∈ p.1.val.val, d.support = D := by
    intro D hD
    obtain ⟨w, hwM, htag, hsupp⟩ :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M 0 D).mp hD
    have hwP := hMpresent hwM
    rcases w with ⟨tag, d⟩
    have htag' : tag = 0 := htag
    subst tag
    have hd : d ∈ p.1.val.val := by
      simpa [hmsosMarkedCopyPresent] using hwP
    exact ⟨d, hd, hsupp⟩
  have hsecond : ∀ D ∈ F.1 1, ∃ d ∈ p.2.val.val, d.support = D := by
    intro D hD
    obtain ⟨w, hwM, htag, hsupp⟩ :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M 1 D).mp hD
    have hwP := hMpresent hwM
    rcases w with ⟨tag, d⟩
    have htag' : tag = 1 := htag
    subst tag
    have hd : d ∈ p.2.val.val := by
      simpa [hmsosMarkedCopyPresent] using hwP
    exact ⟨d, hd, hsupp⟩
  exact ⟨C, U, x, v, F, hmeet, hleaves, rfl, hUconn, hxA, hvU, hvRoot,
    hfirst, hsecond, supportRoot, hrootC, hsupportPresent⟩

/-- For each exceptional complete/truncated pair, either the connected union support produces
the source bad-witness event, or its thin footprint forces the source linear support-size cutoff.
The 156 absorbs the additive metric loss (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosPeriodicMarkedExceptional_goodOrBad
    {n Θ₁ Θ₂ : ℕ+}
    (C₀ c L R B : ℝ) (hC₀ : 0 < C₀) (hc : 0 < c)
    (hR : 2 ≤ R) (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B)
    (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (w : ℝ) (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ (hmsosPeriodicMarkedDefectInsideBall φ o r))
    (hbadPair : gasSwitchExceptional
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) p) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R * r)) ∨
      ∃ U : Finset (TransverseTorus n Θ₁ Θ₂),
        ∃ F : HmsosGoodCaseAssignments U,
          PeriodicSupportConnected U ∧
          ((periodicFootprintPattern φ U).card : ℝ) < B * U.card ∧
          ⌈((10 / 156 : ℝ) * r) / (10 * B)⌉₊ ≤ U.card ∧
          (∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            ∃ v ∈ U, v ∈ hmsosPeriodicMixedRootSquares φ x) ∧
          (∀ D ∈ F.1 0, ∃ d ∈ p.1.val.val, d.support = D) ∧
          (∀ D ∈ F.1 1, ∃ d ∈ p.2.val.val, d.support = D) := by
  classical
  obtain ⟨K, U, x, v, F, hmeet, hleaves, hU, hUconn, hxA, hvU, hvRoot,
      hfirst, hsecond, supportRoot, hrootK, hsupportPresent⟩ :=
    hmsosPeriodicMarkedExceptional_hasRootedAssignment φ A o r p hbadPair
  subst U
  by_cases hfat : periodicFootprintBad φ B
      (hmsosBoundaryComponentUnionSupport K)
  ·
    have hmeet' : hmsosBoundaryComponentMeetsWindow φ
        (hmsosBoundaryComponent
          (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) supportRoot) A := by
      simpa [hrootK] using hmeet
    have hleaves' : hmsosBoundaryComponentLeavesBall φ
        (hmsosBoundaryComponent
          (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) supportRoot) o r := by
      simpa [hrootK] using hleaves
    have hfat' : periodicFootprintBad φ B
        (hmsosBoundaryComponentUnionSupport
          (hmsosBoundaryComponent
            (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) supportRoot)) := by
      simpa [← hrootK] using hfat
    have hsourceBad := hmsosConditionalLocality_badCase_of_geometric_regime
      C₀ c L R B hC₀ hc hR hL hB
      hsys hwitness φ (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val)
      supportRoot hsupportPresent A o r hA hmeet' hleaves' hfat' harea
    rcases hsourceBad with ⟨_, x', hx'A, _, _, _, _, _, _, hbad'⟩
    have hcutR : w * R ≤ min (c / 24) (C₀ ^ 2 / 96) * R :=
      mul_le_mul_of_nonneg_right hwscale (by linarith : 0 ≤ R)
    have hcutReal : w * R * r ≤ min (c / 24) (C₀ ^ 2 / 96) * R * r :=
      mul_le_mul_of_nonneg_right hcutR (Nat.cast_nonneg r)
    have hcut : Nat.floor (w * R * r) ≤
        Nat.floor (min (c / 24) (C₀ ^ 2 / 96) * R * r) := Nat.floor_mono hcutReal
    exact ⟨x', hx'A, Or.inl
      (hmsosBadWitnessEvent_mono C₀ c L R B hR hL hB hsys hwitness φ x' hcut hbad')⟩
  · have hthin : ((periodicFootprintPattern φ
        (hmsosBoundaryComponentUnionSupport K)).card : ℝ) <
        B * (hmsosBoundaryComponentUnionSupport K).card := by
      unfold periodicFootprintBad at hfat
      exact lt_of_not_ge hfat
    have hdiamComp := hmsosBoundaryComponent_diameter_ge φ K A o r hA hmeet hleaves
    have hdiamU := hmsosBoundaryComponent_diameter_le_unionFootprint φ K
    have hdiam : (r : ℝ) / 12 - 8 ≤ periodicCoveredDiameter n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂
          (periodicFootprintPattern φ (hmsosBoundaryComponentUnionSupport K))) :=
      hdiamComp.trans hdiamU
    have hsize := hmsosConditionalLocality_goodCaseFootprintDiameterBound
      φ (hmsosBoundaryComponentUnionSupport K) hUconn
    have hdiamThin : (r : ℝ) / 12 - 8 <
        5 * B * (hmsosBoundaryComponentUnionSupport K).card := by
      have hsmall := hdiam.trans hsize
      have hthin' : 5 * (periodicFootprintPattern φ
          (hmsosBoundaryComponentUnionSupport K)).card <
          5 * B * (hmsosBoundaryComponentUnionSupport K).card := by
        simpa [mul_assoc] using
          (mul_lt_mul_of_pos_left hthin (by norm_num : (0 : ℝ) < 5))
      exact hsmall.trans_lt hthin'
    have hUpos : 1 ≤ (hmsosBoundaryComponentUnionSupport K).card :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr hUconn.1)
    have hUposR : 1 ≤
        ((hmsosBoundaryComponentUnionSupport K).card : ℝ) := by exact_mod_cast hUpos
    have hlinear : (r : ℝ) < 156 * B *
        (hmsosBoundaryComponentUnionSupport K).card := by
      have hBmul : 96 ≤ 96 * B *
          (hmsosBoundaryComponentUnionSupport K).card := by
        have hprod : 1 ≤ B *
            (hmsosBoundaryComponentUnionSupport K).card := by
          have hnn := mul_nonneg (sub_nonneg.mpr hBge)
            (sub_nonneg.mpr hUposR)
          nlinarith [hnn]
        nlinarith [hprod]
      nlinarith [hdiamThin, hBmul]
    have hcut : ((10 / 156 : ℝ) * r) / (10 * B) ≤
        (hmsosBoundaryComponentUnionSupport K).card := by
      have hratio : ((10 / 156 : ℝ) * (r : ℝ)) / (10 * B) <
          (hmsosBoundaryComponentUnionSupport K).card := by
        have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hBge
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hlinear]
      exact hratio.le
    have hceil := Nat.ceil_le.mpr hcut
    exact ⟨x, hxA, Or.inr ⟨hmsosBoundaryComponentUnionSupport K, F,
      hUconn, hthin, hceil, ⟨x, hxA, v, hvU, hvRoot⟩, hfirst, hsecond⟩⟩

end
end TiltedIsing.Impl.Hmsos

end
