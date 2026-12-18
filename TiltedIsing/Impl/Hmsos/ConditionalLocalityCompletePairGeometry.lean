-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityCovariance
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedSupportBridge
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMixedUnionBound
public import TiltedIsing.Impl.RG.CanonicalPeriodicSupportGraph

/-! # Geometry of complete-pair covariance connections

The covariance switching event connects marked defect types visible in two separated reference
windows. This bridge projects that copy-tagged component to the source support component and
finds its first-window and second-window footprint endpoints (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.RG.CanonicalPeriodicGas
open scoped Classical

/-- A component of two complete marked samples connects the two observable windows exactly
when their marked type sets have a switching connection. -/
def hmsosCompletePairWindowConnectionEvent
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A B : HmsosReferenceWindow n Θ₁ Θ₂)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ) : Prop :=
  hmsosGasCovarianceEvent (G := hmsosPeriodicMarkedDefectCarrier φ)
    (L := Set.univ)
    (hmsosPeriodicMarkedDefectWindowTypes φ A)
    (hmsosPeriodicMarkedDefectWindowTypes φ B) p

/-- If the two observation windows are graph-distance separated by `r`, every complete-pair
switching connection yields a boundary component rooted at one triangle of `A` and reaching
outside its radius-`r` ball. Both endpoint defects retain their copy tags in the construction.
-/
theorem hmsosCompletePairWindowConnection_hasBoundaryComponent
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A B : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (B : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        ((r : ℕ) : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ)
    (hjoin : hmsosCompletePairWindowConnectionEvent φ A B p) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∃ C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂),
        ∃ root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ //
          d ∈ hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val},
          C = hmsosBoundaryComponent
            (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) root ∧
          hmsosBoundaryComponentMeetsWindow φ C {x} ∧
          hmsosBoundaryComponentLeavesBall φ C x r ∧
          PeriodicSupportConnected (hmsosBoundaryComponentUnionSupport C) ∧
          (∀ d ∈ hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val,
            PeriodicSupportConnected d.2) ∧
          ∃ M : Finset (HmsosMarkedCopyVertex φ),
            (∀ d ∈ C, ∃ w ∈ M, hmsosMarkedCopyVertexToSupport w = d) ∧
            (∀ w ∈ M, hmsosMarkedCopyVertexToSupport w ∈ C) ∧
            M ⊆ hmsosMarkedCopyPresent p.1.val.val p.2.val.val := by
  classical
  let F := p.1.val.val
  let G := p.2.val.val
  let P := hmsosMarkedCopyPresent F G
  let S := hmsosMarkedCopySupportPresent F G
  let typesA := hmsosPeriodicMarkedDefectWindowTypes φ A
  let typesB := hmsosPeriodicMarkedDefectWindowTypes φ B
  obtain ⟨b, hbB, hbSelected⟩ := hjoin
  have hbUnion : b ∈ F ∪ G := (Finset.mem_filter.mp hbSelected).1
  let v : HmsosMarkedCopyVertex φ :=
    ((if b ∈ F then (0 : Fin 2) else 1), b)
  have hvP : v ∈ P := by
    dsimp [v, P, hmsosMarkedCopyPresent]
    by_cases hbF : b ∈ F
    · simp [hbF]
    · have hbG : b ∈ G := by
        rcases Finset.mem_union.mp hbUnion with h | h
        · exact (hbF h).elim
        · exact h
      simp [hbF, hbG]
  have hvSelected : v ∈ hmsosMarkedCopySelectedByTypes φ typesA P := by
    exact (hmsosMarkedCopySelected_iff_gasSwitchSelection φ F G typesA hvP).mpr
      (by simpa [F, G, P, typesA] using hbSelected)
  change v ∈ P.filter (fun w =>
    ∃ u, u ∈ P ∧ u.2 ∈ typesA ∧
      (hmsosMarkedCopyPresentGraph φ P).Reachable u w) at hvSelected
  obtain ⟨_, u, hu, huA, huv⟩ := Finset.mem_filter.mp hvSelected
  obtain ⟨tA, htA, hAend⟩ := huA
  obtain ⟨tB, htB, hBend⟩ := hbB
  let x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
    if h : tA.1 ∈ A then tA.1 else quotientNeighbor _ tA.1 tA.2
  let y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
    if h : tB.1 ∈ B then tB.1 else quotientNeighbor _ tB.1 tB.2
  have hxA : x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    dsimp [x]
    split_ifs with h
    · exact h
    · exact hAend.resolve_left h
  have hyB : y ∈ (B : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    dsimp [y]
    split_ifs with h
    · exact h
    · exact hBend.resolve_left h
  have hxAend : x = tA.1 ∨ x = quotientNeighbor _ tA.1 tA.2 := by
    by_cases h : tA.1 ∈ A <;> simp [x, h]
  have hyBend : y = tB.1 ∨ y = quotientNeighbor _ tB.1 tB.2 := by
    by_cases h : tB.1 ∈ B <;> simp [y, h]
  have hxy := hsep x hxA y hyB
  have hyOutside : y ∉ hmsosReferenceBall x r := by
    change ¬ (honeycombTorus n Θ₁ Θ₂).edist y x < (r : ℕ∞)
    rw [(honeycombTorus n Θ₁ Θ₂).edist_comm]
    exact not_lt.mpr hxy
  let M := hmsosMarkedCopyComponent φ P ⟨u, hu⟩
  have huM : u ∈ M := by
    exact hmsosMarkedCopyComponent_root_mem φ P ⟨u, hu⟩
  have hvM : v ∈ M := by
    change v ∈ (P.attach.filter fun w =>
      (hmsosMarkedCopyPresentGraph φ P).Reachable u w.1).image Subtype.val
    apply Finset.mem_image.mpr
    refine ⟨⟨v, hvP⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, huv⟩, rfl⟩
  have hF : (F : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.1.val.property hd he hde
  have hG : (G : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.2.val.property hd he hde
  let markedRoot : {w : HmsosMarkedCopyVertex φ // w ∈ P} := ⟨u, hu⟩
  let root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ S} :=
    ⟨hmsosMarkedCopyVertexToSupport u,
      Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  let C := hmsosBoundaryComponent S root
  have huC : hmsosMarkedCopyVertexToSupport u ∈ C := by
    exact (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
      F G hF hG markedRoot hu).mp huM
  have hvC : hmsosMarkedCopyVertexToSupport v ∈ C := by
    exact (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
      F G hF hG markedRoot hvP).mp hvM
  have hmeet : hmsosBoundaryComponentMeetsWindow φ C {x} := by
    refine ⟨hmsosMarkedCopyVertexToSupport u, huC, tA, ?_, ?_⟩
    · simpa [hmsosMarkedCopyVertexToSupport] using htA
    · rcases hxAend with h | h
      · simp [h]
      · simp [h]
  have hleaves : hmsosBoundaryComponentLeavesBall φ C x r := by
    refine ⟨hmsosMarkedCopyVertexToSupport v, hvC, tB, ?_, ?_⟩
    · simpa [hmsosMarkedCopyVertexToSupport] using htB
    · rcases hyBend with h | h
      · exact Or.inl (by simpa [h] using hyOutside)
      · exact Or.inr (by simpa [h] using hyOutside)
  have hsupportPresent : ∀ d ∈ S, PeriodicSupportConnected d.2 := by
    intro d hd
    obtain ⟨w, hw, hproj⟩ := hmsosMarkedCopySupportPresent_exists F G hd
    have hconn : PeriodicSupportConnected w.2.support :=
      (periodicSupportConnected_iff_quotientGraph w.2.support).2
        w.2.supportConnected.2
    have hsupp : w.2.support = d.2 := congrArg Prod.snd hproj
    simpa [hsupp] using hconn
  have hCconn : PeriodicSupportConnected (hmsosBoundaryComponentUnionSupport C) := by
    simpa [C] using hmsosBoundaryComponentUnionSupport_connected S root hsupportPresent
  have hCsubset : C ⊆ S := hmsosBoundaryComponent_subset_present S root
  have hMsubset : M ⊆ P := hmsosMarkedCopyComponent_subset φ P markedRoot
  have hCM : ∀ d ∈ C, ∃ w ∈ M, hmsosMarkedCopyVertexToSupport w = d := by
    intro d hd
    obtain ⟨w, hwP, hproj⟩ := hmsosMarkedCopySupportPresent_exists F G (hCsubset hd)
    have hsupport : hmsosMarkedCopyVertexToSupport w ∈ C := by
      simpa [hproj] using hd
    have hwM := (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
      F G hF hG markedRoot hwP).mpr hsupport
    exact ⟨w, hwM, hproj⟩
  have hMC : ∀ w ∈ M, hmsosMarkedCopyVertexToSupport w ∈ C := by
    intro w hwM
    exact (hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
      F G hF hG markedRoot (hmsosMarkedCopyComponent_subset φ P markedRoot hwM)).mp hwM
  exact ⟨x, hxA, C, root, rfl, hmeet, hleaves, hCconn, hsupportPresent,
    M, hCM, hMC, hMsubset⟩

/-- A separated complete-pair connection is witnessed by a bad support or is one of the source
thin boundary events rooted at a point of the first window. This is the pointwise geometric
alternative needed before the complete-pair union bound (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/
theorem hmsosCompletePairWindowConnection_goodOrBad
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B w : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A Bwin : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ) (hr : 2 ≤ r)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (Bwin : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        ((r : ℕ) : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ)
    (hjoin : hmsosCompletePairWindowConnectionEvent φ A Bwin p) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R * r)) ∨
      hmsosConditionalLocalityGoodCaseSourceEvent (B := B) (A := {x}) x r p := by
  classical
  letI : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
  obtain ⟨x, hxA, C, root, hC, hmeet, hleaves, hCconn, hsupport, M, hCM, hMC,
      hMsubset⟩ := hmsosCompletePairWindowConnection_hasBoundaryComponent
    φ A Bwin r hsep p hjoin
  subst C
  have hAroot : ({x} : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall x (r / 2) := by
    intro y hy
    have hyx : y = x := by simpa using hy
    subst y
    simp [hmsosReferenceBall, hr]
  have hAroot' : (({x} : HmsosReferenceWindow n Θ₁ Θ₂) :
      Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall x (r / 2) := by
    simpa using hAroot
  let C := hmsosBoundaryComponent
    (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) root
  let U := hmsosBoundaryComponentUnionSupport C
  have hFcompat : (p.1.val.val : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.1.val.property hd he hde
  have hGcompat : (p.2.val.val : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible := by
    intro d hd e he hde
    exact p.2.val.property hd he hde
  let assignments := hmsosMarkedComponentSupportAssignment M
  have hvalid := hmsosMarkedComponentSupportAssignment_valid φ
    p.1.val.val p.2.val.val hFcompat hGcompat M hMsubset
  have hunion : U = (assignments 0).biUnion id ∪ (assignments 1).biUnion id := by
    simpa [U, assignments] using
      (hmsosMarkedComponentSupportAssignment_union C M hCM hMC)
  let assignment : HmsosGoodCaseAssignments U :=
    ⟨assignments, hvalid.1, hvalid.2, hunion⟩
  have hfirst : ∀ D ∈ assignment.1 0, ∃ d ∈ p.1.val.val, d.support = D := by
    intro D hD
    obtain ⟨v, hvM, htag, hsupp⟩ :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M 0 D).mp hD
    have hvP := hMsubset hvM
    rcases v with ⟨tag, d⟩
    have htag' : tag = 0 := htag
    subst tag
    have hd : d ∈ p.1.val.val := by
      simpa [hmsosMarkedCopyPresent] using hvP
    exact ⟨d, hd, hsupp⟩
  have hsecond : ∀ D ∈ assignment.1 1, ∃ d ∈ p.2.val.val, d.support = D := by
    intro D hD
    obtain ⟨v, hvM, htag, hsupp⟩ :=
      (hmsosMarkedComponentSupportAssignment_mem_iff M 1 D).mp hD
    have hvP := hMsubset hvM
    rcases v with ⟨tag, d⟩
    have htag' : tag = 1 := htag
    subst tag
    have hd : d ∈ p.2.val.val := by
      simpa [hmsosMarkedCopyPresent] using hvP
    exact ⟨d, hd, hsupp⟩
  by_cases hfat : periodicFootprintBad φ B U
  · have hbad := hmsosConditionalLocality_badCase_of_geometric_regime
      C₀ c L R B hC₀ hc hR hL hB hsys hwitness φ
      (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) root hsupport
      ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x r hAroot'
      (by simpa [C] using hmeet) (by simpa [C] using hleaves) hfat harea
    rcases hbad with ⟨_, ⟨x', hx', _, _, _, _, _, _, hwitnessAtX'⟩⟩
    have hx'Eq : x' = x := by simpa using hx'
    subst x'
    have hscaleR : w * R ≤ min (c / 24) (C₀ ^ 2 / 96) * R :=
      mul_le_mul_of_nonneg_right hwscale (by linarith : 0 ≤ R)
    have hscaleReal : w * R * r ≤ min (c / 24) (C₀ ^ 2 / 96) * R * r :=
      mul_le_mul_of_nonneg_right hscaleR (Nat.cast_nonneg r)
    have hfloor : Nat.floor (w * R * r) ≤
        Nat.floor (min (c / 24) (C₀ ^ 2 / 96) * R * r) := Nat.floor_mono hscaleReal
    exact ⟨x, hxA, Or.inl (hmsosBadWitnessEvent_mono C₀ c L R B hR hL hB
      hsys hwitness φ x hfloor hwitnessAtX')⟩
  · have hthin : ((periodicFootprintPattern φ U).card : ℝ) < B * U.card := by
      unfold periodicFootprintBad at hfat
      exact lt_of_not_ge hfat
    have hsource : hmsosConditionalLocalityGoodCaseSourceEvent
        (B := B) (A := {x}) x r p := by
      refine ⟨root, C, ?_⟩
      refine ⟨rfl, ?_, ?_, hCconn, hthin, ?_⟩
      · simpa [C] using hmeet
      · simpa [C] using hleaves
      · exact ⟨assignment, hfirst, hsecond⟩
    exact ⟨x, hxA, Or.inr hsource⟩

end TiltedIsing.Impl.Hmsos
end
