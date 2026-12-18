-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictionBase
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryFirstExit
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsAttachment

/-! # First exits from isolated third-stage changes on an auxiliary matching -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private abbrev SameSpinStep (I : Cube → Bool) (b : Bool) (x y : Cube) : Prop :=
  I x = b ∧ I y = b ∧ TiltedIsing.StarAdj x y

private theorem verticalSpinPathUp (I : Cube → Bool) (z : Square) (b : Bool)
    (lo hi : ℤ) (hle : lo ≤ hi)
    (hspin : ∀ k, lo ≤ k → k ≤ hi → I (z.1, z.2, k) = b) :
    Relation.ReflTransGen (SameSpinStep I b) (z.1, z.2, lo) (z.1, z.2, hi) := by
  induction hi, hle using Int.leInduction with
  | base => exact .refl
  | succ k hk ih =>
    exact (ih (fun j hj hjk => hspin j hj (by omega))).tail
      ⟨hspin k hk (by omega), hspin (k + 1) (by omega) le_rfl, by
        constructor
        · intro he
          have := congrArg (fun c : Cube => c.2.2) he
          simp at this
        · simp⟩

private theorem reverseSpinPath {I : Cube → Bool} {b : Bool} {c d : Cube}
    (p : Relation.ReflTransGen (SameSpinStep I b) c d) :
    Relation.ReflTransGen (SameSpinStep I b) d c := by
  induction p with
  | refl => exact .refl
  | @tail x y _ h ih =>
    have hs : interfaceCubeStarGraph.Adj x y := h.2.2
    exact .head ⟨h.2.1, h.1, interfaceCubeStarGraph.adj_symm hs⟩ ih

private theorem agreementReachable_of_noBubble {I σ : Cube → Bool}
    (hI : PlaneNoBubble I) (hσ : HasVerticalEnds σ) (c : Cube) :
    ∃ d, Relation.ReflTransGen (SameSpinStep I (I c)) c d ∧ I d = σ d := by
  cases hc : I c with
  | true =>
    obtain ⟨d, hp, z, L, hx, hy, hL, ht⟩ := hI.2.1 c hc
    obtain ⟨⟨M, hM⟩, _⟩ := hσ z
    let k := min (M - 1) d.2.2
    have hd : d = (z.1, z.2, d.2.2) := Prod.ext hx (Prod.ext hy rfl)
    have hv : Relation.ReflTransGen (SameSpinStep I true) (z.1, z.2, k) d := by
      conv_rhs => rw [hd]
      exact verticalSpinPathUp I z true k d.2.2 (min_le_right _ _) (fun j _ hj => ht j (by omega))
    exact ⟨(z.1, z.2, k), hp.trans (reverseSpinPath hv),
      (ht k (by dsimp [k]; omega)).trans (hM k (by dsimp [k]; omega)).symm⟩
  | false =>
    obtain ⟨d, hp, z, L, hx, hy, hL, ht⟩ := hI.2.2 c hc
    obtain ⟨_, ⟨M, hM⟩⟩ := hσ z
    let k := max M d.2.2
    have hd : d = (z.1, z.2, d.2.2) := Prod.ext hx (Prod.ext hy rfl)
    have hv : Relation.ReflTransGen (SameSpinStep I false) d (z.1, z.2, k) := by
      conv_lhs => rw [hd]
      exact verticalSpinPathUp I z false d.2.2 k (le_max_right _ _) (fun j hj _ => ht j (by omega))
    exact ⟨(z.1, z.2, k), hp.trans hv,
      (ht k (by dsimp [k]; omega)).trans (hM k (le_max_left _ _)).symm⟩

private theorem signReach_exit_of_path {I σ : Cube → Bool} {c d : Cube}
    (hc : I c ≠ σ c) (p : Relation.ReflTransGen (SameSpinStep I (I c)) c d) :
    (d ∈ interfaceThirdStageSignReach I σ c ∧ I d ≠ σ d) ∨
      ∃ q y, q ∈ interfaceThirdStageSignReach I σ c ∧
        TiltedIsing.StarAdj q y ∧ I y = I c ∧ I y = σ y := by
  induction p with
  | refl => exact Or.inl ⟨interfaceThirdStageSignReach_root hc, hc⟩
  | @tail x y _ hxy ih =>
    rcases ih with ⟨hx, hchange⟩ | hout
    · by_cases hy : I y = σ y
      · exact Or.inr ⟨x, y, hx, hxy.2.2, hxy.2.1, hy⟩
      · left
        refine ⟨?_, hy⟩
        change Relation.ReflTransGen
          (fun u v => (I u = I c ∧ I u ≠ σ u) ∧ (I v = I c ∧ I v ≠ σ v) ∧
            TiltedIsing.StarAdj u v) c y
        exact hx.tail ⟨⟨hxy.1, hchange⟩, ⟨hxy.2.1, hy⟩, hxy.2.2⟩
    · exact Or.inr hout

/-- The actual auxiliary interface has a finite same-sign first exit from
every changed third-stage cube (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryHistory_thirdStage_signExit {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (c : Cube) :
    let I := X.history.interface
    let σ := X.history.lower.finalSurface
    I c ≠ σ c → ∃ q y, q ∈ interfaceThirdStageSignReach I σ c ∧
      TiltedIsing.StarAdj q y ∧ I y = I c ∧ I y = σ y := by
  intro I σ hc
  obtain ⟨d, hp, hd⟩ := agreementReachable_of_noBubble
    X.history.interfaceAdmissible.2 X.history.lower.finalPeriodic.2 c
  exact (signReach_exit_of_path hc hp).resolve_left (fun h => h.2 hd)

/-- The third inverse stage of an isolated auxiliary component has a first exit
from every changed sign region, on the cover of its actual matching (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem auxiliaryIsolatedThirdStage_signReach_exit {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : AuxiliaryHistoryBaseComponent X) (c : Cube) :
    let keep := fun D => D = B
    let I := cylInterfaceRestrictedInterface X.history keep
    let σ := cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep
    I c ≠ σ c → ∃ q y, q ∈ interfaceThirdStageSignReach I σ c ∧
      TiltedIsing.StarAdj q y ∧ σ q ≠ σ y := by
  intro keep I σ hc
  obtain ⟨d, hp, hd⟩ := agreementReachable_of_noBubble
    (auxiliaryRestrictedInterface_planeNoBubble hS X keep)
    (auxiliaryRestrictedLower_verticalEnds X keep hS).2 c
  obtain ⟨q, y, hq, hqy, hsign, hagree⟩ := (signReach_exit_of_path hc hp).resolve_left (fun h => h.2 hd)
  have hregion := interfaceThirdStageSignReach_subset hc hq
  have hsignQ : I q = I c := by
    change Relation.ReflTransGen (fun u v => (I u = I c ∧ I u ≠ σ u) ∧
      (I v = I c ∧ I v ≠ σ v) ∧ TiltedIsing.StarAdj u v) c q at hq
    cases hq with
    | refl => rfl
    | tail _ h => exact h.2.1.1
  exact ⟨q, y, hq, hqy, fun he => hregion (hsignQ.trans (hsign.symm.trans (hagree.trans he.symm)))⟩

/-- Every projected third-stage sign region meets or touches the old footprint
or the projected changes of the isolated lower output (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem auxiliaryIsolatedThirdStage_signReach_touches {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : AuxiliaryHistoryBaseComponent X) (c : Cube) :
    let keep := fun D => D = B
    let φ := auxiliaryReference S
    let I := cylInterfaceRestrictedInterface X.history keep
    let σ := cylInterfaceRestrictedOutput X.history.lower X.history.verticalDefects keep
    let L := diagonalLattice S.n S.Θ₁ S.Θ₂
    let A := quotientHex L ''
      (projectedFootprintTriangleSupport
        (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).1 ∪
          projectCubeSet {x | σ x ≠ φ x})
    I c ≠ σ c → ∃ x ∈ A,
      ∃ y ∈ interfaceThirdStageProjectedSignReach
          (n := S.n) (Θ₁ := S.Θ₁) (Θ₂ := S.Θ₂) I σ c,
        x = y ∨ (honeycombTorus S.n S.Θ₁ S.Θ₂).Adj x y := by
  classical
  intro keep φ I σ L A hc
  obtain ⟨q, exit, hq, hstep, hspin⟩ := auxiliaryIsolatedThirdStage_signReach_exit X hS B c hc
  have hchange := interfaceThirdStageSignReach_subset hc hq
  obtain ⟨b, hb, hb₀, hb₁, u, hu, v, hv, huv⟩ :=
    interfaceStarAdj_boundaryPlaquetteTouch hstep hspin
  have hvA : quotientHex L v ∈ A := by
    refine ⟨v, ?_, rfl⟩
    let f : OrientedReferenceFace := (b, σ b.1)
    by_cases hf : f ∈ orientedReferenceFaces φ
    · left
      refine ⟨f, ?_, ?_⟩
      · have hex : ∃ d ∈ cylInterfaceRetainedVerticalDefects X.history keep,
            axisPlanePoint 2 q ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support := by
          by_contra! hn
          exact hchange (ite_eq_right (fun ⟨d, hd, hq⟩ => hn d hd hq))
        obtain ⟨d, hd, hqd⟩ := hex
        obtain ⟨hdF, hproof, hkeep⟩ := Finset.mem_filter.mp hd
        let a : CylInterfaceBaseObject X.history.lower X.history.verticalDefects :=
          .inr ⟨d, hproof⟩
        have hB : (cylInterfaceBaseOverlapGraph X.history.lower
            X.history.verticalDefects).connectedComponentMk a = B := hkeep
        have ha : a ∈ B.supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff B a).mpr hB
        have hsub : ({squareOfCube q} : Set Square) ⊆
            cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support := by
          rintro _ rfl
          exact hqd
        exact Set.mem_iUnion₂.mpr ⟨a, ha, hf,
          nbhd2_mono_of_subset hsub hb₀, nbhd2_mono_of_subset hsub hb₁⟩
      · simpa [f, projectedPlaquetteTriangles] using hv
    · right
      by_cases hleft : σ b.1 = φ b.1
      · have hright : σ (b.1 + TiltedIsing.unitVec b.2) ≠
            φ (b.1 + TiltedIsing.unitVec b.2) := by
          intro he
          apply hf
          exact (orientedReferenceFaces_mem_congr σ φ f hleft he).mp ⟨hb, rfl⟩
        refine ⟨b.1 + TiltedIsing.unitVec b.2, hright, ?_⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨(b.2, false), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩
      · refine ⟨b.1, hleft, ?_⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨(b.2, true), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩
  refine ⟨quotientHex L v, hvA, quotientHex L u, ?_, ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨q, hq, u, hu, rfl⟩
  · rcases huv with he | hadj
    · exact Or.inl (congrArg (quotientHex L) he.symm)
    · exact Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr
        ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)

end TiltedIsing.Impl.Interface
