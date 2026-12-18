-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockConnectivity
import TiltedIsing.Impl.Interface.ConnectedCarrierUnion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost
import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity
import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentation

/-! # Connected raw and enlarged windows of the actual auxiliary gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "n₀" => InterfaceMatchingSector.n (U.sectorEquiv s)
local notation "a₀" => InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)
local notation "b₀" => InterfaceMatchingSector.Θ₂ (U.sectorEquiv s)
local notation "G" => honeycombTorus n₀ a₀ b₀
local notation "Φ" => surfacePlaquetteImage (auxiliaryReference S₀)
local notation "V" => QuotientHexVertex (diagonalLattice n₀ a₀ b₀)
local notation "Contact" => U.family.Plaquette (some s)
local notation "W" => auxiliaryContactWindowTriangleSupport U s

/-- The union of overlap-connected reference windows with connected triangle supports is connected. -/
theorem auxiliaryContactWindowUnion_connected_of_overlap
    {ι : Type*} [DecidableEq ι] (F : Finset ι) (P : ι → Finset Contact)
    (hF : ((overlapGraph P).induce (F : Set ι)).Connected)
    (href : ∀ i ∈ F, P i ⊆ Ref)
    (hc : ∀ i ∈ F, ((G).induce (W (P i))).Connected) :
    ((G).induce (W (F.biUnion P))).Connected := by
  have he : W (F.biUnion P) = ⋃ i : ↥(F : Set ι), W (P i.val) := by
    ext v
    simp only [mem_auxiliaryContactWindowTriangleSupport_iff, Finset.mem_biUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨q, ⟨i, hi, hq⟩, hv⟩
      exact ⟨⟨i, hi⟩, q, hq, hv⟩
    · rintro ⟨i, q, hq, hv⟩
      exact ⟨q, ⟨i.val, i.property, hq⟩, hv⟩
  rw [he]
  refine carrierUnion_connected_of_edgeUnions ((overlapGraph P).induce (F : Set ι))
    G (fun i => W (P i.val)) hF (fun i => hc i.val i.property) ?_
  intro i j hij
  obtain ⟨p, hi, hj⟩ := Finset.not_disjoint_iff.mp hij.2
  let q : ↥Ref := ⟨p, href i.val i.property hi⟩
  let v := (auxiliaryContactReferenceTile U s q).1
  have hv : v ∈ periodicTileEdge _ _ _ (auxiliaryContactReferenceTile U s q) := by
    simp [v, periodicTileEdge, Sym2.mem_iff]
  exact (G).induce_union_connected (hc i.val i.property).preconnected (hc j.val j.property).preconnected
    ⟨v, (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr ⟨q, hi, hv⟩,
      (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr ⟨q, hj, hv⟩⟩

private theorem auxiliaryNormalizedObject_connected_of_active
    (h₃ : AuxiliarySectorVerticalActive S₀) (t : ℝ) (o : (auxiliaryNormalizedGasData U s t).Obj) :
    ((G).induce (W ((auxiliaryNormalizedGasData U s t).foot o))).Connected := by
  rcases o with B | ⟨m, decoration⟩
  · exact auxiliaryNormalizedBlockFootprint_connected U s h₃ B
  · let label := Sum.elim (fun a : AuxiliaryReferenceMark U s => a.1) id m
    suffices he : (auxiliaryNormalizedGasData U s t).foot (Sum.inr ⟨m, decoration⟩) =
        (interfaceContactClosurePattern U (some s) Ref label).image Subtype.val by
      rw [he]
      unfold auxiliaryContactWindowTriangleSupport
      have hfin : (((interfaceContactClosurePattern U (some s) Ref label).image
          Subtype.val).subtype (· ∈ Ref)) = interfaceContactClosurePattern U (some s) Ref label := by
        ext q
        simp only [Finset.mem_subtype, Finset.mem_image]
        exact ⟨fun ⟨p, hp, he⟩ => (Subtype.ext he : p = q) ▸ hp, fun h => ⟨q, h, rfl⟩⟩
      rw [hfin]
      exact auxiliaryContactClosurePattern_connected U s label
    cases m <;> rfl

/-- An actual marked group has connected raw support, including groups made
entirely of reference marks. -/
theorem auxiliaryGasGroup_pattern_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (t : ℝ) (a : (auxiliaryNormalizedGasData U s t).Config)
    (ha : IsGroup (auxiliaryNormalizedGasData U s t).ov a) :
    ((G).induce (W ((auxiliaryNormalizedGasData U s t).pattern a))).Connected := by
  let D := auxiliaryNormalizedGasData U s t
  let H := (overlapGraph D.foot).induce (a.support : Set D.Obj)
  have hH : H.Connected := by
    obtain ⟨rootObject, hrootObject⟩ := Finsupp.support_nonempty_iff.mpr ha.1
    have : Nonempty ↥(a.support : Set D.Obj) := ⟨⟨rootObject, hrootObject⟩⟩
    refine ⟨?_⟩
    intro x y
    have hp {x y} (p : Relation.ReflTransGen (SuppRel D.ov a) x y) :
        ∀ (hx : x ∈ a.support) (hy : y ∈ a.support), H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      induction p with
      | refl => intro hx hy; exact .refl _
      | @tail x y p hxy ih =>
        intro hx hy
        have hr := ih hx hxy.1
        by_cases he : x = y
        · subst y
          exact hr
        · exact hr.trans (SimpleGraph.Adj.reachable ⟨he, hxy.2.2⟩)
    exact hp (ha.2 x.val x.property y.val y.property) x.property y.property
  exact auxiliaryContactWindowUnion_connected_of_overlap U s a.support D.foot hH
    (fun _ ha' _ hp => auxiliaryNormalizedGas_pattern_subset U s t a
      (Finset.mem_biUnion.mpr ⟨_, ha', hp⟩))
    (fun x _ => auxiliaryNormalizedObject_connected_of_active U s h₃ t x)

/-- The chosen source enlargement of an active marked group is connected.
Each retained tube contains a triangle of the group's raw support. -/
theorem auxiliaryGasEnlargedWindow_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config) (hg : IsGroup (auxiliaryNormalizedGasData U s t).ov g) :
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    ((G).induce (W (Q g))).Connected := by
  intro Q
  let P := auxiliaryGasPatternTiles U s 0 g
  let T := ((Q g).subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)
  let support := periodicPatternSupport n₀ a₀ b₀
  have hc : ((G).induce (support P : Set V)).Connected := by
    change ((G).induce (W ((auxiliaryNormalizedGasData U s 0).pattern g))).Connected
    have he : (auxiliaryNormalizedGasData U s t).pattern g =
        (auxiliaryNormalizedGasData U s 0).pattern g := by
      unfold GasData.pattern
      rw [auxiliaryGas_foot_eq U s t 0]
    rw [← he]
    exact auxiliaryGasGroup_pattern_connected U s h₃ t g hg
  obtain ⟨hsub, _, hhigh, hlow⟩ :=
    (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1 g
  by_cases h : ((auxiliaryNormalizedGasData U s 0).pattern g).card ≤
      interfaceHistoryBudget β * auxiliaryGasCost U s g
  · have he : Q g = (auxiliaryNormalizedGasData U s 0).pattern g := hhigh h
    rw [he]
    exact hc
  obtain ⟨ι, hι, J, hrows, hT, _⟩ := hlow (lt_of_not_ge h)
  let : Fintype ι := hι
  let pieces : ι → StackCoverPiece := fun i => .inr (J i)
  have hT' : (T : Set _) =
      periodicStackEnlargement n₀ a₀ b₀ Φ P pieces L R := hT
  have hPT : P ⊆ T := fun _ hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr (hsub (Finset.mem_subtype.mp hq)))
  obtain ⟨root⟩ := hc.nonempty
  have hmono := periodicPatternSupport_mono n₀ a₀ b₀ hPT
  change ((G).induce (support T : Set V)).Connected
  apply (G).induce_connected_of_patches root.val (hmono root.property)
  intro v hv
  obtain ⟨q, hq, hqv⟩ := TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ T _ |>.mp hv
  have hqT : q ∈ periodicStackEnlargement n₀ a₀ b₀ Φ P pieces L R :=
    hT' ▸ Finset.mem_coe.mpr hq
  rcases hqT with htube | hremainder
  · obtain ⟨i, hqi⟩ := Set.mem_iUnion.mp htube
    have hrow : retainedRow pieces (L : ℝ) i = J i.val := by
      have he := retainedRow_piece pieces (L : ℝ) i
      exact Sum.inr.inj he.symm
    rw [hrow] at hqi
    obtain ⟨A, hA, hAconn, x, hxA, hxP⟩ := auxiliaryGas_originalIncidenceRow_projectedTube U s
      g (J i.val) (hrows i.val).2.1 (by have := (hrows i.val).1; omega) R hR
    have hAT : A ⊆ T := by
      intro r hr
      apply Finset.mem_coe.mp
      rw [hT']
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hrow ▸ (hA ▸ Finset.mem_coe.mpr hr)⟩)
    have hvA : v ∈ support A := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ A _).mpr
      ⟨q, Finset.mem_coe.mp (hA.symm ▸ hqi), hqv⟩
    have hc' := (G).induce_union_connected hc.preconnected hAconn.preconnected ⟨x, hxP, hxA⟩
    exact ⟨_, Set.union_subset hmono (periodicPatternSupport_mono _ _ _ hAT),
      Or.inl root.property, Or.inr hvA,
      hc'.preconnected ⟨root.val, Or.inl root.property⟩ ⟨v, Or.inr hvA⟩⟩
  · have hvP : v ∈ support P := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ P _).mpr
      ⟨q, periodicRowRemainder_subset _ _ _ P pieces L (Finset.mem_coe.mp hremainder), hqv⟩
    exact ⟨_, hmono, root.property, hvP, hc.preconnected root ⟨v, hvP⟩⟩

/-- Regrouping the actual enlarged atom windows into an overlap-connected
family preserves the connectivity of their union. -/
theorem auxiliaryContactWindowFamily_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) :
    let D := auxiliaryNormalizedGasData U s t
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    let Atom := {g : D.Config // IsGroup D.ov g}
    let window : Atom → Finset Contact := fun g => Q g.val
    ∀ F : Finset Atom, ((overlapGraph window).induce (F : Set Atom)).Connected →
      ((G).induce (W (mixedFamilyPattern window F))).Connected := by
  dsimp only
  intro F hF
  exact auxiliaryContactWindowUnion_connected_of_overlap U s F _ hF
    (fun g _ => ((auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1 g.val).2.1)
    (fun g _ => auxiliaryGasEnlargedWindow_connected U s h₃ β L hL R hR t g.val g.property)

end
end TiltedIsing.Impl.RG
