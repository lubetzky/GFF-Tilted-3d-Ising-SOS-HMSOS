-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedPolynomial
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockConnectivity
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryExpandedConnectivity
import TiltedIsing.Impl.Interface.ConnectedCarrierUnion
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorConnectedWindows
import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity
import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentation

/-! # Connected raw windows of the revised auxiliary gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "n₀" => InterfaceMatchingSector.n (U.sectorEquiv s)
local notation "a₀" => InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)
local notation "b₀" => InterfaceMatchingSector.Θ₂ (U.sectorEquiv s)
local notation "G" => honeycombTorus n₀ a₀ b₀
local notation "Λ" => diagonalLattice n₀ a₀ b₀
local notation "π" => quotientHex Λ
local notation "Contact" => U.family.Plaquette (some s)
local notation "W" => auxiliaryContactWindowTriangleSupport U s

private theorem auxiliaryContactWindowTriangles_image_of_reference
    (V : Set OrientedReferenceFace) (hW : V ⊆ orientedReferenceFaces (auxiliaryReference S₀))
    (A : Finset (CylOrientedFace (auxiliaryPeriodMap S₀)))
    (hA : (A : Set _) = cylOrientedFace (auxiliaryPeriodMap S₀) '' V) :
    auxiliaryContactWindowTriangleSupport U s (auxiliaryWindowContactFaces U s A) =
      π '' projectedFootprintTriangleSupport V := by
  let e := U.auxiliaryPlaquetteEquiv s
  have hr (q : OrientedReferenceFace) (hq : q ∈ V) :
      e.symm (interfaceCylinderPlaquetteProjection S₀ q.1) ∈ Ref := by
    apply (auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite S₀) _).mpr
    exact ⟨q.1, (hW hq).1, (e.apply_symm_apply _).symm⟩
  have hm (q : OrientedReferenceFace) (hq : q ∈ V) (v : QuotientHexVertex Λ) :
      v ∈ periodicTileEdge _ _ _ (auxiliaryContactReferenceTile U s
        ⟨e.symm (interfaceCylinderPlaquetteProjection S₀ q.1), hr q hq⟩) ↔
        v ∈ π '' projectedPlaquetteTriangles q.1 := by
    obtain ⟨_, hplaquette⟩ := orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) q (hW hq)
    rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hplaquette _
      (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
    simp [projectedPlaquetteTriangles, Sym2.mem_iff]
  ext v
  rw [mem_auxiliaryContactWindowTriangleSupport_iff]
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain ⟨r, hAr, he⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, rfl⟩ := hA ▸ Finset.mem_coe.mpr hAr
    have hcode : (⟨e.symm (interfaceCylinderPlaquetteProjection S₀ q.1), hr q hq⟩ : ↥Ref) = p :=
      Subtype.ext he
    obtain ⟨x, hx, rfl⟩ := (hm q hq v).mp (hcode.symm ▸ hv)
    exact ⟨x, ⟨q, hq, by simpa [projectedPlaquetteTriangles] using hx⟩, rfl⟩
  · rintro ⟨x, ⟨q, hq, hx⟩, rfl⟩
    refine ⟨⟨_, hr q hq⟩, ?_, (hm q hq _).mpr ⟨x, by simpa [projectedPlaquetteTriangles] using hx, rfl⟩⟩
    apply Finset.mem_image.mpr
    exact ⟨cylOrientedFace (auxiliaryPeriodMap S₀) q,
      Finset.mem_coe.mp (hA.symm ▸ Set.mem_image_of_mem _ hq), rfl⟩

/-- Every actual normalized history block covers a connected set of quotient triangles. -/
theorem auxiliaryLiftFirstNormalizedBlockFootprint_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (B : AuxiliaryLiftFirstNormalizedBlock S₀) :
    ((G).induce (auxiliaryContactWindowTriangleSupport U s
      (auxiliaryLiftFirstNormalizedBlockFootprint U s B))).Connected := by
  let X := B.val
  let E := auxiliaryLiftFirstExpandedFootprint X
  let A := AuxiliaryLiftFirstBaseComponent X
  let H := (overlapGraph E).induce (Finset.univ : Finset A)
  have hH : H.Connected := ((auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).2.1
    _ (B.property.symm ▸ Finset.mem_singleton_self Finset.univ)).2
  let P (j : ↥(↑(Finset.univ : Finset A) : Set A)) :=
    auxiliaryContactWindowTriangleSupport U s (auxiliaryWindowContactFaces U s (E j.val))
  have hP (j : ↥(↑(Finset.univ : Finset A) : Set A)) : ((G).induce (P j)).Connected := by
    unfold P
    rw [auxiliaryContactWindowTriangles_image_of_reference U s
      (cylLiftFirstInterfaceExpandedFootprint X.history j.val) (fun _ hq => hq.1) (E j.val)
      (Set.Finite.coe_toFinset _)]
    exact auxiliaryLiftFirstExpandedBaseFootprint_projected_connected X h₃ j.val
  have hE {a b : ↥(↑(Finset.univ : Finset A) : Set A)} (hab : H.Adj a b) :
      ((G).induce (P a ∪ P b)).Connected := by
    obtain ⟨r, ha, hb⟩ := Finset.not_disjoint_iff.mp hab.2
    let p : Contact := (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S₀ r.1)
    have hpa : p ∈ auxiliaryWindowContactFaces U s (E a.val) := Finset.mem_image_of_mem _ ha
    have hpb : p ∈ auxiliaryWindowContactFaces U s (E b.val) := Finset.mem_image_of_mem _ hb
    have href : p ∈ Ref := auxiliaryLiftFirstExpandedFaces_contact_subset U s X
      (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a.val, a.property, ha⟩))
    let q : ↥Ref := ⟨p, href⟩
    let v := (auxiliaryContactReferenceTile U s q).1
    have hv : v ∈ periodicTileEdge _ _ _ (auxiliaryContactReferenceTile U s q) := by
      simp [v, periodicTileEdge, Sym2.mem_iff]
    exact (G).induce_union_connected (hP a).preconnected (hP b).preconnected
      ⟨v, (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr ⟨q, hpa, hv⟩,
        (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr ⟨q, hpb, hv⟩⟩
  have he : (⋃ a, P a) = auxiliaryContactWindowTriangleSupport U s
      (auxiliaryLiftFirstNormalizedBlockFootprint U s B) := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv
      obtain ⟨q, hq, hv⟩ := (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mp ha
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hq
      exact (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
        ⟨q, Finset.mem_image.mpr ⟨r, Finset.mem_biUnion.mpr ⟨a.val, a.property, hr⟩, he⟩, hv⟩
    · intro hv
      obtain ⟨q, hq, hv⟩ := (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mp hv
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hq
      obtain ⟨a, ha, har⟩ := Finset.mem_biUnion.mp hr
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩,
        (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
          ⟨q, Finset.mem_image.mpr ⟨r, har, he⟩, hv⟩⟩
  rw [← he]
  exact carrierUnion_connected_of_edgeUnions H G P hH hP hE

private theorem auxiliaryLiftFirstNormalizedObject_connected_of_active
    (h₃ : AuxiliarySectorVerticalActive S₀) (t : ℝ) (o : (auxiliaryLiftFirstNormalizedGasData U s t).Obj) :
    ((G).induce (W ((auxiliaryLiftFirstNormalizedGasData U s t).foot o))).Connected := by
  rcases o with B | ⟨m, decoration⟩
  · exact auxiliaryLiftFirstNormalizedBlockFootprint_connected U s h₃ B
  · let label := Sum.elim (fun a : AuxiliaryReferenceMark U s => a.1) id m
    suffices he : (auxiliaryLiftFirstNormalizedGasData U s t).foot (Sum.inr ⟨m, decoration⟩) =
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
theorem auxiliaryLiftFirstGasGroup_pattern_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (t : ℝ) (a : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (ha : IsGroup (auxiliaryLiftFirstNormalizedGasData U s t).ov a) :
    ((G).induce (W ((auxiliaryLiftFirstNormalizedGasData U s t).pattern a))).Connected := by
  let D := auxiliaryLiftFirstNormalizedGasData U s t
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
    (fun _ ha' _ hp => auxiliaryLiftFirstNormalizedGas_pattern_subset U s t a
      (Finset.mem_biUnion.mpr ⟨_, ha', hp⟩))
    (fun x _ => auxiliaryLiftFirstNormalizedObject_connected_of_active U s h₃ t x)

private theorem retainedRow_tile_mem_raw (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) (L : ℕ)
    (i : AuxiliaryLiftFirstLongSlots U s t g L) (J : StraightRow)
    (f : Fin J.length ↪ ↥Ref) (hJ : AuxiliaryLiftFirstRowReadsSlot U s t g L i J f)
    (k : Fin J.length) :
    projectPeriodicTile n₀ a₀ b₀ (J.tile k.val) ∈ auxiliaryLiftFirstGasPatternTiles U s t g := by
  have hk : (f k).val ∈ auxiliaryOldIncidenceContact U s '' auxiliaryLiftFirstRetainedSlot
      i.1.val.val i.2.1 i.2.2.val := hJ.2.1.symm ▸ ⟨k, rfl⟩
  obtain ⟨q, hq, he⟩ := hk
  have hqe := auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded i.1.val.val i.2.1 hq.1
  have hp : (f k).val ∈ (auxiliaryLiftFirstNormalizedGasData U s t).pattern g :=
    Finset.mem_biUnion.mpr ⟨Sum.inl i.1.val, Finset.mem_preimage.mp i.1.property,
      he ▸ Finset.mem_image_of_mem _ hqe⟩
  rw [← hJ.2.2 k]
  exact Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hp)

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). The actual enlargement of
-- each raw overlap group has connected triangle support. The high-cost
-- branch uses the raw pattern. Each tube in the other branch meets it.
theorem auxiliaryLiftFirstGasEnlargedWindow_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : IsGroup (auxiliaryLiftFirstNormalizedGasData U s t).ov g) :
    ((G).induce (W (auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g))).Connected := by
  let D := auxiliaryLiftFirstNormalizedGasData U s t
  let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g
  let T := (Q.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)
  let raw := auxiliaryLiftFirstGasPatternTiles U s t g
  let support := periodicPatternSupport n₀ a₀ b₀
  let Φ := surfacePlaquetteImage (auxiliaryReference S₀)
  have hc : ((G).induce (support raw : Set _)).Connected :=
    auxiliaryLiftFirstGasGroup_pattern_connected U s h₃ t g hg
  obtain ⟨hsub, href, hhigh, hlow⟩ :=
    (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec
  by_cases h : (D.pattern g).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g
  · change ((G).induce (W Q)).Connected
    rw [show Q = D.pattern g from hhigh h]
    exact hc
  obtain ⟨hI, J, f, hrows, hT⟩ := hlow (lt_of_not_ge h)
  let : Fintype (AuxiliaryLiftFirstLongSlots U s t g L) := hI
  let pieces : AuxiliaryLiftFirstLongSlots U s t g L → StackCoverPiece := fun i => .inr (J i)
  have hT' : (T : Set _) = periodicStackEnlargement n₀ a₀ b₀ Φ raw pieces L R := hT
  have hPT : raw ⊆ T := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr (hsub (Finset.mem_subtype.mp hp)))
  obtain ⟨root⟩ := hc.nonempty
  have hmono := periodicPatternSupport_mono n₀ a₀ b₀ hPT
  change ((G).induce (support T : Set _)).Connected
  apply (G).induce_connected_of_patches root.val (hmono root.property)
  intro v hv
  obtain ⟨q, hq, hqv⟩ := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ T _).mp hv
  have hqT : q ∈ periodicStackEnlargement n₀ a₀ b₀ Φ raw pieces L R :=
    hT' ▸ Finset.mem_coe.mpr hq
  rcases hqT with htube | hrem
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp htube
    have hrow : retainedRow pieces (L : ℝ) i = J i.val :=
      (Sum.inr.inj (retainedRow_piece pieces (L : ℝ) i)).symm
    rw [hrow] at hi
    let j := J i.val
    have hlen : 0 < j.length := by
      change 0 < (J i.val).length
      rw [(hrows i.val).1.1]
      exact (show 0 < L by omega).trans_le i.val.2.2.property
    let F := projectedTube_finite n₀ a₀ b₀ Φ (auxiliaryMatchingSurface_perfect S₀) j hR
    let A := F.toFinset
    have hA := projectedTube_connected n₀ a₀ b₀ Φ (auxiliaryMatchingSurface_perfect S₀) j hlen hR
    have hAT : A ⊆ T := by
      intro q hq
      apply Finset.mem_coe.mp
      rw [hT']
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, hrow ▸ F.mem_toFinset.mp hq⟩)
    let q₀ := projectPeriodicTile n₀ a₀ b₀ (j.tile 0)
    have hq₀raw : q₀ ∈ raw :=
      retainedRow_tile_mem_raw U s t g L i.val j (f i.val) (hrows i.val).1 ⟨0, hlen⟩
    have hq₀A : q₀ ∈ A := F.mem_toFinset.mpr
      ⟨j.tile 0, j.tiles_subset_straightTube Φ (hrows i.val).2.1 hR
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hlen, rfl⟩), rfl⟩
    have hx := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ raw q₀.1).mpr
      ⟨q₀, hq₀raw, Or.inl rfl⟩
    have hy := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ A q₀.1).mpr
      ⟨q₀, hq₀A, Or.inl rfl⟩
    have hvA : v ∈ support A := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ A _).mpr
      ⟨q, F.mem_toFinset.mpr hi, hqv⟩
    have hconn := (G).induce_union_connected hc.preconnected hA.preconnected ⟨q₀.1, hx, hy⟩
    exact ⟨_, Set.union_subset hmono (periodicPatternSupport_mono _ _ _ hAT),
      Or.inl root.property, Or.inr hvA,
      hconn.preconnected ⟨root.val, Or.inl root.property⟩ ⟨v, Or.inr hvA⟩⟩
  · have hvRaw : v ∈ support raw := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ raw _).mpr
      ⟨q, periodicRowRemainder_subset _ _ _ raw pieces L (Finset.mem_coe.mp hrem), hqv⟩
    exact ⟨_, hmono, root.property, hvRaw, hc.preconnected root ⟨v, hvRaw⟩⟩

/-- The union of the windows in an exact final overlap group has connected
triangle support. -/
theorem auxiliaryLiftFirstContactWindowFamily_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) :
    let D := auxiliaryLiftFirstNormalizedGasData U s t
    let Atom := {g : D.Config // IsGroup D.ov g}
    let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
    ∀ F : Finset Atom, ((overlapGraph window).induce (F : Set Atom)).Connected →
      ((G).induce (W (mixedFamilyPattern window F))).Connected := by
  intro D Atom window F hF
  exact auxiliaryContactWindowUnion_connected_of_overlap U s F window hF
    (fun g _ => (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g.val L hL R hR).choose_spec.2.1)
    (fun g _ => auxiliaryLiftFirstGasEnlargedWindow_connected U s h₃ t β L hL R hR g.val g.property)

end
end TiltedIsing.Impl.RG
