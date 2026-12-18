-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasThinBridge
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassCover
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarkedCounts

/-! # Geometry of marked gas footprints -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The reference faces carrying a connected mark footprint have connected triangle support. -/
theorem interfaceMarkFaces_footprint_connected (x : InterfaceContactLabelOf U hn M) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (interfaceMarkFaces U hn M x) : Set _)).Connected := by
  let φ := interfaceReferenceSurface M
  let hφ := sosPhysicalImageReference_monotone M
  let F := interfaceMarkFootprint U hn M.1 M.2 φ x
  let P := interfaceMarkFaces U hn M x
  have href : (↑P : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 :=
    interfaceMarkFaces_subset_reference U hn M x
  rw [← periodicPatternSupport_faceSetTiles (hφ := hφ) href]
  apply periodicPatternSupport_connected_of_meets (interfaceMarkFootprint_connected U hn M.1 M.2 φ x)
  · intro v hv
    obtain ⟨hm, Mh, hMh⟩ := interface_reference_matching M
    obtain ⟨t, ht, hvt⟩ := exists_tile_of_perfectMatching n Θ₁ Θ₂ hm v
    rw [← sosStackCoverTileToPeriodicTile_range (φ := φ) (hφ := hφ)] at ht
    obtain ⟨s, rfl⟩ := ht
    have hvtri := (mem_tileEdge_iff_mem_triangles (hφ := hφ) s v).mp hvt
    have hs : s.1 ∈ P := by
      unfold P interfaceMarkFaces interfaceFootprintFaces
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hvtri⟩, rfl⟩
    exact mem_periodicPatternSupport_iff.mpr ⟨_, mem_faceSetTiles.mpr ⟨s, hs, rfl⟩, hvt⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_faceSetTiles.mp ht
    change s.1 ∈ interfaceFootprintFaces φ F at hs
    obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hs
    have : s' = s := Subtype.ext heq
    subst s'
    obtain ⟨v, hv, hvtri⟩ := (Finset.mem_filter.mp hs').2
    exact ⟨v, hv, (mem_tileEdge_iff_mem_triangles (hφ := hφ) s v).mpr hvtri⟩

/-- The face footprint of any overlap-connected gas group is connected. -/
theorem interfaceMarkedGas_group_footprint_connected (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : IsGroup (interfaceMarkedGasData U hn M β t).ov g) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint ((interfaceMarkedGasData U hn M β t).pattern g) : Set _)).Connected := by
  let G := interfaceMarkedGasData U hn M β t
  have hc : ∀ o ∈ g.support, ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (G.foot o) : Set _)).Connected := by
    intro o ho
    cases o with
    | inl B =>
      change ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceFaceFootprint (interfaceWitnessEnlargement U β M B.1) : Set _)).Connected
      rw [interfaceFaceFootprint_coe]
      apply interfaceWitnessEnlargement_connected
      rw [← interfaceFaceFootprint_coe]
      exact interfaceExpandedComponentPattern_footprint_connected B.1 (by rw [B.2.2.2]; simp)
    | inr m => exact interfaceMarkFaces_footprint_connected U hn M m.1
  have hgraph : ((overlapGraph G.foot).induce (g.support : Set G.Obj)).Connected := by
    have hne : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg.1
    haveI : Nonempty ↥(g.support : Set G.Obj) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    refine ⟨?_⟩
    intro a b
    have path := hg.2 a.1 a.2 b.1 b.2
    have hp : ∀ {u v : G.Obj}, Relation.ReflTransGen (SuppRel G.ov g) u v →
        ∀ (hu : u ∈ g.support) (hv : v ∈ g.support),
          ((overlapGraph G.foot).induce (g.support : Set G.Obj)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v h
      induction h with
      | refl => intro hu hv; exact SimpleGraph.Reachable.refl _
      | @tail b c hab hbc ih =>
        intro hu hv
        have hr := ih hu hbc.1
        by_cases heq : b = c
        · subst heq; exact hr
        · exact hr.trans (SimpleGraph.Adj.reachable ⟨heq, hbc.2.2⟩)
    exact hp path a.2 b.2
  have heq : G.pattern g = mixedFamilyPattern G.foot g.support := by
    ext q
    simp only [GasData.pattern, EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion]
  change ((honeycombTorus n Θ₁ Θ₂).induce (interfaceFaceFootprint (G.pattern g) : Set _)).Connected
  rw [heq]
  exact interfaceFaceFootprint_biUnion_connected g.support G.foot hc hgraph

/-- Compatible gas components have a compatible union of base atoms. -/
theorem interfaceGasUnion_atomsCompatible (𝒳 : Finset (InterfaceGasComp M))
    (h : InterfaceGasCompatible M 𝒳) : InterfaceAtomsCompatible (interfaceGasUnion M 𝒳) := by
  intro a ha b hb hab
  obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨B', hB', hbB⟩ := Finset.mem_biUnion.mp hb
  by_cases heq : B = B'
  · subst B'
    exact B.2.2.1 a haB b hbB hab
  · have hd := h B hB B' hB' heq
    rw [Set.disjoint_left]
    intro q hqa hqb
    have h1 : q ∈ interfaceExpandedComponentPattern M B.1 :=
      Finset.mem_biUnion.mpr ⟨a, haB, Finset.mem_coe.mp (interfacePerturbedExpandedPattern_contains_old a hqa)⟩
    have h2 : q ∈ interfaceExpandedComponentPattern M B'.1 :=
      Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_coe.mp (interfacePerturbedExpandedPattern_contains_old b hqb)⟩
    exact Finset.disjoint_left.mp hd h1 h2

/-- A valid gas configuration presents its pattern by its component atoms and mark faces. -/
theorem interfaceMarkedGas_pattern_as_marked (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hg : (interfaceMarkedGasData U hn M β t).Valid g) :
    (interfaceMarkedGasData U hn M β t).pattern g =
      interfaceMarkedPattern (interfaceWitnessEnlargement U β M)
        (interfaceGasUnion M g.support.toLeft)
        (g.support.toRight.biUnion (fun m => interfaceMarkFaces U hn M m.1)) := by
  have hcompat : InterfaceGasCompatible M g.support.toLeft := by
    intro B hB B' hB' hne
    exact hg.2.1 B B' (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB))
      (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB')) hne
  rw [interfaceMarkedPattern, interfaceGasUnion_expandedComponents M _ hcompat]
  ext q
  simp only [EnlargedGas.mixedFamilyPattern, GasData.pattern, Finset.mem_biUnion, Finset.mem_union,
    Finset.mem_image, Finset.mem_toLeft, Finset.mem_toRight]
  constructor
  · rintro ⟨o, ho, hq⟩
    cases o with
    | inl B => left; exact ⟨B.1, Finset.mem_image.mpr ⟨B, Finset.mem_toLeft.mpr ho, rfl⟩, hq⟩
    | inr m => right; exact ⟨m, ho, hq⟩
  · rintro (⟨B, hB, hq⟩ | ⟨m, hm, hq⟩)
    · obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
      exact ⟨Sum.inl B', Finset.mem_toLeft.mp hB', hq⟩
    · exact ⟨Sum.inr m, hm, hq⟩

/-- A valid fat gas group belongs to the six-class witness family. -/
theorem interfaceMarkedGas_fatGroup_mem_sixClassFamily :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ,
      ∀ g : (interfaceMarkedGasData U hn M β t).Config,
      (interfaceMarkedGasData U hn M β t).Valid g →
      IsGroup (interfaceMarkedGasData U hn M β t).ov g →
      ¬ interfaceGasIsThin U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) g →
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) ((interfaceMarkedGasData U hn M β t).pattern g)) ∈
          interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGroup_mem_sixClassFamily U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M hsys hsys2 t g hg hgroup hfat => ?_⟩
  let L := g.support.toRight
  let A := interfaceGasUnion M g.support.toLeft
  let F := fun m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x => interfaceMarkFaces U hn M m.1
  let mass := ∑ m ∈ L, (interfaceContactLabelMass U hn M m.1 : ℝ)
  have hcompat : InterfaceGasCompatible M g.support.toLeft := by
    intro B hB B' hB' hne
    exact hg.2.1 B B' (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB))
      (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB')) hne
  have hpat := interfaceMarkedGas_pattern_as_marked U hn M β t g hg
  have href : (↑(L.biUnion F) : Set _) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    obtain ⟨m, hm, hq⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq)
    exact interfaceMarkFaces_subset_reference U hn M m.1 (Finset.mem_coe.mpr hq)
  have hcard : ((L.biUnion F).card : ℝ) ≤ (6 * (C₀ : ℝ)) * mass := by
    calc
      ((L.biUnion F).card : ℝ) ≤ ∑ m ∈ L, ((F m).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ m ∈ L, (6 * (C₀ : ℝ)) * (interfaceContactLabelMass U hn M m.1 : ℝ) :=
        Finset.sum_le_sum fun m _ => interfaceMarkFaces_card_le U hn M m.1
      _ = _ := by rw [Finset.mul_sum]
  have hconn := interfaceMarkedGas_group_footprint_connected U hn M β t g hgroup
  rw [hpat] at hconn ⊢
  apply hβ₀ β hβ M hsys hsys2 A (interfaceGasUnion_atomsCompatible M _ hcompat)
    (L.biUnion F) mass (6 * (C₀ : ℝ)) (by positivity) href hcard hconn
  have hnot := (interfaceGasIsThin_iff_marked U hn M β t (interfaceHistoryBudget β)
    (6 * (C₀ : ℝ)) g hg).not.mp hfat
  exact lt_of_not_ge hnot

/-- Absolute activity of the fat gas groups with a given pattern. -/
def interfaceGasFatEnvelope (β t Bc c' d : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) : ℝ≥0∞ :=
  ∑' g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
    if interfaceGasIsThin U hn M β t Bc c' d g.1 then 0
    else (interfaceMarkedGasData U hn M β t).absWeight g.1

/-- The full gas envelope is the sum of its thin and fat parts. -/
theorem interfaceGas_envelope_split (β t Bc c' d : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    interfaceMarkedPatternEnvelope U hn M β t P =
      interfaceGasThinEnvelope U hn M β t Bc c' d P + interfaceGasFatEnvelope U hn M β t Bc c' d P := by
  unfold interfaceMarkedPatternEnvelope GasData.envelope interfaceGasThinEnvelope interfaceGasFatEnvelope
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro g
  split_ifs <;> simp

/-- The fat envelope is bounded by the full absolute envelope. -/
theorem interfaceGasFatEnvelope_le (β t Bc c' d : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    interfaceGasFatEnvelope U hn M β t Bc c' d P ≤ interfaceMarkedPatternEnvelope U hn M β t P := by
  rw [interfaceGas_envelope_split]
  exact le_add_left (le_refl _)

/-- The signed coefficient is controlled by the split absolute envelope. -/
theorem interfaceMarkedPatternCoefficient_le_split (β t Bc c' d : ℝ)
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    ENNReal.ofReal |interfaceMarkedPatternCoefficient U hn M β t P| ≤
      interfaceGasThinEnvelope U hn M β t Bc c' d P + interfaceGasFatEnvelope U hn M β t Bc c' d P := by
  rw [← interfaceGas_envelope_split]
  exact interfaceMarkedPatternCoefficient_le U hn M β t P

/-! ## Fat support, Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]

`interfaceGasFatEnvelope_support U` quantifies a threshold, every sufficiently large `β`,
all sectors satisfying the displayed systole inequalities, every weight temperature `t` and face pattern
`P`; nonzero fat envelope implies that `periodicTilePattern (faceSetTiles P)` belongs to
`interfaceSixClassFamily U β n Θ₁ Θ₂`. The `t` quantifier leaves geometry fixed at `β`.

Lean declaration verbatim:
```lean
theorem interfaceGasFatEnvelope_support :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ,
      ∀ P : Finset (InterfaceFaceOf n Θ₁ Θ₂),
      interfaceGasFatEnvelope U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) P) ∈ interfaceSixClassFamily U β n Θ₁ Θ₂
```
-/
/-- A pattern with nonzero fat gas envelope belongs to the six-class family. -/
theorem interfaceGasFatEnvelope_support :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ,
      ∀ P : Finset (InterfaceFaceOf n Θ₁ Θ₂),
      interfaceGasFatEnvelope U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) P) ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₀, h⟩ := interfaceMarkedGas_fatGroup_mem_sixClassFamily U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M hs hs2 t P hne => ?_⟩
  have hex : ∃ g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
      (if interfaceGasIsThin U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) g.1 then 0 else (interfaceMarkedGasData U hn M β t).absWeight g.1) ≠ 0 := by
    by_contra hnone
    apply hne
    unfold interfaceGasFatEnvelope
    calc
      _ = ∑' _g : (interfaceMarkedGasData U hn M β t).GroupsAt P, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro g
        by_contra hg
        exact hnone ⟨g, hg⟩
      _ = 0 := tsum_zero
  obtain ⟨g, hg⟩ := hex
  have hfat : ¬ interfaceGasIsThin U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
      (historyThinThreshold β) g.1 := by
    intro hthin
    simp [hthin] at hg
  have hvalid : (interfaceMarkedGasData U hn M β t).Valid g.1 := by
    by_contra hv
    apply hg
    simp [hv, GasData.absWeight, GasData.weight]
  have hmem := h β hβ hn M hs hs2 t g.1 hvalid g.2.1 hfat
  rw [g.2.2] at hmem
  exact hmem

/-! ## Rooted fat entropy, §4 [`sec:model-grassmann`]

`interfaceGasFatEnvelope_rootedCount U` supplies `c > 0`, `rate → 0`, and a temperature
threshold before `β`, the root, the finite family `T` and the size `s`; if the radius and systole
conditions hold and each member has nonzero fat envelope and contains the root, then
`((T.filter (fun P => P.card = s)).card : ℝ) ≤ Real.exp (rate β * s)` for `interfaceHistoryBudget β ≤ s`.
The gas is the corrected component/mark gas and the family includes winding patterns.

Lean declaration verbatim:
```lean
theorem interfaceGasFatEnvelope_rootedCount :
    ∃ (c : ℝ) (rate : ℝ → ℝ) (β₀ : ℝ), 0 < c ∧ c ≤ interfaceCoverc ∧
      Tendsto rate atTop (𝓝 0) ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ,
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂))),
      (∀ P ∈ T, interfaceGasFatEnvelope U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≠ 0 ∧ x ∈ interfaceFaceFootprint P) →
      ∀ s : ℕ, interfaceHistoryBudget β ≤ (s : ℝ) →
        ((T.filter (fun P => P.card = s)).card : ℝ) ≤ Real.exp (rate β * (s : ℝ))
```
-/
/-- Rooted entropy bound for patterns carrying a nonzero fat gas envelope. -/
theorem interfaceGasFatEnvelope_rootedCount :
    ∃ (c : ℝ) (rate : ℝ → ℝ) (β₀ : ℝ), 0 < c ∧ c ≤ interfaceCoverc ∧
      Tendsto rate atTop (𝓝 0) ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ,
      ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (T : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂))),
      (∀ P ∈ T, interfaceGasFatEnvelope U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≠ 0 ∧ x ∈ interfaceFaceFootprint P) →
      ∀ s : ℕ, interfaceHistoryBudget β ≤ (s : ℝ) →
        ((T.filter (fun P => P.card = s)).card : ℝ) ≤ Real.exp (rate β * (s : ℝ)) := by
  obtain ⟨c, rate, β₀, hc, hcc, hrate, hcount⟩ := interfaceMarkedFatPatternCount_le U
  refine ⟨c, rate, β₀, hc, hcc, hrate, fun β hβ n Θ₁ Θ₂ hn M hs hs2 t x T hT s hs' => ?_⟩
  apply hcount β hβ M hs hs2
    (fun m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x => interfaceMarkFaces U hn M m.1)
    (fun m => interfaceContactLabelMass U hn M m.1) (6 * (C₀ : ℝ)) (by positivity)
    (fun m => interfaceMarkFaces_subset_reference U hn M m.1)
    (fun m => interfaceMarkFaces_card_le U hn M m.1) x T ?_ s hs'
  intro P hP
  have hex : ∃ g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
      (if interfaceGasIsThin U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) g.1 then 0 else (interfaceMarkedGasData U hn M β t).absWeight g.1) ≠ 0 := by
    by_contra hnone
    apply (hT P hP).1
    unfold interfaceGasFatEnvelope
    calc
      _ = ∑' _g : (interfaceMarkedGasData U hn M β t).GroupsAt P, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro g
        by_contra hg
        exact hnone ⟨g, hg⟩
      _ = 0 := tsum_zero
  obtain ⟨g, hg⟩ := hex
  have hfat : ¬ interfaceGasIsThin U hn M β t (interfaceHistoryBudget β) (6 * (C₀ : ℝ))
      (historyThinThreshold β) g.1 := by intro hthin; simp [hthin] at hg
  have hvalid : (interfaceMarkedGasData U hn M β t).Valid g.1 := by
    by_contra hv
    apply hg
    simp [hv, GasData.absWeight, GasData.weight]
  have hcompat : InterfaceGasCompatible M g.1.support.toLeft := by
    intro B hB B' hB' hne
    exact hvalid.2.1 B B' (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB))
      (Finsupp.mem_support_iff.mp (Finset.mem_toLeft.mp hB')) hne
  refine ⟨interfaceGasUnion M g.1.support.toLeft, g.1.support.toRight,
    interfaceGasUnion_atomsCompatible M _ hcompat, ?_, ?_, ?_, (hT P hP).2⟩
  · exact (interfaceMarkedGas_pattern_as_marked U hn M β t g.1 hvalid).symm.trans g.2.2
  · rw [← g.2.2]
    exact interfaceMarkedGas_group_footprint_connected U hn M β t g.1 g.2.1
  · exact (interfaceGasIsThin_iff_marked U hn M β t (interfaceHistoryBudget β)
      (6 * (C₀ : ℝ)) g.1 hvalid).not.mp hfat

end
end TiltedIsing.Impl.Interface
