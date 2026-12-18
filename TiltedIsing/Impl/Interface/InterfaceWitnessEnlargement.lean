-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessExistence
public import TiltedIsing.Impl.Interface.InterfaceInputWitnessFamily

/-! # The concrete six-class witness enlargement 

§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. An expanded component
`B` (a finite family of base interface components) with footprint `Q_B` is declared low cost when
`|Q_B| > interfaceHistoryBudget β · E_B`; it is then enlarged by the six-class witness, the periodic stack
enlargement of its three-stage row and dot cover (`InterfaceWitnessExistence`), and the overlaps of
enlarged components are regrouped.

* `InterfaceWitnessAt U β M B W`: `W` is such a witness (low cost; the output of the periodic stack
 proposition for the cover `familyPieces B`; its pattern is a member of the six-class family
 `interfaceSixClassFamily U β n Θ₁ Θ₂`; size at least `interfaceHistoryBudget β`).
* `interfaceWitnessEnlargement U β M B`: the expanded pattern `Q_B` together, if a witness exists, with
 the reference faces carried by (a chosen) witness; otherwise `Q_B`.
* `interfaceWitnessEnlargement_spec`: the four clauses 
 (containment of the pattern, equality off low cost, the added set on low cost, preservation of
 connected footprints) plus the reference-face consequence, with the existence of the witness
 proved in the admissible regime (`β ≥ β₀`, `R ≤ c · systole`, compatible components, connected
 footprint).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

local instance witnessEnlTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance witnessEnlQuotientDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- `W` is a six-class witness of the low-cost expanded component `B` at `(U, β)`. -/
def InterfaceWitnessAt {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M))
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) : Prop :=
  InterfaceExpandedComponentLowCost β M B ∧
  PeriodicStackWitnessConclusion n Θ₁ Θ₂ interfaceCoverC interfaceCoverc
      (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
      (surfacePlaquetteImage (interfaceReferenceSurface M).1) (familyTiles B) W
      (fun i : ↥(familyPieces B) => i.1) ∧
  periodicTilePattern n Θ₁ Θ₂ W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ ∧
  interfaceHistoryBudget β ≤ W.card

/-- The witness is the deterministic periodic stack enlargement of the cover (`tex` the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`] counts the pieces as in `lem:sos-stack-cover`, which records that "The cover is determined by the
history"): it is unique. -/
theorem interfaceWitnessAt_unique {C₀ : ℕ} {U : InterfacePerturbation C₀} {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {M : RootingVolumeTorusTiling n Θ₁ Θ₂} {B : Finset (InterfaceAtomOf M)}
    {W W' : Finset (PeriodicTile n Θ₁ Θ₂)} (h : InterfaceWitnessAt U β M B W)
    (h' : InterfaceWitnessAt U β M B W') : W = W' := by
  apply Finset.coe_injective
  rw [h.2.1.construction, h'.2.1.construction]

/-- The geometric enlargement of an expanded component: the expanded pattern, together with the
reference faces carried by the chosen six-class witness when one exists. -/
def interfaceWitnessEnlargement {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M)) :
    Finset (InterfaceFaceOf n Θ₁ Θ₂) :=
  if h : ∃ W, InterfaceWitnessAt U β M B W then
    interfaceExpandedComponentPattern M B ∪
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)).filter
        (InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ (Classical.choose h)))
  else interfaceExpandedComponentPattern M B

/-- The enlargement, as a value of the dependent function type used by the conditional-locality
statements. -/
def interfaceWitnessEnlargementFn : InterfaceSixClassEnlargement :=
  fun {C₀} U β {n Θ₁ Θ₂} M B => interfaceWitnessEnlargement U β M B

section Basic

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M))

/-- Clause (i): the enlargement contains the expanded pattern. -/
theorem interfaceWitnessEnlargement_cover :
    interfaceExpandedComponentPattern M B ⊆ interfaceWitnessEnlargement U β M B := by
  unfold interfaceWitnessEnlargement
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

/-- Clause (ii): off low cost the enlargement is the expanded pattern. -/
theorem interfaceWitnessEnlargement_of_not_lowCost
    (h : ¬ InterfaceExpandedComponentLowCost β M B) :
    interfaceWitnessEnlargement U β M B = interfaceExpandedComponentPattern M B := by
  unfold interfaceWitnessEnlargement
  rw [dif_neg]
  rintro ⟨W, hW⟩
  exact h hW.1

/-- When a witness exists, the enlargement is the pattern together with the reference faces carried
by a (chosen) witness. -/
theorem interfaceWitnessEnlargement_of_witness
    (h : ∃ W, InterfaceWitnessAt U β M B W) :
    ∃ W, InterfaceWitnessAt U β M B W ∧ ∀ q, q ∈ interfaceWitnessEnlargement U β M B ↔
      q ∈ interfaceExpandedComponentPattern M B ∨
        (q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
          InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) q) := by
  refine ⟨Classical.choose h, Classical.choose_spec h, fun q => ?_⟩
  unfold interfaceWitnessEnlargement
  rw [dif_pos h]
  simp [Finset.mem_union, Finset.mem_filter]

/-- The enlarged pattern consists of reference faces. -/
theorem interfaceWitnessEnlargement_subset_reference :
    ∀ q ∈ interfaceWitnessEnlargement U β M B,
      q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
  intro q hq
  have hpat : ∀ q' ∈ interfaceExpandedComponentPattern M B,
      q' ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
    fun q' h => familyPattern_subset B h
  by_cases hex : ∃ W, InterfaceWitnessAt U β M B W
  · obtain ⟨W, -, hiff⟩ := interfaceWitnessEnlargement_of_witness U β M B hex
    rcases (hiff q).mp hq with h | ⟨h, -⟩
    · exact hpat q h
    · have h' : q ∈ ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
          (interfaceReferenceSurface M) : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
          Set (InterfaceFaceOf n Θ₁ Θ₂)) := h
      rwa [interfacePositiveBudgetReferencePatch_coe] at h'
  · unfold interfaceWitnessEnlargement at hq
    rw [dif_neg hex] at hq
    exact hpat q hq

end Basic

section Connected

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M))

/-- Clause (iv): the triangle footprint of the enlarged pattern is connected whenever that of the
expanded pattern is (when a witness exists it is the triangle support of the witness, which is
connected; otherwise the enlargement is the pattern). -/
theorem interfaceWitnessEnlargement_connected
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
      ((interfaceExpandedComponentPattern M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
        Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
      ((interfaceWitnessEnlargement U β M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
        Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected := by
  by_cases hex : ∃ W, InterfaceWitnessAt U β M B W
  swap
  · unfold interfaceWitnessEnlargement
    rw [dif_neg hex]; exact hconn
  obtain ⟨W, ⟨-, hW, -, -⟩, hiff⟩ :=
    interfaceWitnessEnlargement_of_witness U β M B hex
  have hsupp : interfaceQuotientPatternTriangles
      ((interfaceWitnessEnlargement U β M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
        Set (InterfaceFaceOf n Θ₁ Θ₂)) =
      (↑(periodicPatternSupport n Θ₁ Θ₂ W) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    ext v
    rw [mem_interfaceQuotientPatternTriangles_iff, Finset.mem_coe]
    constructor
    · rintro ⟨f, hf, hvf⟩
      rcases (hiff f).mp hf with hfQ | ⟨hfR, hfc⟩
      · -- a triangle of the expanded pattern lies in the support of its tiles
        have hv : v ∈ (↑(periodicPatternSupport n Θ₁ Θ₂ (familyTiles B)) :
            Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
          rw [periodicPatternSupport_familyTiles, mem_interfaceQuotientPatternTriangles_iff]
          exact ⟨f, hfQ, hvf⟩
        have := periodicPatternSupport_mono n Θ₁ Θ₂ hW.contains (Finset.mem_coe.mp hv)
        exact this
      · have hfref : f ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
          have h' : f ∈ ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
              (interfaceReferenceSurface M) : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
              Set (InterfaceFaceOf n Θ₁ Θ₂)) := hfR
          rwa [interfacePositiveBudgetReferencePatch_coe] at h'
        exact triangles_subset_of_carried (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
          (φ := interfaceReferenceSurface M) ⟨f, hfref⟩ hW.in_tiling hfc v hvf
    · intro hv
      obtain ⟨t, htW, hvt⟩ := mem_periodicPatternSupport_iff.mp hv
      have ht := hW.in_tiling htW
      rw [← sosStackCoverTileToPeriodicTile_range (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M)] at ht
      obtain ⟨s, rfl⟩ := ht
      have hsref : s.1 ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
          (interfaceReferenceSurface M) := by
        have : (s.1 : InterfaceFaceOf n Θ₁ Θ₂) ∈ ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
            (interfaceReferenceSurface M) : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
            Set (InterfaceFaceOf n Θ₁ Θ₂)) := by
          rw [interfacePositiveBudgetReferencePatch_coe]; exact s.2
        exact Finset.mem_coe.mp this
      have hcar := carried_of_tile_mem (hφ := sosPhysicalImageReference_monotone M) s htW
      refine ⟨s.1, (hiff s.1).mpr (Or.inr ⟨hsref, hcar⟩), ?_⟩
      obtain ⟨q, hq, hqs⟩ := s.2
      rw [tileMap_eq_faceTile (hφ := sosPhysicalImageReference_monotone M) s hq hqs] at hvt
      have := (faceTriangles_iff_tileEdge (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q v).mpr hvt
      rw [hqs] at this
      exact this
  rw [hsupp]
  exact hW.connected

end Connected

/-- The reference of a physical tiling is a perfect honeycomb matching, with its torus matching. -/
theorem interface_reference_matching {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    ∃ (_ : IsPerfectHoneycombMatching (surfacePlaquetteImage (interfaceReferenceSurface M).1))
      (Mh : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)),
      ∀ e ∈ surfacePlaquetteImage (interfaceReferenceSurface M).1,
        Mh.val e.1 = edgeOrientation e.1 e.2 := by
  let φ := interfaceReferenceSurface M
  have hφ : IsMonotoneSurface φ.1 := sosPhysicalImageReference_monotone M
  let F := physicalFootprintReference φ hφ
  have hmatch := monotoneSurface_isPerfectMatching F.spin F.monotone F.ends
  have hMa : ∀ e ∈ surfacePlaquetteImage φ.1, F.matching.val e.1 = edgeOrientation e.1 e.2 := by
    simpa [F, physicalFootprintReference] using F.matching_agreement
  exact ⟨hmatch.2, F.matching, hMa⟩

section Existence

/-- **Existence of the six-class witness** (the content of clause (iii)). There is an absolute
threshold `β₀` such that for every perturbation `U`, every `β ≥ β₀`, every torus with
`historyRadius β ≤ c · systole`, and every low-cost expanded component of compatible base components
with connected footprint, a six-class witness exists: the periodic stack enlargement of the cover. -/
theorem interface_witnessAt_exists :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M)),
        InterfaceAtomsCompatible B →
        ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
          ((interfaceExpandedComponentPattern M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
            Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        InterfaceExpandedComponentLowCost β M B →
        ∃ W, InterfaceWitnessAt U β M B W := by
  obtain ⟨β₀, hβ₀⟩ := interface_periodicWitness_exists
  refine ⟨β₀, fun {C₀} U β hβ {n Θ₁ Θ₂} M B hcompat hconn hsys hlow => ?_⟩
  obtain ⟨hβpos, hex⟩ := hβ₀ β hβ
  obtain ⟨W, hW, hsize⟩ := hex M B hcompat hconn hsys hlow
  refine ⟨W, hlow, hW, ?_, hsize⟩
  let φ := interfaceReferenceSurface M
  have hφ : IsMonotoneSurface φ.1 := sosPhysicalImageReference_monotone M
  let F := physicalFootprintReference φ hφ
  have hmatch := monotoneSurface_isPerfectMatching F.spin F.monotone F.ends
  have hMa : ∀ e ∈ surfacePlaquetteImage φ.1, F.matching.val e.1 = edgeOrientation e.1 e.2 := by
    simpa [F, physicalFootprintReference] using F.matching_agreement
  have hmem := RG.PeriodicStackWitnessConclusion.mem_markedWitnessFamily_atBudget hW hsize
    interfaceCover_spec.1.le hβpos.le hmatch.2 F.matching hMa
  exact markedWitnessFamilyAtBudget_mono (interfaceCoverC_le_witnessConstantOf U) hβpos.le (interfaceHistoryBudget_nonneg β) hmem

end Existence

/-- The specification for the pair (witness family, enlargement), restricted to
the admissible regime in which a six-class witness exists. Clauses: (i) the enlargement contains the
expanded pattern; (ii) off low cost it equals the pattern; (iii) on low cost, in the admissible regime,
there is a witness `W` of the family of size at least `interfaceHistoryBudget β` meeting the pattern, and the
enlargement is the pattern together with the reference faces carried by `W`; (iv) a connected pattern
footprint gives a connected enlargement footprint. Clauses (i), (ii), (iv) hold at every
`(U, β, M, B)`; clause (iii) at `β ≥ β₀`, `historyRadius β ≤ c · systole`, for compatible base
components with connected footprint. -/
def InterfaceWitnessEnlargementSpecAdmissible (Wfam : InterfaceSixClassFamily)
    (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∃ β₀ : ℝ, ∃ c : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (B : Finset (InterfaceAtomOf M)),
    interfaceExpandedComponentPattern M B ⊆ enlarge U β M B ∧
    (¬ InterfaceExpandedComponentLowCost β M B →
      enlarge U β M B = interfaceExpandedComponentPattern M B) ∧
    (β₀ ≤ β → historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ → InterfaceAtomsCompatible B →
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
        ((interfaceExpandedComponentPattern M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
          Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected →
      InterfaceExpandedComponentLowCost β M B →
      ∃ W ∈ Wfam U β n Θ₁ Θ₂, interfaceHistoryBudget β ≤ W.card ∧
        (∃ q ∈ interfaceExpandedComponentPattern M B, InterfaceFaceCarriedBy W q) ∧
        ∀ q, q ∈ enlarge U β M B ↔
          q ∈ interfaceExpandedComponentPattern M B ∨
            (q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
              InterfaceFaceCarriedBy W q)) ∧
    (((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
        ((interfaceExpandedComponentPattern M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
          Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected →
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
        ((enlarge U β M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
          Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected)

/-- The concrete family `𝒲_n^U` and the concrete enlargement satisfy the specification: the six-class witness family and its enlargement are defined, as functions of the
perturbation `U`, `β`, the torus and the expanded component, and enjoy the specified properties in the
admissible regime. -/
theorem interfaceWitnessEnlargement_spec :
    InterfaceWitnessEnlargementSpecAdmissible @interfaceSixClassFamily
      interfaceWitnessEnlargementFn := by
  obtain ⟨β₀, hβ₀⟩ := interface_witnessAt_exists
  refine ⟨β₀, interfaceCoverc, fun {C₀} U β {n Θ₁ Θ₂} M B => ?_⟩
  refine ⟨interfaceWitnessEnlargement_cover U β M B,
    fun h => interfaceWitnessEnlargement_of_not_lowCost U β M B h, ?_,
    interfaceWitnessEnlargement_connected U β M B⟩
  intro hβ hsys hcompat hconn hlow
  have hex := hβ₀ U β hβ M B hcompat hconn hsys hlow
  obtain ⟨W, ⟨-, hW, hmem, hsize⟩, hiff⟩ :=
    interfaceWitnessEnlargement_of_witness U β M B hex
  obtain ⟨hm, Mh, hMh⟩ := interface_reference_matching M
  refine ⟨periodicTilePattern n Θ₁ Θ₂ W, hmem, ?_, ?_, hiff⟩
  · rw [periodicTilePattern_card n Θ₁ Θ₂ _ hm Mh hMh W hW.in_tiling]
    exact hsize
  · -- the pattern meets the witness: a face of the pattern has its tile in `W`
    have hpos : 0 < (interfaceExpandedComponentPattern M B).card := by
      have h0 : (0 : ℝ) ≤ interfaceHistoryBudget β * interfaceExpandedComponentExcess M B := by
        apply mul_nonneg (interfaceHistoryBudget_nonneg β)
        unfold interfaceExpandedComponentExcess
        exact Finset.sum_nonneg fun a _ => by linarith [interfaceProposedGroupEnergy_ge_two a]
      have : (0 : ℝ) < (interfaceExpandedComponentPattern M B).card := lt_of_le_of_lt h0 hlow
      exact_mod_cast this
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    let s : SosStackCoverTile n Θ₁ Θ₂ (interfaceReferenceSurface M) :=
      ⟨q, familyPattern_subset B hq⟩
    have hsT : sosStackCoverTileToPeriodicTile (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) s ∈ familyTiles B :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
    exact ⟨q, hq, carried_of_tile_mem (hφ := sosPhysicalImageReference_monotone M) s
      (hW.contains hsT)⟩

end
end TiltedIsing.Impl.Interface
end

/-!
## Statement — `interfaceWitnessEnlargement`, `interfaceWitnessEnlargement_spec` 

Source: §4 [`sec:model-grassmann`] (low-cost expanded components, six-class enlargement,
regrouping, `𝒲_n^U`), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (uses).

* `interfaceSixClassFamily U β n Θ₁ Θ₂` (`InterfaceInputWitnessFamily`) is `𝒲_n^U`: distinct quotient
 patterns of size at least `interfaceHistoryBudget β` with the six-class representation, at the fixed constant
 `12 max(c_SOS, 1, C_cover)` (the constant does
 not depend on `U`).
* `interfaceWitnessEnlargement U β M B` (a function of the perturbation, `β`, the physical tiling `M`, the
 expanded component `B`): the expanded pattern `Q_B`, plus, if a witness exists, the reference faces
 carried by a chosen witness. A witness `W` (`InterfaceWitnessAt`) is: `B` is low cost, `W` is the output
 of `prop:periodic-witness` (`PeriodicStackWitnessConclusion`) for the canonical three-stage cover
 `familyPieces B` (so `W` is the deterministic `periodicStackEnlargement` of the cover), its pattern is a member of `𝒲_n^U`, and `|W| ≥ interfaceHistoryBudget β`.
* `interfaceWitnessEnlargement_spec: InterfaceWitnessEnlargementSpecAdmissible @interfaceSixClassFamily
 interfaceWitnessEnlargementFn`: (i) `Q_B ⊆ enlargement`; (ii) not low cost ⟹ enlargement `= Q_B`;
 (iii) in the admissible regime (`β ≥ β₀`, `R ≤ c · systole`, `InterfaceAtomsCompatible B`, connected pattern
 footprint, low cost) there is `W ∈ 𝒲_n^U`, `|W| ≥ interfaceHistoryBudget β`, meeting `Q_B`, with
 `q ∈ enlargement ↔ q ∈ Q_B ∨ (q a reference face ∧ q carried by W)`; (iv) a connected pattern footprint
 gives a connected enlargement footprint (unconditionally). Unconditional extras:
 `interfaceWitnessEnlargement_subset_reference` (the enlarged pattern consists of reference faces),
 `interfaceWitnessEnlargement_connected`.

Differences from `InterfaceWitnessEnlargementSpec`: that
Prop quantifies clause (iii) over all `U β M B` with no regime, which the source's argument does not give
(the periodic witness needs `β` large, `R <= c · systole` and a connected pattern footprint, and the cover has
unbounded multiplicity for atoms with overlapping base footprints); here (iii) carries the hypotheses under which
the source's argument applies. They hold for every expanded component of a complete observation:
`interfaceAtomsCompatible_of_mem_expandedComponents` and the connectedness of expanded footprints.
Clauses (i), (ii), (iv) and the reference-face clause are unconditional, so `InterfaceEnlargementProps`
(cover, ref, conn) is obtained at every `(U, β, M)` from `interfaceWitnessEnlargement_cover`,
`interfaceWitnessEnlargement_subset_reference`, `interfaceWitnessEnlargement_connected`.
The witness is unique (`interfaceWitnessAt_unique`: `PeriodicStackWitnessConclusion.construction` says it is the
set `periodicStackEnlargement` of the canonical cover), so `Classical.choose` in the definition of the
enlargement selects the unique element and the enlargement is deterministic. NOT proved:
that every fat group and fat coefficient pattern of the perturbed model lies in `𝒲_n^U`
(the containment clause of the proof of Theorem 4.7 [`thm:history-rg-input`]).
-/
