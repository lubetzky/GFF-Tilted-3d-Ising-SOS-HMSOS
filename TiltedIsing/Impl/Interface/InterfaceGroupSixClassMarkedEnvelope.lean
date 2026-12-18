-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarkedGroup
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsMarks

/-! # The marked labelled terms of the interface coefficients and their containment in `𝒲_n^U`

The proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (`st:interface-completion-gas`, `st:interface-completion-geometry`)
and §4 [`sec:model-grassmann`] (the proof of Theorem 4.7 [`thm:history-rg-input`]; the proof of `thm:history-rg-input`, where `lem:marked-union-envelopes` "applies to the absolute envelopes for the stated family at each depth, including noncontractible unions").

A *marked term at the pattern `P`* is a compatible family `A` of base components together with a finite set
`L` of contact marks, such that the enlarged patterns of the expanded components of `A` and the reference
faces carried by the marks (`interfaceFootprintFaces` of the mark footprints, of size at most `6 C₀ m_X`:
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) have union `P` with connected footprint (a group is a connected component of the overlap graph of
components and marks, Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).  Its cost is `H = E + M` (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]); the mark carriers are part of
the footprint.  Marks count as high-cost base groups of their own.  The term is `thin` when the size `q` of
its high-cost base groups reaches `d_β |P|` (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]); otherwise `fat`.

This file defines the index set of the terms, the `thin` label and the envelopes (sums of the weights of the
terms), and proves the containment: a pattern carrying a nonzero `fat` envelope belongs to `𝒲_n^U`
(`interfaceMarkedFat_support_mem_sixClassFamily`), at the same fixed constant as the mark-free fat groups.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Footprint

variable {n Θ₁ Θ₂ : ℕ+}

/-- The reference faces whose triangle pair meets the triangle footprint `F` of a mark: the faces of the
interface carrying the mark (each triangle of `F` lies in a reference tile). -/
def interfaceFootprintFaces (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (F : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) : Finset (InterfaceFaceOf n Θ₁ Θ₂) :=
  ((Finset.univ : Finset (SosStackCoverTile n Θ₁ Θ₂ φ)).filter
    (fun s => ∃ t ∈ F, t ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      s.1.1)).image Subtype.val

theorem interfaceFootprintFaces_subset_reference (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (F : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    (↑(interfaceFootprintFaces φ F) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  intro f hf
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
  exact s.2

/-- A mark footprint carries at most as many faces as it has triangles (distinct reference faces have
disjoint triangle pairs). -/
theorem interfaceFootprintFaces_card_le (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (F : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    (interfaceFootprintFaces φ F).card ≤ F.card := by
  unfold interfaceFootprintFaces
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  refine Finset.card_le_card_of_forall_subsingleton
    (fun (s : SosStackCoverTile n Θ₁ Θ₂ φ) (t : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =>
      t ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) s.1.1) ?_ ?_
  · intro s hs
    obtain ⟨t, ht, hts⟩ := (Finset.mem_filter.mp hs).2
    exact ⟨t, ht, hts⟩
  · intro t _ s hs s' hs'
    by_cases hne : s = s'
    · exact hne
    · exact (Finset.disjoint_left.mp
        (interfaceReferenceFaces_triangles_disjoint hφ s.2 s'.2
          (fun h => hne (Subtype.ext h))) hs.2 hs'.2).elim

end Footprint

section Terms

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {Λ : Type*}

/-- The marked terms with total pattern `P` and label `select`: a compatible family `A` of base components
and a finite set `L` of marks (carried by the reference faces `mfaces`), whose union pattern
`interfaceMarkedPattern` is `P` with connected footprint (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
abbrev InterfaceMarkedTermsAtPattern
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (mfaces : Λ → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (P : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (select : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) → Finset Λ → Prop) :=
  {p : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) × Finset Λ //
    InterfaceAtomsCompatible p.1 ∧
    interfaceMarkedPattern enlarge p.1 (p.2.biUnion mfaces) = P ∧
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected ∧
    select p.1 p.2}

/-- The `thin` label of a marked term (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]): the size of the high-cost base groups, the
high-cost expanded components at `B` and the mark carriers `c · M` (each mark is a high-cost base group of
its own: `|mfoot| ≤ c m`), reaches `d_β |P|`. -/
def interfaceMarkedIsThin (β B c : ℝ)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (mfaces : Λ → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (mass : Λ → ℕ) (A : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (L : Finset Λ) :
    Prop :=
  historyThinThreshold β * (interfaceMarkedPattern enlarge A (L.biUnion mfaces)).card ≤
    interfacePerturbedHighCostMass B (interfacePerturbedExpandedComponents A) +
      c * ∑ y ∈ L, (mass y : ℝ)

/-- The envelope at the pattern `P` of the marked terms with label `select`: the sum of their weights
`e^{-tE(A)} ∏_{y ∈ L} w(y)`, with `E(A)` the total excess of the base components of `A` and `w` the
nonnegative absolute weight of a mark (§4 [`sec:model-grassmann`]: "after summing all internal labels absolutely"). The sum is in `ℝ≥0∞`, so it has no junk value. -/
def interfaceMarkedTermEnvelope (t : ℝ) (w : Λ → ℝ≥0∞)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (mfaces : Λ → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (P : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (select : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) → Finset Λ → Prop) : ℝ≥0∞ :=
  ∑' G : InterfaceMarkedTermsAtPattern enlarge mfaces P select,
    interfaceCompatibleComponentCollectionWeight t G.1.1 * ∏ y ∈ G.1.2, w y

end Terms

/-- **Containment (generic marks)** (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]): at the concrete enlargement, a pattern `Q`
with a nonzero envelope over any family `sel` of non-`thin` marked terms (for instance the terms whose marks
are attached to the reference or to the changed faces: `sel` may carry any further restriction) has `interfaceHistoryBudget β ≤ |Q|` and its tile pattern is a
member of `𝒲_n^U`, whatever the (abstract) marks `mfaces`, `mass` with `|mfaces y| ≤ c · mass y` (and
`mfaces y` consisting of reference faces). -/
theorem interfaceMarkedFat_support_mem_sixClassFamily {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ {Λ : Type} (mfaces : Λ → Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (mass : Λ → ℕ) (c : ℝ), 0 ≤ c →
      (∀ y, (↑(mfaces y) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1) →
      (∀ y, ((mfaces y).card : ℝ) ≤ c * (mass y : ℝ)) → ∀ (t : ℝ) (w : Λ → ℝ≥0∞)
      (sel : Finset (InterfaceAtomOf M) → Finset Λ → Prop),
      (∀ A L, sel A L → ¬ interfaceMarkedIsThin β (interfaceHistoryBudget β) c
          (interfaceWitnessEnlargement U β M) mfaces mass A L) →
      ∀ (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      interfaceMarkedTermEnvelope (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) t w (interfaceWitnessEnlargement U β M) mfaces Q
        sel ≠ 0 →
      interfaceHistoryBudget β ≤ Q.card ∧
      periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) Q) ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₁, hmem⟩ := interfaceMarkedGroup_mem_sixClassFamily U
  obtain ⟨β₂, hpres⟩ := interfaceMarkedGroup_presentation U
  refine ⟨max β₁ β₂, fun β hβ n Θ₁ Θ₂ M hs hs2 Λ mfaces mass c hc0 hmref hmcard t w sel hsel Q hne => ?_⟩
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans hβ
  have hnonempty : Nonempty (InterfaceMarkedTermsAtPattern
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (interfaceWitnessEnlargement U β M) mfaces Q sel) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (by unfold interfaceMarkedTermEnvelope; exact tsum_empty)
  obtain ⟨⟨⟨A, L⟩, hA, hP, hconn, hfat⟩⟩ := hnonempty
  have hMkref : (↑(L.biUnion mfaces) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq)
    exact hmref y (Finset.mem_coe.mpr hy)
  have hMkcard : ((L.biUnion mfaces).card : ℝ) ≤ c * ∑ y ∈ L, (mass y : ℝ) := by
    have h1 : ((L.biUnion mfaces).card : ℝ) ≤ ∑ y ∈ L, ((mfaces y).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => hmcard y
  have hlabel : interfacePerturbedHighCostMass (interfaceHistoryBudget β)
        (interfacePerturbedExpandedComponents A) + c * ∑ y ∈ L, (mass y : ℝ) <
      historyThinThreshold β * (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A
        (L.biUnion mfaces)).card := by
    have hfat' := hsel _ _ hfat
    unfold interfaceMarkedIsThin at hfat'
    exact not_le.mp hfat'
  have hconn' : ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A
        (L.biUnion mfaces)) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
    rw [hP]; exact hconn
  have h1 := hmem β hβ1 M hs hs2 A hA (L.biUnion mfaces) _ c hc0 hMkref hMkcard hconn' hlabel
  have h2 := (hpres β hβ2 M hs hs2 A hA (L.biUnion mfaces) _ c hc0 hMkref hMkcard hconn'
    hlabel).1
  rw [hP] at h1 h2
  have hE := interfaceWitnessEnlargement_props U β M
  have href : (↑Q : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    rw [← hP] at hq
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with h | h
    · exact interfaceGroupPattern_mem_reference hE _ h
    · exact hMkref (Finset.mem_coe.mpr h)
  rw [faceSetTiles_card href] at h2
  exact ⟨h2, h1⟩

/-- **Fatness of the supports of the `fat` marked envelope** (Definition 4.4 [`def:rg-witness`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]): a pattern `Q` with a nonzero envelope over non-`thin` marked terms is
`(70/R + 32 δ, R/2)`-`fat` with `R = historyRadius β` and `δ = d_β + 2 C L/B` (the geometric error of
`PeriodicSixUnionPresentation.isFatTorus`), whatever the marks. -/
theorem interfaceMarkedFat_support_isFat {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ {Λ : Type} (mfaces : Λ → Finset (InterfaceFaceOf n Θ₁ Θ₂))
      (mass : Λ → ℕ) (c : ℝ), 0 ≤ c →
      (∀ y, (↑(mfaces y) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1) →
      (∀ y, ((mfaces y).card : ℝ) ≤ c * (mass y : ℝ)) → ∀ (t : ℝ) (w : Λ → ℝ≥0∞)
      (sel : Finset (InterfaceAtomOf M) → Finset Λ → Prop),
      (∀ A L, sel A L → ¬ interfaceMarkedIsThin β (interfaceHistoryBudget β) c
          (interfaceWitnessEnlargement U β M) mfaces mass A L) →
      ∀ (Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      interfaceMarkedTermEnvelope (φ := interfaceReferenceSurface M)
        (hφ := sosPhysicalImageReference_monotone M) t w (interfaceWitnessEnlargement U β M) mfaces Q
        sel ≠ 0 →
      ∃ ε r : {x : ℝ // 0 < x},
        IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ (faceSetTiles
          (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q) : Set _) ε r ∧
        ε.1 = 70 / historyRadius β + 32 * (historyThinThreshold β +
          2 * (interfaceCoverC * historyLength β / interfaceHistoryBudget β)) ∧
        r.1 = historyRadius β / 2 := by
  obtain ⟨β₂, hpres⟩ := interfaceMarkedGroup_presentation U
  obtain ⟨hC, hc, -⟩ := interfaceCover_spec
  obtain ⟨β₃, h3⟩ := Filter.eventually_atTop.mp (historyScales interfaceCoverC hC)
  refine ⟨max β₂ β₃, fun β hβ n Θ₁ Θ₂ M hs hs2 Λ mfaces mass c hc0 hmref hmcard t w sel hsel Q
    hne => ?_⟩
  have hβ2 : β₂ ≤ β := (le_max_left _ _).trans hβ
  have hβ3 : β₃ ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hβpos, -, -, -, -, hR, hL, hB⟩ := h3 β hβ3
  have hnonempty : Nonempty (InterfaceMarkedTermsAtPattern
      (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      (interfaceWitnessEnlargement U β M) mfaces Q sel) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (by unfold interfaceMarkedTermEnvelope; exact tsum_empty)
  obtain ⟨⟨⟨A, L⟩, hA, hP, hconn, hfat⟩⟩ := hnonempty
  have hMkref : (↑(L.biUnion mfaces) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq)
    exact hmref y (Finset.mem_coe.mpr hy)
  have hMkcard : ((L.biUnion mfaces).card : ℝ) ≤ c * ∑ y ∈ L, (mass y : ℝ) := by
    have h1 : ((L.biUnion mfaces).card : ℝ) ≤ ∑ y ∈ L, ((mfaces y).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => hmcard y
  have hlabel : interfacePerturbedHighCostMass (interfaceHistoryBudget β)
        (interfacePerturbedExpandedComponents A) + c * ∑ y ∈ L, (mass y : ℝ) <
      historyThinThreshold β * (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A
        (L.biUnion mfaces)).card := by
    have hfat' := hsel _ _ hfat
    unfold interfaceMarkedIsThin at hfat'
    exact not_le.mp hfat'
  have hconn' : ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (interfaceMarkedPattern (interfaceWitnessEnlargement U β M) A
        (L.biUnion mfaces)) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
    rw [hP]; exact hconn
  obtain ⟨hsize, hroots⟩ := hpres β hβ2 M hs hs2 A hA (L.biUnion mfaces) _ c hc0 hMkref hMkcard
    hconn' hlabel
  rw [hP] at hsize hroots
  set P := faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) Q with hPdef
  have hPne : P.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < interfaceHistoryBudget β := interfaceHistoryBudget_pos hβpos
    exact_mod_cast this.trans_le hsize
  obtain ⟨t0, ht0⟩ := hPne
  have hroot : t0.1 ∈ periodicPatternSupport n Θ₁ Θ₂ P :=
    mem_periodicPatternSupport_iff.mpr ⟨t0, ht0, by simp [periodicTileEdge]⟩
  obtain ⟨p, hp⟩ := hroots t0.1 hroot
  have hLpos : 0 < historyLength β := by
    have : 0 < interfaceCoverC * historyRadius β ^ 2 :=
      mul_pos hC (by have : (2:ℝ) ≤ historyRadius β := hR; positivity)
    linarith
  have hBpos : 0 < interfaceHistoryBudget β := by
    have : 0 < interfaceCoverC * historyLength β := mul_pos hC hLpos
    linarith
  have hd0 : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβpos.le _
  have hδ : 0 ≤ historyThinThreshold β +
      2 * (interfaceCoverC * historyLength β / interfaceHistoryBudget β) := by positivity
  have hfatT := p.isFatTorus hR hδ
  rw [hp] at hfatT
  exact ⟨_, _, hfatT, rfl, rfl⟩

/-- The geometric error `ε_β = 70/R + 32 (d_β + 2 C L/B)` of the fatness of the `fat` marked supports tends
to zero (`R = ⌈β^{1/100}⌉ → ∞`, `d_β = β^{-1/10} → 0`, `L/B ≤ 2 β^{-2/5} → 0`). -/
theorem interfaceMarkedFatEpsilon_tendsto :
    Tendsto (fun β : ℝ => 70 / historyRadius β + 32 * (historyThinThreshold β +
      2 * (interfaceCoverC * historyLength β / interfaceHistoryBudget β))) atTop (𝓝 0) := by
  obtain ⟨hC, -, -⟩ := interfaceCover_spec
  have hev := historyScales interfaceCoverC hC
  have hR : Tendsto historyRadius atTop atTop := by
    have : Tendsto (fun β : ℝ => β ^ (1 / 100 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    refine tendsto_atTop_mono' _ ?_ this
    filter_upwards [hev] with β hβ
    rw [hβ.2.2.1]
    exact Nat.le_ceil _
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) := by
    have : Tendsto (fun β : ℝ => β ^ (-(1 / 10) : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    refine this.congr' ?_
    filter_upwards [hev] with β hβ
    rw [hβ.2.2.2.2.1]
  have hLB : Tendsto (fun β : ℝ => historyLength β / interfaceHistoryBudget β) atTop (𝓝 0) := by
    have h0 : Tendsto (fun β : ℝ => 2 * β ^ (-(2 / 5) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [hev] with β hβ
      have hB : 0 < interfaceHistoryBudget β := by
        exact interfaceHistoryBudget_pos hβ.1
      have hL : 0 ≤ historyLength β := by
        rw [hβ.2.2.2.1]; positivity
      positivity
    · filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with β hβ h1
      have hβpos : 0 < β := hβ.1
      have hBge : β ^ (1 / 2 : ℝ) ≤ interfaceHistoryBudget β := by
        apply le_trans _ (historyBudget_le_interfaceHistoryBudget β)
        rw [hβ.2.1, ← Real.sqrt_eq_rpow]
        exact Nat.le_ceil _
      have hBpos : 0 < β ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβpos _
      have hL1 : 1 ≤ β ^ (1 / 10 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      have hLle : historyLength β ≤ 2 * β ^ (1 / 10 : ℝ) := by
        rw [hβ.2.2.2.1]
        have := Nat.ceil_lt_add_one (Real.rpow_nonneg hβpos.le (1 / 10 : ℝ))
        linarith
      have hexp : β ^ (-(2 / 5) : ℝ) = β ^ (1 / 10 : ℝ) / β ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hβpos]; norm_num
      rw [hexp, ← mul_div_assoc]
      exact div_le_div₀ (by positivity) hLle hBpos hBge
  have h70 : Tendsto (fun β : ℝ => 70 / historyRadius β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  have := h70.add ((hd.add ((hLB.const_mul interfaceCoverC).const_mul 2)).const_mul 32)
  simpa [mul_div_assoc] using this

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceMarkedFat_support_mem_sixClassFamily` (containment, generic marks)

Source: §4 [`sec:model-grassmann`] (`𝒲_n^U` "The cover just obtained places the geometric `fat` groups in the same three-class families as the `fat` coefficient patterns"), the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`].
Lean: `∃ β₀, ∀ β ≥ β₀, ∀ {n Θ₁ Θ₂} M, regime → ∀ {Λ : Type} mfaces mass c, 0 ≤ c → (mfaces y ⊆ reference) →
(|mfaces y| ≤ c * mass y) → ∀ t w sel, (sel → ¬ thin) → ∀ Q, interfaceMarkedTermEnvelope … Q sel ≠ 0 →
interfaceHistoryBudget β ≤ |Q| ∧ periodicTilePattern (faceSetTiles Q) ∈ interfaceSixClassFamily U β n Θ₁ Θ₂`.
The envelope is `∑' (A, L) ∈ InterfaceMarkedTermsAtPattern, e^{-tE(A)} ∏_{y ∈ L} w y` over `ℝ≥0∞`; the hypothesis
`sel → ¬ thin` allows any further restriction of the terms (e.g. attachment of the marks).
Constants: `β₀` depends only on `U`; `c`, `Λ`, `mfaces`, `mass`, `w`, `t`, `sel` are quantified after `β₀`.
Also `interfaceMarkedFat_support_isFat` (the supports are `(70/R + 32δ, R/2)`-fat, `R = historyRadius β`,
`δ = d_β + 2 C L/B`, via `PeriodicSixUnionPresentation.isFatTorus`) and `interfaceMarkedFatEpsilon_tendsto`
(`70/R + 32δ → 0`).
NOT claimed: any bound on the envelope itself, finiteness of the sum.
-/
