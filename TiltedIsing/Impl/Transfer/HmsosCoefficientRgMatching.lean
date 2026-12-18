-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSectorWitness
public import TiltedIsing.Impl.RG.CoefficientRgStatementsTorusHeight
public import TiltedIsing.Impl.RG.CanonicalMatchingSupport
public import TiltedIsing.Impl.RG.HmsosRgPatternBridge

/-! # Exact matching reindexing for the HMSOS coefficient family

Theorem 5.1 [`thm:coefficient-rg`]; §6.2.3 [`sec:hmsos-rooting`]. The conversion used by K2 retains
the physical matching and all three of its orientation counts.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {T : RGTorusShape}

local instance coefficientRgMatchingVertexFinite : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
local instance coefficientRgMatchingTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance coefficientRgMatchingVertexFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  Fintype.ofFinite _

private theorem rgEdgeWhite_color (e : RGTorusEdgeOrbit T) :
    (rgTorusEdgeWhiteEndpoint e).2 = false := by
  simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]

private theorem rgEdge_mem_support_iff (e : RGTorusEdgeOrbit T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    v ∈ rgTorusEdgeOrbitSupport e ↔ v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e := by
  simp [rgTorusEdgeOrbitSupport]

private theorem rgEdge_mate (M : RGTorusPerfectEdgeMatching T) (e : RGTorusEdgeOrbit T)
    (he : e ∈ M.1) :
    (rgTorusPerfectMatchingToHoneycomb M).mate e.1.1 = rgTorusEdgeWhiteEndpoint e := by
  have hs := rgTorusPerfectMatchingIncidentEdge_mem M e.1.1
  have h := rgTorusPerfectMatching_incident_edge_unique M hs.1 he hs.2
    ((rgEdge_mem_support_iff e e.1.1).mpr (Or.inl rfl))
  change quotientNeighbor _ _ (rgTorusPerfectMatchingIncidentEdge M e.1.1).2 = _
  rw [h]
  rfl

private theorem rgEdge_eq_of_mate
    (hinj : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    {e f : RGTorusEdgeOrbit T} (hb : e.1.1 = f.1.1)
    (hw : rgTorusEdgeWhiteEndpoint e = rgTorusEdgeWhiteEndpoint f) : e = f := by
  apply Prod.ext (Subtype.ext hb)
  apply hinj e.1.1
  change rgTorusEdgeWhiteEndpoint e = quotientNeighbor _ e.1.1 f.2
  rw [hb]
  exact hw

private theorem rgEdge_mem_iff
    (hinj : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (M : RGTorusPerfectEdgeMatching T) (e : RGTorusEdgeOrbit T) :
    e ∈ M.1 ↔ (rgTorusPerfectMatchingToHoneycomb M).mate e.1.1 =
      rgTorusEdgeWhiteEndpoint e := by
  refine ⟨rgEdge_mate M e, fun he => ?_⟩
  obtain ⟨f, hf, hv⟩ := rgTorusPerfectMatching_incident_edge_exists M e.1.1
  rcases (rgEdge_mem_support_iff f e.1.1).mp hv with hb | hw
  · have hw' := (congrArg (rgTorusPerfectMatchingToHoneycomb M).mate hb).trans
      (rgEdge_mate M f hf)
    rwa [rgEdge_eq_of_mate hinj hb (he.symm.trans hw')]
  · have hcolor := congrArg Prod.snd hw
    simp [e.1.2, rgEdgeWhite_color] at hcolor

/-- The conversion of K2 is bijective on tori with distinct directional
neighbours. Its inverse selects the edge orbit at each black triangle. -/
def coefficientRgMatchingEquiv
    (hinj : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    RGTorusPerfectEdgeMatching T ≃ HoneycombTorusMatching (rgPeriodLattice T.basis) :=
  Equiv.ofBijective rgTorusPerfectMatchingToHoneycomb (by
    constructor
    · intro M N h
      apply Subtype.ext
      ext e
      rw [rgEdge_mem_iff hinj, rgEdge_mem_iff hinj, h]
    · intro M
      letI := Fintype.ofFinite (QuotientHexVertex (rgPeriodLattice T.basis))
      let E : Finset (RGTorusEdgeOrbit T) :=
        Finset.univ.filter fun e => M.mate e.1.1 = rgTorusEdgeWhiteEndpoint e
      have he (v : QuotientHexVertex (rgPeriodLattice T.basis)) (hv : v.2 = true) :
          (⟨v, hv⟩, M.orientation v) ∈ E :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.orientation_spec v⟩
      have hE : IsRGTorusPerfectEdgeMatching E := by
        constructor
        · intro e he' f hf' hne
          have hMe := (Finset.mem_filter.mp he').2
          have hMf := (Finset.mem_filter.mp hf').2
          refine Finset.disjoint_left.mpr fun v hv hw => hne ?_
          rcases (rgEdge_mem_support_iff e v).mp hv with h | h <;>
            rcases (rgEdge_mem_support_iff f v).mp hw with k | k
          · have hb := h.symm.trans k
            exact rgEdge_eq_of_mate hinj hb (hMe.symm.trans ((congrArg M.mate hb).trans hMf))
          · have hc := congrArg Prod.snd (h.symm.trans k)
            simp [e.1.2, rgEdgeWhite_color] at hc
          · have hc := congrArg Prod.snd (h.symm.trans k)
            simp [f.1.2, rgEdgeWhite_color] at hc
          · have hw := h.symm.trans k
            exact rgEdge_eq_of_mate hinj (M.involutive.injective (hMe.trans (hw.trans hMf.symm))) hw
        · intro v
          apply Finset.mem_biUnion.mpr
          cases hv : v.2
          · have hb : (M.mate v).2 = true := by
              rw [M.orientation_spec]
              simp [quotientNeighbor, hv]
            let e : RGTorusEdgeOrbit T := (⟨M.mate v, hb⟩, M.orientation (M.mate v))
            exact ⟨e, he _ hb, (rgEdge_mem_support_iff e v).mpr
              (Or.inr ((M.involutive v).symm.trans (M.orientation_spec (M.mate v))))⟩
          · let e : RGTorusEdgeOrbit T := (⟨v, hv⟩, M.orientation v)
            exact ⟨e, he _ hv, (rgEdge_mem_support_iff e v).mpr (Or.inl rfl)⟩
      refine ⟨⟨E, hE⟩, HoneycombTorusMatching.ext (funext fun v => ?_)⟩
      obtain ⟨e, he', hv⟩ := rgTorusPerfectMatching_incident_edge_exists ⟨E, hE⟩ v
      have hMe := (Finset.mem_filter.mp he').2
      have hRe := rgEdge_mate ⟨E, hE⟩ e he'
      rcases (rgEdge_mem_support_iff e v).mp hv with h | h
      · rw [h, hMe, hRe]
      · calc
          (rgTorusPerfectMatchingToHoneycomb ⟨E, hE⟩).mate v = e.1.1 := by
            rw [h, ← hRe]
            exact (rgTorusPerfectMatchingToHoneycomb ⟨E, hE⟩).involutive _
          _ = M.mate v := by rw [h, ← hMe, M.involutive])

/-- Change only the presentation of the period subgroup in K2's matching conversion. -/
def coefficientRgPhysicalMatchingEquiv (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    RGTorusPerfectEdgeMatching T ≃ TorusTiling n Θ₁ Θ₂ :=
  (coefficientRgMatchingEquiv (by
    have h := quotientNeighbor_injective_positive n Θ₁ Θ₂
    rw [← hL] at h
    exact h)).trans
    (Equiv.cast (congrArg HoneycombTorusMatching hL))

private theorem coefficientRgPhysicalMatching_mate (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M).mate (rgQuotientVertexEquiv hL v) =
      rgQuotientVertexEquiv hL ((rgTorusPerfectMatchingToHoneycomb M).mate v) := by
  change (Equiv.cast (congrArg HoneycombTorusMatching hL)
    (rgTorusPerfectMatchingToHoneycomb M)).mate (rgQuotientVertexEquiv hL v) = _
  generalize rgTorusPerfectMatchingToHoneycomb M = m
  revert m v
  generalize diagonalLattice n Θ₁ Θ₂ = L at hL ⊢
  cases hL
  intros
  rfl

/-- Reading the finite RG edge set gives the physical canonical tile codes. -/
theorem coefficientRgPhysicalMatching_tiles (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) :
    hmsosRgPattern T n Θ₁ Θ₂ hL M.1 =
      canonicalMatchingTiles (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M) := by
  let E := hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL
  let N := coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M
  have hi := quotientNeighbor_injective_positive n Θ₁ Θ₂
  have hrg := hi
  rw [← hL] at hrg
  have mate_iff (e : RGTorusEdgeOrbit T) :
      e ∈ M.1 ↔ N.orientation (hmsosRgTile T n Θ₁ Θ₂ hL e).1 = e.2 := by
    rw [rgEdge_mem_iff hrg]
    let v := rgQuotientVertexEquiv hL e.1.1
    change _ ↔ N.orientation v = e.2
    constructor
    · intro he
      apply hi v
      rw [← N.orientation_spec, coefficientRgPhysicalMatching_mate, he,
        rgTorusEdgeWhiteEndpoint, rgQuotientVertexEquiv_neighbor]
    · intro ho
      apply (rgQuotientVertexEquiv hL).injective
      rw [← coefficientRgPhysicalMatching_mate, N.orientation_spec, ho,
        rgTorusEdgeWhiteEndpoint, rgQuotientVertexEquiv_neighbor]
  ext q
  rw [hmsosRgPattern]
  constructor
  · rintro hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_image.mpr
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E.symm e).2⟩,
      Prod.ext rfl ((mate_iff e).mp he)⟩
  · intro hq
    obtain ⟨hb, ho⟩ := canonicalMatchingTiles_spec N q hq
    let e := E ⟨q, hb⟩
    have htile : hmsosRgTile T n Θ₁ Θ₂ hL e = q :=
      congrArg Subtype.val (E.symm_apply_apply ⟨q, hb⟩)
    refine Finset.mem_image.mpr ⟨e, (mate_iff e).mpr ?_, htile⟩
    rw [← htile] at ho
    exact ho.symm

/-- The physical and RG codes give equal counts in each indexed orientation. -/
theorem coefficientRgPhysicalMatching_counts (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) (i : Fin 3) :
    rgTorusPerfectMatchingOrientationCounts M i =
      lozengeCount n Θ₁ Θ₂ (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M) i := by
  let N := coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M
  let f := hmsosRgTile T n Θ₁ Θ₂ hL
  have hf : (M.1.filter fun e => e.2 = i).image f =
      (canonicalMatchingTiles N).filter (fun q => q.2 = i) := by
    rw [← coefficientRgPhysicalMatching_tiles n Θ₁ Θ₂ hL M]
    ext q
    simp only [hmsosRgPattern, Finset.mem_image, Finset.mem_filter]
    exact ⟨by rintro ⟨e, ⟨he, hi⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, hi⟩,
      by rintro ⟨⟨e, he, rfl⟩, hi⟩; exact ⟨e, ⟨he, hi⟩, rfl⟩⟩
  rw [rgTorusPerfectMatchingOrientationCounts,
    ← Finset.card_image_of_injective _ (hmsosRgTile_injective T n Θ₁ Θ₂ hL), hf]
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective (fun q : {q //
      q ∈ (canonicalMatchingTiles N).filter (fun q => q.2 = i)} =>
    (⟨q.1.1.1, by
      obtain ⟨hb, ho⟩ := canonicalMatchingTiles_spec N _ (Finset.mem_filter.mp q.2).1
      rw [show (q.1.1.1, true) = q.1.1 from Prod.ext rfl hb.symm, ← ho]
      exact (Finset.mem_filter.mp q.2).2⟩ : {p : DiagonalTorus n Θ₁ Θ₂ // N.orientation (p, true) = i}))
    (by
      constructor
      · intro a b hab
        apply Subtype.ext
        obtain ⟨ha, hao⟩ := canonicalMatchingTiles_spec N _ (Finset.mem_filter.mp a.2).1
        obtain ⟨hb, hbo⟩ := canonicalMatchingTiles_spec N _ (Finset.mem_filter.mp b.2).1
        exact Prod.ext (Prod.ext (congrArg Subtype.val hab) (ha.trans hb.symm))
          ((Finset.mem_filter.mp a.2).2.trans (Finset.mem_filter.mp b.2).2.symm)
      · rintro ⟨p, hp⟩
        refine ⟨⟨((p, true), i), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨(p, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Prod.ext rfl hp⟩))

/-- The volume-selected physical carrier reindexes the exact orientation sector. -/
def coefficientRgPhysicalSectorEquiv (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    RootingVolumeTorusTiling n Θ₁ Θ₂ ≃
      {M : RGTorusPerfectEdgeMatching T //
        rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n Θ₁ Θ₂} :=
  (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL).symm.subtypeEquiv (by
    intro N
    rw [hmsosGammaCompatible_iff_orientationCounts]
    constructor
    · intro h
      funext i
      simpa using (coefficientRgPhysicalMatching_counts n Θ₁ Θ₂ hL
        ((coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL).symm N) i).trans
          (by simpa using h i)
    · intro h i
      have hh := coefficientRgPhysicalMatching_counts n Θ₁ Θ₂ hL
        ((coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL).symm N) i
      simpa using hh.symm.trans (congrFun h i))

end
end TiltedIsing.Impl.Transfer
end
