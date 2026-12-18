-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceChartSliceNonempty

/-! # Straight rows of actual planar history slices

The two endpoints of a face stay on fixed transverse squares as its row
coordinate varies. On each endpoint fiber, the relevant spins are antitone.
Their positive face conditions therefore cut out an interval, including the
common-face intersection in an inner wall (the proof of Lemma 3.20 [`lem:sos-stack-cover`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem chartSlice_fiber_antitone {σ : Cube → Bool} {i : Fin 3}
    (h : AntitoneIn i σ) (c : Cube) :
    Antitone (fun y => σ (setCubeCoord c i y)) := by
  apply antitone_int_of_succ_le
  intro y
  have hs := h (setCubeCoord c i y)
  fin_cases i <;> exact hs

private theorem chartSlice_row_tile (c : Cube) (i j : Fin 3) (hi : i ≠ 2)
    (lo hi' : ℤ) (k : ℕ) (hk : i ≠ j ∨ k = 0) :
    (⟨(plaquetteEdge (setCubeCoord c i lo) j).1.1, j,
        if i = 1 ∧ j = 2 then 1 else 0, (hi' - lo).toNat + 1⟩ : StraightRow).tile k =
      plaquetteEdge (setCubeCoord c i (lo + k)) j := by
  rcases hk with hij | rfl <;> fin_cases i <;> fin_cases j <;>
    try exact False.elim (hi rfl)
  all_goals try exact False.elim (hij rfl)
  all_goals ext <;>
    simp [StraightRow.tile, rowStep, plaquetteEdge, setCubeCoord, diagProj, blackVertex,
      whiteVertex, honeycombNeighborCoord] <;> ring

private theorem chartSlice_row_of_footprint
    (φ σ : Cube → Bool) (hφ : IsMonotoneSurface φ) (i j : Fin 3) (hi : i ≠ 2)
    (hφi : AntitoneIn i φ) (hσi : AntitoneIn i σ) (N : Set Square) (v : Square)
    (F : Set OrientedReferenceFace)
    (hF : F = {q ∈ axisReferenceFootprint i σ N ∩ orientedReferenceFaces φ |
      q.1.2 = j ∧ axisPlanePoint i q.1.1 = v})
    (hf : F.Finite) (hn : F.Nonempty) :
    ∃ K : StraightRow, K.tiles = hf.toFinset.image SosLocalPlanarHistory.faceTile := by
  obtain ⟨q₀, hq₀⟩ := hn
  have hanchor := hF ▸ hq₀
  let c := q₀.1.1
  have hv : axisPlanePoint i c = v := hanchor.2.2
  have hmask₀ : v ∈ N := hv ▸ hanchor.1.1.2.1
  have hmask₁ : axisPlanePoint i (c + TiltedIsing.unitVec j) ∈ N := by
    simpa only [← hanchor.2.1] using hanchor.1.1.2.2
  let face (y : ℤ) : OrientedReferenceFace := ((setCubeCoord c i y, j), true)
  have hslot (y : ℤ) : axisPlanePoint i (setCubeCoord c i y) = v := by
    fin_cases i <;> exact hv
  have hslotEnd (y : ℤ) :
      axisPlanePoint i (setCubeCoord c i y + TiltedIsing.unitVec j) =
        axisPlanePoint i (c + TiltedIsing.unitVec j) := by
    fin_cases i <;> rfl
  have hface (y : ℤ) : face y ∈ F ↔
      IsSurfacePlaquette φ (setCubeCoord c i y) j ∧
        IsSurfacePlaquette σ (setCubeCoord c i y) j := by
    rw [hF]
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, axisReferenceFootprint, face,
      hslot y, hslotEnd y, hmask₀, hmask₁, and_true]
    change ((_ ≠ _ ∧ _ = true) ∧ (_ ≠ _ ∧ _ = true)) ↔ _
    simp only [IsSurfacePlaquette]
    generalize φ (setCubeCoord c i y) = a
    generalize φ (setCubeCoord c i y + TiltedIsing.unitVec j) = b
    generalize σ (setCubeCoord c i y) = d
    generalize σ (setCubeCoord c i y + TiltedIsing.unitVec j) = e
    cases a <;> cases b <;> cases d <;> cases e <;> decide
  have hcoord (y : ℤ) : cubeCoord (face y).1.1 i = y := by
    fin_cases i <;> rfl
  have hrecover (q : OrientedReferenceFace) (hq : q ∈ F) :
      face (cubeCoord q.1.1 i) = q := by
    have hq' := hF ▸ hq
    have hside := (orientedReferenceFace_positive_of_monotone φ hφ q hq'.1.2).1
    have hbase : setCubeCoord c i (cubeCoord q.1.1 i) = q.1.1 := by
      have hp := hv.trans hq'.2.2.symm
      have hx := congrArg Prod.fst hp
      have hy := congrArg Prod.snd hp
      fin_cases i
      · exact Prod.ext rfl (Prod.ext hx hy)
      · exact Prod.ext hx (Prod.ext rfl hy)
      · exact Prod.ext hx (Prod.ext hy rfl)
    exact Prod.ext (Prod.ext hbase hq'.2.1.symm) hside.symm
  let levels := hf.toFinset.image (fun q => cubeCoord q.1.1 i)
  have hlevels (y : ℤ) : y ∈ levels ↔ face y ∈ F := by
    constructor
    · intro hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      have hq' := hf.mem_toFinset.mp hq
      rwa [hrecover q hq']
    · intro hy
      exact Finset.mem_image.mpr ⟨face y, hf.mem_toFinset.mpr hy, hcoord y⟩
  have hne : levels.Nonempty :=
    ⟨cubeCoord q₀.1.1 i, Finset.mem_image.mpr ⟨q₀, hf.mem_toFinset.mpr hq₀, rfl⟩⟩
  let lo := levels.min' hne
  let hi' := levels.max' hne
  have hlo : lo ∈ levels := Finset.min'_mem _ _
  have hhi : hi' ∈ levels := Finset.max'_mem _ _
  have hlohi : lo ≤ hi' := Finset.min'_le _ _ hhi
  have hinterval (y : ℤ) : y ∈ levels ↔ lo ≤ y ∧ y ≤ hi' := by
    refine ⟨fun hy => ⟨Finset.min'_le _ _ hy, Finset.le_max' _ _ hy⟩, ?_⟩
    intro hy
    apply (hlevels y).mpr
    apply (hface y).mpr
    have hl := (hface lo).mp ((hlevels lo).mp hlo)
    have hu := (hface hi').mp ((hlevels hi').mp hhi)
    have hedge (τ : Cube → Bool) (hτ : AntitoneIn i τ)
        (hlτ : IsSurfacePlaquette τ (setCubeCoord c i lo) j)
        (huτ : IsSurfacePlaquette τ (setCubeCoord c i hi') j) :
        IsSurfacePlaquette τ (setCubeCoord c i y) j := by
      have hleft := chartSlice_fiber_antitone hτ c hy.2
      change τ (setCubeCoord c i hi') ≤ τ (setCubeCoord c i y) at hleft
      rw [huτ.1] at hleft
      have hright (z : ℤ) (hz : lo ≤ z) :
          τ (setCubeCoord c i z + TiltedIsing.unitVec j) ≤
            τ (setCubeCoord c i lo + TiltedIsing.unitVec j) := by
        by_cases hij : i = j
        · subst j
          have hs (t : ℤ) : setCubeCoord c i t + TiltedIsing.unitVec i =
              setCubeCoord c i (t + 1) := by
            fin_cases i <;> simp [setCubeCoord, TiltedIsing.unitVec]
          rw [hs, hs]
          exact chartSlice_fiber_antitone hτ c (by omega)
        · have hs (t : ℤ) : setCubeCoord c i t + TiltedIsing.unitVec j =
              setCubeCoord (c + TiltedIsing.unitVec j) i t := by
            fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
            all_goals simp [setCubeCoord, TiltedIsing.unitVec, Prod.add_def]
          rw [hs, hs]
          exact chartSlice_fiber_antitone hτ _ hz
      have hr := hright y hy.1
      rw [hlτ.2] at hr
      exact ⟨Bool.eq_true_of_true_le hleft, Bool.eq_false_of_le_false hr⟩
    exact ⟨hedge φ hφi hl.1 hu.1, hedge σ hσi hl.2 hu.2⟩
  have hdot (hij : i = j) : hi' = lo := by
    subst j
    by_contra hne'
    have hs : setCubeCoord c i lo + TiltedIsing.unitVec i = setCubeCoord c i (lo + 1) := by
      fin_cases i <;> simp [setCubeCoord, TiltedIsing.unitVec]
    have hl := ((hface lo).mp ((hlevels lo).mp hlo)).1.2
    have hu := ((hface hi').mp ((hlevels hi').mp hhi)).1.1
    have hm := chartSlice_fiber_antitone hφi c (show lo + 1 ≤ hi' by omega)
    change φ (setCubeCoord c i hi') ≤ φ (setCubeCoord c i (lo + 1)) at hm
    rw [hu, ← hs, hl] at hm
    exact (by decide : ¬ ((true : Bool) ≤ false)) hm
  let K : StraightRow := ⟨(plaquetteEdge (setCubeCoord c i lo) j).1.1, j,
    if i = 1 ∧ j = 2 then 1 else 0, (hi' - lo).toNat + 1⟩
  have hlen : (K.length : ℤ) = hi' - lo + 1 := by
    simp [K, Int.toNat_of_nonneg (sub_nonneg.mpr hlohi)]
  have htile (k : ℕ) (hk : k < K.length) :
      K.tile k = SosLocalPlanarHistory.faceTile (face (lo + k)) := by
    apply chartSlice_row_tile c i j hi
    by_cases hij : i = j
    · right
      have hh := hdot hij
      omega
    · exact Or.inl hij
  refine ⟨K, ?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    have hk' := Finset.mem_range.mp hk
    have hy := (hinterval (lo + k)).mpr ⟨by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨face (lo + k), hf.mem_toFinset.mpr ((hlevels _).mp hy),
      (htile k hk').symm⟩
  · intro ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    have hq' := hf.mem_toFinset.mp hq
    let y := cubeCoord q.1.1 i
    have hy := (hinterval y).mp (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    let k := (y - lo).toNat
    have hkz : (k : ℤ) = y - lo := Int.toNat_of_nonneg (sub_nonneg.mpr hy.1)
    have hk : k < K.length := by omega
    have hky : lo + (k : ℤ) = y := by omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by
      rw [htile k hk, hky, hrecover q hq']⟩

/-- Every actual nonempty planar incidence projects literally to the tiles of a
straight row. The singleton convention is applied separately by the selector. -/
theorem planarHistory_componentSliceTiles_eq_straightRow
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}
    (hφ : IsMonotoneSurface φ.1) (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    {C : h.overlapGraph.ConnectedComponent} (p : SosPlanarComponentSlice h C) :
    ∃ K : StraightRow, K.tiles = planarHistory_componentSliceTiles h hS p := by
  have hh := h.sliceFaces_finite hS (planarHistory_componentSliceDefect h p)
    (planarHistory_componentSliceSlot h p).1 (planarHistory_componentSliceSlot h p).2
  change ∃ K : StraightRow, K.tiles = hh.toFinset.image SosLocalPlanarHistory.faceTile
  cases p with
  | inl p =>
    let a : h.OuterDefect := p.1.1.1
    refine chartSlice_row_of_footprint φ.1 φ.1 hφ 0 p.1.2.2 (by decide)
      hφ.1 hφ.1 (nbhd2 (axisDefectSupport 0 a.1.1.1 φ.1)) p.1.2.1 _ ?_ hh p.2
    ext q
    exact ⟨fun hq => ⟨⟨hq.1, hq.1.1⟩, hq.2⟩, fun hq => ⟨hq.1.1, hq.2⟩⟩
  | inr p =>
    exact chartSlice_row_of_footprint φ.1 h.intermediate.1 hφ 1 p.1.2.2 (by decide)
      hφ.2.1 h.spinConstraints.2.2.1 _ p.1.2.1 _ rfl hh p.2

end
end TiltedIsing.Impl.Transfer
