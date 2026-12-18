-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedFatUnion

/-!
# The union lemma for fat patterns on the RG carrier

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. If `U = W ∪ ⋃_{Q ∈ F} Q ∪ G` is the union of a witness `W`, fat constituents `Q`
of the same radius `r` and boundary fraction at most `ε₁`, and a remainder `G`, with
`|W| + ∑|Q| ≤ 2 |U|` and `|G| ≤ δ |U|`, then the region covered by `U` is `(64 ε₁ + 32 δ, r)`-fat:
the balls of the constituents form a union of balls and the boundary areas add
(areas compared with sizes through `rgEdgesRegion_area_le` and `rgEdgesRegion_area_ge`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge MeasureTheory

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A union of fat regions and a remainder of small relative area is fat, with boundary areas
adding (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem rgIsFatTorus_union {ι : Type} (T : RGTorusShape) (S : Finset ι)
    (R : ι → Set (RGTorusPlane T)) (R₀ Rtot : Set (RGTorusPlane T))
    (ε₁ r : {x : ℝ // 0 < x}) (ε' : ℝ) (hε' : 0 < ε') (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hge : ε₁.1 * a + d ≤ ε')
    (hfat : ∀ j ∈ S, rgIsFatTorus T (R j) ε₁ r)
    (htot : Rtot = (⋃ j ∈ S, R j) ∪ R₀)
    (hsum : (∑ j ∈ S, rgTorusArea T (R j)) ≤ ENNReal.ofReal a * rgTorusArea T Rtot)
    (hrem : rgTorusArea T R₀ ≤ ENNReal.ofReal d * rgTorusArea T Rtot) :
    rgIsFatTorus T Rtot ⟨ε', hε'⟩ r := by
  have hf' : ∀ j ∈ S, ∃ (Wf Wb : Set (RGTorusPlane T)) (c : Set (RGTorusPlane T)),
      R j = Wf ∪ Wb ∧ Wf = rgTorusBallUnion T c r.1 ∧
        rgTorusArea T Wb ≤ ENNReal.ofReal ε₁.1 * rgTorusArea T (R j) := by
    intro j hj
    obtain ⟨Wf, Wb, hdec, ⟨c, hc⟩, hb⟩ := hfat j hj
    exact ⟨Wf, Wb, c, hdec, hc, hb⟩
  choose! Wf Wb c hdec hball hbd using hf'
  have hWf : (⋃ j ∈ S, Wf j) = rgTorusBallUnion T (⋃ j ∈ S, c j) r.1 := by
    ext x
    simp only [rgTorusBallUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hx⟩
      rw [hball j hj] at hx
      simp only [rgTorusBallUnion, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨y, ⟨j, hj, hy⟩, hxy⟩
    · rintro ⟨y, ⟨j, hj, hy⟩, hxy⟩
      refine ⟨j, hj, ?_⟩
      rw [hball j hj]
      simp only [rgTorusBallUnion, Set.mem_iUnion, exists_prop]
      exact ⟨y, hy, hxy⟩
  refine ⟨rgTorusBallUnion T (⋃ j ∈ S, c j) r.1, (⋃ j ∈ S, Wb j) ∪ R₀, ?_,
    ⟨_, rfl⟩, ?_⟩
  · rw [htot, ← hWf]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ((⟨j, hj, hx⟩) | hx)
      · rw [hdec j hj] at hx
        rcases hx with hx | hx
        · exact Or.inl ⟨j, hj, hx⟩
        · exact Or.inr (Or.inl ⟨j, hj, hx⟩)
      · exact Or.inr (Or.inr hx)
    · rintro ((⟨j, hj, hx⟩) | (⟨j, hj, hx⟩) | hx)
      · refine Or.inl ⟨j, hj, ?_⟩
        rw [hdec j hj]
        exact Or.inl hx
      · refine Or.inl ⟨j, hj, ?_⟩
        rw [hdec j hj]
        exact Or.inr hx
      · exact Or.inr hx
  · calc rgTorusArea T ((⋃ j ∈ S, Wb j) ∪ R₀)
        ≤ rgTorusArea T (⋃ j ∈ S, Wb j) + rgTorusArea T R₀ := rgTorusArea_union_le T _ _
      _ ≤ (∑ j ∈ S, rgTorusArea T (Wb j)) + rgTorusArea T R₀ := by
          gcongr
          exact rgTorusArea_biUnion_le T S Wb
      _ ≤ (∑ j ∈ S, ENNReal.ofReal ε₁.1 * rgTorusArea T (R j)) + rgTorusArea T R₀ := by
          gcongr with j hj
          exact hbd j hj
      _ = ENNReal.ofReal ε₁.1 * (∑ j ∈ S, rgTorusArea T (R j)) + rgTorusArea T R₀ := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal ε₁.1 * (ENNReal.ofReal a * rgTorusArea T Rtot) +
            ENNReal.ofReal d * rgTorusArea T Rtot := by
          gcongr
      _ = ENNReal.ofReal (ε₁.1 * a + d) * rgTorusArea T Rtot := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ε₁.2.le, ← add_mul,
            ENNReal.ofReal_add (mul_nonneg ε₁.2.le ha) hd]
      _ ≤ ENNReal.ofReal ε' * rgTorusArea T Rtot := by
          gcongr

/-- The merged support of a witness, fat constituents of one radius, and a small remainder is fat:
`(64 ε₁ + 32 δ, r)` (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem rgMarkedUnion_isFat {T : RGTorusShape} (P W : RGTorusPattern T)
    (F G : Finset (RGTorusPattern T)) (δ : ℝ) (hδ : 0 ≤ δ)
    (ε₁ r : {x : ℝ // 0 < x})
    (hU : P.1 = W.1 ∪ (F ∪ G).biUnion (fun Q => Q.1))
    (hsize : rgTorusPatternSize W + ∑ Q ∈ F, rgTorusPatternSize Q ≤ 2 * P.1.card)
    (hG : (∑ Q ∈ G, (rgTorusPatternSize Q : ℝ)) ≤ δ * (P.1.card : ℝ))
    (hfat : ∀ Q ∈ insert W F, rgIsFatTorusPattern T Q ε₁ r) :
    rgIsFatTorusPattern T P ⟨64 * ε₁.1 + 32 * δ, by have := ε₁.2; positivity⟩ r := by
  classical
  let Gedges : Finset (RGTorusEdgeOrbit T) := G.biUnion (fun Q => Q.1)
  let Fedges : Finset (RGTorusEdgeOrbit T) := F.biUnion (fun Q => Q.1)
  have hGreg : rgEdgesRegion T Gedges = ⋃ j ∈ G, rgEdgesRegion T j.1 :=
    rgEdgesRegion_biUnion T G (fun Q => Q.1)
  have hreg : rgTorusCoveredRegion T P =
      (⋃ j ∈ insert W F, rgTorusCoveredRegion T j) ∪ rgEdgesRegion T Gedges := by
    rw [rgTorusCoveredRegion_eq_edgesRegion, hU, rgEdgesRegion_union, rgEdgesRegion_biUnion, hGreg]
    ext x
    simp only [rgTorusCoveredRegion_eq_edgesRegion, Set.mem_union, Set.mem_iUnion,
      Finset.mem_insert, Finset.mem_union, exists_prop]
    constructor
    · rintro (hx | ⟨j, hj | hj, hx⟩)
      · exact Or.inl ⟨W, Or.inl rfl, hx⟩
      · exact Or.inl ⟨j, Or.inr hj, hx⟩
      · exact Or.inr ⟨j, hj, hx⟩
    · rintro (⟨j, rfl | hj, hx⟩ | ⟨j, hj, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨j, Or.inl hj, hx⟩
      · exact Or.inr ⟨j, Or.inr hj, hx⟩
  have hPmatch : IsRGTorusEdgeMatching P.1 := P.2.2.1
  have hlow := rgEdgesRegion_area_ge T P.1 hPmatch
  have hPc : (P.1.card : ℝ) = (rgTorusPatternSize P : ℝ) := rfl
  -- area comparison of the constituents
  have h32 : ENNReal.ofReal (32 : ℝ) * ENNReal.ofReal (1 / 16) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  have h64 : ENNReal.ofReal (64 : ℝ) * ENNReal.ofReal (1 / 16) = 4 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
    norm_num
  have hsumArea : (∑ j ∈ insert W F, rgTorusArea T (rgTorusCoveredRegion T j)) ≤
      ENNReal.ofReal 64 * rgTorusArea T (rgTorusCoveredRegion T P) := by
    have hins : (∑ j ∈ insert W F, (rgTorusPatternSize j : ℕ)) ≤
        rgTorusPatternSize W + ∑ Q ∈ F, rgTorusPatternSize Q := by
      by_cases hW : W ∈ F
      · rw [Finset.insert_eq_of_mem hW]
        omega
      · rw [Finset.sum_insert hW]
    have hinsE : (∑ j ∈ insert W F, ((rgTorusPatternSize j : ℕ) : ENNReal)) ≤ 2 * (P.1.card : ENNReal) := by
      have := hins.trans hsize
      exact_mod_cast this
    calc (∑ j ∈ insert W F, rgTorusArea T (rgTorusCoveredRegion T j))
        ≤ ∑ j ∈ insert W F, ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (j.1.card : ENNReal)) :=
          Finset.sum_le_sum fun j _ => rgEdgesRegion_area_le T j.1
      _ = ENNReal.ofReal (1 / Real.sqrt 3) *
            (2 * ∑ j ∈ insert W F, ((rgTorusPatternSize j : ℕ) : ENNReal)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; rfl
      _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (2 * (P.1.card : ENNReal))) := by gcongr
      _ = ENNReal.ofReal 64 * (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) *
            (P.1.card : ENNReal)) := by
          have : (4 : ENNReal) = ENNReal.ofReal 64 * ENNReal.ofReal (1 / 16) := h64.symm
          calc _ = ENNReal.ofReal (1 / Real.sqrt 3) * (4 * (P.1.card : ENNReal)) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ _ := mul_le_mul' le_rfl hlow
  have hremArea : rgTorusArea T (rgEdgesRegion T Gedges) ≤
      ENNReal.ofReal (32 * δ) * rgTorusArea T (rgTorusCoveredRegion T P) := by
    have hGE : (∑ Q ∈ G, ((rgTorusPatternSize Q : ℕ) : ENNReal)) ≤
        ENNReal.ofReal δ * (P.1.card : ENNReal) := by
      have h := ENNReal.ofReal_le_ofReal hG
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
        ENNReal.ofReal_mul hδ] at h
      simpa [ENNReal.ofReal_natCast] using h
    have hcardG : (Gedges.card : ENNReal) ≤ ∑ Q ∈ G, ((rgTorusPatternSize Q : ℕ) : ENNReal) := by
      have : Gedges.card ≤ ∑ Q ∈ G, rgTorusPatternSize Q := Finset.card_biUnion_le
      exact_mod_cast this
    calc rgTorusArea T (rgEdgesRegion T Gedges)
        ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (Gedges.card : ENNReal)) :=
          rgEdgesRegion_area_le T Gedges
      _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (2 * (ENNReal.ofReal δ * (P.1.card : ENNReal))) := by
          gcongr
          exact hcardG.trans hGE
      _ = ENNReal.ofReal (32 * δ) * (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) *
            (P.1.card : ENNReal)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
          have : (2 : ENNReal) = ENNReal.ofReal 32 * ENNReal.ofReal (1 / 16) := h32.symm
          calc _ = ENNReal.ofReal (1 / Real.sqrt 3) * (ENNReal.ofReal δ * (2 * (P.1.card : ENNReal))) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ _ := mul_le_mul' le_rfl hlow
  exact rgIsFatTorus_union (ι := RGTorusPattern T) T (insert W F)
    (fun j => rgTorusCoveredRegion T j) (rgEdgesRegion T Gedges) (rgTorusCoveredRegion T P)
    ε₁ r (64 * ε₁.1 + 32 * δ) (by have := ε₁.2; positivity) 64 (32 * δ) (by norm_num)
    (by positivity) (by nlinarith) hfat hreg hsumArea hremArea

end

end TiltedIsing.Impl.RG

end
