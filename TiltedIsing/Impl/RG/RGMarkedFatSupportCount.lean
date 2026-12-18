-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedFatSupports

/-!
# The count of the supports of the fat allocation

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]; Definition 4.4 [`def:rg-witness`]. The number of patterns `U` of size `m` through `x`
with a nonzero fat allocation is at most
`N_W · exp(θ_f m + 2 m a_f) · exp(θ_t δ m + 2 m a_t)`, where `N_W` bounds the number of witnesses
through `x` of size at most `m`, `a_f` (resp. `a_t`) bounds the rooted damped sums of the
fat-supported (resp. thin-supported) patterns at damping `θ_f` (resp. `θ_t`), and `δ` is the
threshold of the thin mass. The proof encodes `U` by `(W, F, G)`
(`rgMarkedFatPart_ne_zero`) and counts the pairs `(F, G)` by `card_attachedCollections_le`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The count of the patterns of size `m` through `x` with nonzero fat allocation
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem rgMarkedFatSupports_ncard_le {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (δ : ℝ) (m : ℕ)
    (θf θt af at' NW : ℝ) (hθf : 0 ≤ θf) (hθt : 0 ≤ θt) (haf : 0 ≤ af) (hat : 0 ≤ at')
    (hrootf : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      attachedRootSum rgTorusPatternSupport rgTorusPatternSize (fun P => cf P ≠ 0) θf v ≤ af)
    (hroott : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      attachedRootSum rgTorusPatternSupport rgTorusPatternSize (fun P => ct P ≠ 0) θt v ≤ at')
    (hNW : (((marked.filter (fun W => x ∈ rgTorusPatternSupport W ∧
      rgTorusPatternSize W ≤ m)).card : ℕ) : ℝ) ≤ NW) :
    ((rgTorusRootedPatterns T x m
      (fun P => rgMarkedFatPart ct cf marked x s δ P.1 ≠ 0)).ncard : ℝ) ≤
      NW * Real.exp (θf * m + 2 * m * af) * Real.exp (θt * (δ * m) + 2 * m * at') := by
  classical
  let Wset : Finset (RGTorusPattern T) :=
    marked.filter (fun W => x ∈ rgTorusPatternSupport W ∧ rgTorusPatternSize W ≤ m)
  let Cfat : RGTorusPattern T → Finset (Finset (RGTorusPattern T)) := fun W =>
    attachedCollections rgTorusPatternSupport rgTorusPatternSize (rgTorusPatternSupport W)
      (fun P => cf P ≠ 0) (m : ℝ)
  let Cthin : RGTorusPattern T → Finset (Finset (RGTorusPattern T)) := fun W =>
    attachedCollections rgTorusPatternSupport rgTorusPatternSize (rgTorusPatternSupport W)
      (fun P => ct P ≠ 0) (δ * (m : ℝ))
  let Φ : RGTorusPattern T → Finset (RGTorusPattern T) × Finset (RGTorusPattern T) →
      Finset (RGTorusEdgeOrbit T) := fun W p => W.1 ∪ (p.1 ∪ p.2).biUnion (fun P => P.1)
  let Uset : Finset (Finset (RGTorusEdgeOrbit T)) :=
    Wset.biUnion (fun W => (Cfat W ×ˢ Cthin W).image (Φ W))
  let Pset : Finset (RGTorusPattern T) := (Finset.univ : Finset (RGTorusPattern T)).filter
    (fun P => rgTorusPatternSize P = m ∧ rgMarkedFatPart ct cf marked x s δ P.1 ≠ 0 ∧
      x ∈ rgTorusPatternSupport P)
  have hset : rgTorusRootedPatterns T x m
      (fun P => rgMarkedFatPart ct cf marked x s δ P.1 ≠ 0) = (Pset : Set (RGTorusPattern T)) := by
    ext P
    simp [Pset, rgTorusRootedPatterns]
  have hmem : ∀ P ∈ Pset, P.1 ∈ Uset := by
    intro P hP
    obtain ⟨-, hsz, hne, hx⟩ := Finset.mem_filter.mp hP
    have hsz' : P.1.card = m := hsz
    obtain ⟨W, C, G, hWm, hWx, hWs, hWU, hCfam, hGC, hGmass, hGt, hFf⟩ :=
      rgMarkedFatPart_ne_zero ct cf marked x s δ P.1 hne
    have hCsize := rgMarkedOverlapFamily_size_le hCfam
    have hWsize : rgTorusPatternSize W ≤ m := hsz' ▸ Finset.card_le_card hWU
    refine Finset.mem_biUnion.mpr ⟨W, Finset.mem_filter.mpr ⟨hWm, hWx, hWsize⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨(C \ G, G), ?_, ?_⟩
    · have hov : ∀ Q ∈ C, ¬ Disjoint (rgTorusPatternSupport Q) (rgTorusPatternSupport W) :=
        fun Q hQ => hCfam.2.2.1 Q hQ
      have hPc : (P.1.card : ℝ) = m := by exact_mod_cast hsz'
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · simp only [Cfat]
        rw [mem_attachedCollections_iff]
        refine ⟨fun Q hQ => ⟨hFf Q hQ, hov Q (Finset.mem_sdiff.mp hQ).1⟩, ?_⟩
        have hsub : (∑ Q ∈ C \ G, (rgTorusPatternSize Q : ℝ)) ≤
            ∑ Q ∈ C, (rgTorusPatternSize Q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun _ _ _ => Nat.cast_nonneg _)
        linarith
      · simp only [Cthin]
        rw [mem_attachedCollections_iff]
        refine ⟨fun Q hQ => ⟨hGt Q hQ, hov Q (hGC hQ)⟩, ?_⟩
        rw [← hPc]
        exact hGmass.le
    · have hu : (C \ G) ∪ G = C := Finset.sdiff_union_of_subset hGC
      have hU : W.1 ∪ rgPatternFamilyEdges C = P.1 := hCfam.2.2.2
      simp only [Φ, hu]
      rw [← hU]
      rfl
  have hcardPset : Pset.card ≤ Uset.card := by
    apply Finset.card_le_card_of_injOn (fun P => P.1)
    · intro P hP
      exact hmem P hP
    · intro P _ Q _ h
      exact Subtype.ext h
  have hcardU : (Uset.card : ℝ) ≤ ∑ W ∈ Wset, ((Cfat W).card : ℝ) * ((Cthin W).card : ℝ) := by
    have h1 : Uset.card ≤ ∑ W ∈ Wset, ((Cfat W ×ˢ Cthin W).image (Φ W)).card := Finset.card_biUnion_le
    have h2 : ∀ W ∈ Wset, ((Cfat W ×ˢ Cthin W).image (Φ W)).card ≤ (Cfat W).card * (Cthin W).card := by
      intro W _
      exact Finset.card_image_le.trans (by rw [Finset.card_product])
    have h3 : Uset.card ≤ ∑ W ∈ Wset, (Cfat W).card * (Cthin W).card :=
      h1.trans (Finset.sum_le_sum h2)
    exact_mod_cast h3
  have hbound (W : RGTorusPattern T) (hW : W ∈ Wset) :
      ((Cfat W).card : ℝ) * ((Cthin W).card : ℝ) ≤
        Real.exp (θf * m + 2 * m * af) * Real.exp (θt * (δ * m) + 2 * m * at') := by
    have hWsz : rgTorusPatternSize W ≤ m := (Finset.mem_filter.mp hW).2.2
    have hX : ((rgTorusPatternSupport W).card : ℝ) ≤ 2 * m := by
      have := rgTorusEdgeFamilySupport_card_le W.1
      have h2 : (rgTorusPatternSupport W).card ≤ 2 * m :=
        this.trans (Nat.mul_le_mul_left 2 hWsz)
      exact_mod_cast h2
    have hf := card_attachedCollections_le (α := RGTorusPattern T)
      rgTorusPatternSupport rgTorusPatternSize (rgTorusPatternSupport W)
      (fun P => cf P ≠ 0) θf (m : ℝ) af hθf haf hrootf
    have ht := card_attachedCollections_le (α := RGTorusPattern T)
      rgTorusPatternSupport rgTorusPatternSize (rgTorusPatternSupport W)
      (fun P => ct P ≠ 0) θt (δ * (m : ℝ)) at' hθt hat hroott
    have hf' : ((Cfat W).card : ℝ) ≤ Real.exp (θf * m + 2 * m * af) := by
      refine hf.trans (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_right hX haf]
    have ht' : ((Cthin W).card : ℝ) ≤ Real.exp (θt * (δ * m) + 2 * m * at') := by
      refine ht.trans (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_right hX hat]
    exact mul_le_mul hf' ht' (Nat.cast_nonneg _) (Real.exp_nonneg _)
  rw [hset, Set.ncard_coe_finset]
  calc (Pset.card : ℝ) ≤ Uset.card := by exact_mod_cast hcardPset
    _ ≤ ∑ W ∈ Wset, ((Cfat W).card : ℝ) * ((Cthin W).card : ℝ) := hcardU
    _ ≤ ∑ _W ∈ Wset, Real.exp (θf * m + 2 * m * af) * Real.exp (θt * (δ * m) + 2 * m * at') :=
        Finset.sum_le_sum hbound
    _ = (Wset.card : ℝ) * (Real.exp (θf * m + 2 * m * af) *
          Real.exp (θt * (δ * m) + 2 * m * at')) := by simp
    _ ≤ NW * (Real.exp (θf * m + 2 * m * af) * Real.exp (θt * (δ * m) + 2 * m * at')) :=
        mul_le_mul_of_nonneg_right hNW (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by ring

end

end TiltedIsing.Impl.RG

end
