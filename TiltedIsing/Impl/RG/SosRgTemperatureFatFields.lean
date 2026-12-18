-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureEnvelopes
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import TiltedIsing.Impl.RG.HmsosRgPlanarCounts
import TiltedIsing.Impl.RG.HmsosRgQuotientGeometry
import TiltedIsing.Impl.Sos.CanonicalFermionsGrassmannBounds
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # Native SOS fat geometry and rooted counts on the generic RG carriers -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Filter Topology
open scoped Classical ENNReal

/-- The planar fat family consists of the patterns with nonzero native
SOS fat part. -/
def sosRgTemperaturePlanarFat (β : ℝ) (P : RGPlanarPattern) : Prop :=
  (sosRGPlanarParts β P).2.2.toReal ≠ 0

/-- The torus fat family is determined by its native coefficient.
The definition applies on all matching sectors of each admitted torus. -/
def sosRgTemperatureTorusFat (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (cutoff : ℕ) (T : RGTorusShape)
    (hT : T ∈ sosRgTemperatureTori K β cutoff) (P : RGTorusPattern T) : Prop :=
  (sosRgTemperatureTorusParts K hK β cutoff T hT P).2.2.toReal ≠ 0

private theorem exists_nativePlanarPattern (β : ℝ) (P : RGPlanarPattern)
    (hfat : sosRgTemperaturePlanarFat β P) :
    ∃ Q : SosPlanarHistoryPattern,
      Q.tiles = hmsosRgPlanarEdges P ∧
      sosRGPlanarParts β P = sosPlanarEnlargedParts β Q := by
  have hex : ∃ φ : PlanarFootprintReference, (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling := by
    by_contra hn
    apply hfat
    rw [sosRGPlanarParts, dite_eq_right hn, ENNReal.toReal_zero]
  exact ⟨⟨hmsosRgPlanarEdges P, hex, hmsosRgPlanarEdges_connected P⟩, rfl,
    by simp only [sosRGPlanarParts, dite_eq_left hex]⟩

/-- Native planar geometry and entropy on the generic black-first pattern
carrier. The injection into the native family preserves the root and the
number of dimers (Definition 4.3 [`def:rg-admissible`]; §4.2 [`sec:sos-canonical`]). -/
theorem sosRgTemperaturePlanarFatFields :
    ∃ η e : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β / 2),
      (∀ P : RGPlanarPattern, sosRgTemperaturePlanarFat β P →
        2 * Real.sqrt β < (rgPlanarPatternSize P : ℝ) ∧
        IsFatSupportPattern ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩ P.1) ∧
      ∀ root m, ((rgPlanarRootedPatterns root m (sosRgTemperaturePlanarFat β)).ncard : ℝ) ≤
        Real.exp (e β * (m : ℝ)) := by
  have H := sosCanonicalFermions_grassmannBounds_of_mixedEnvelopes
    sosMixedEnvelopes_statement_node
  obtain ⟨η, hη, hg⟩ := H.planarGeometry
  obtain ⟨e, he, hc⟩ := H.planarEntropy
  refine ⟨η, e, hη, he, ?_⟩
  filter_upwards [hg, hc, sosEnlargedScales_eventually_uniform] with β hg hc hs
  obtain ⟨hηβ, hrβ, hgβ⟩ := hg
  obtain ⟨N, hN⟩ := hs
  let n : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  obtain ⟨B⟩ := hN n 1 1 (Nat.le_succ N)
  refine ⟨hηβ, hrβ, ?_, ?_⟩
  · intro P hP
    obtain ⟨Q, htiles, hparts⟩ := exists_nativePlanarPattern β P hP
    have hfat : (sosPlanarEnlargedParts β Q).2.2 ≠ 0 := by
      intro hz
      apply hP
      rw [hparts, hz, ENNReal.toReal_zero]
    obtain ⟨hsize, hf⟩ := hgβ n 1 1 B Q hfat
    have hset : (Q.tiles : Set _) = P.1.1 := by
      rw [htiles, hmsosRgPlanarEdges, P.2.1.coe_toFinset]
    refine ⟨by simpa only [htiles, hmsosRgPlanarEdges_card] using hsize, P.2.1, ?_⟩
    change IsFat (coveredRegion P.1.1) _ _
    simpa only [hset] using hf
  · intro root m
    by_cases hm : 0 < m
    · let A := rgPlanarRootedPatterns root m (sosRgTemperaturePlanarFat β)
      let target := sosPlanarRootedFatFamily β root m
      have htarget := hc n 1 1 B root (⟨m, hm⟩ : ℕ+)
      have hex (P : A) :
          ∃ Q : SosPlanarHistoryPattern, Q ∈ target ∧ Q.tiles = hmsosRgPlanarEdges P.val := by
        obtain ⟨Q, htiles, hparts⟩ := exists_nativePlanarPattern β P.val P.property.2.1
        have hzero : (sosPlanarEnlargedParts β Q).2.2 ≠ 0 := by
          intro hz
          apply P.property.2.1
          rw [hparts, hz, ENNReal.toReal_zero]
        refine ⟨Q, ⟨?_, ?_, hzero⟩, htiles⟩
        · rw [htiles, hmsosRgPlanarEdges_card]
          exact P.property.1
        · rw [htiles, ← Finset.mem_coe, hmsosRgPlanarEdges_support]
          exact P.property.2.2
      let f (P : A) : target := ⟨Classical.choose (hex P), (Classical.choose_spec (hex P)).1⟩
      have hf : Function.Injective f := by
        intro P Q h
        apply Subtype.ext
        apply hmsosRgPlanarEdges_injective
        exact ((Classical.choose_spec (hex P)).2).symm.trans
          ((congrArg (fun R : target => R.val.tiles) h).trans (Classical.choose_spec (hex Q)).2)
      letI : Finite target := htarget.1
      exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans htarget.2
    · have hm' : m = 0 := Nat.eq_zero_of_not_pos hm
      have he : rgPlanarRootedPatterns root m (sosRgTemperaturePlanarFat β) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro P hP
        have hp := rgPlanarPatternSize_pos P
        exact (Nat.ne_of_gt hp) (hP.1.trans hm')
      rw [he, Set.ncard_empty, Nat.cast_zero]
      exact Real.exp_nonneg _

/-- Pull the native torus fat geometry and rooted count back through the
orientation-labelled edge bijection. The domain uses the temperature's
own volume threshold. -/
theorem sosRgTemperatureTorusFatFields (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η e : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β / 2) (N : ℕ),
      ∀ cutoff ≥ N, ∀ (T : RGTorusShape) (hT : T ∈ sosRgTemperatureTori K β cutoff),
      (∀ P : RGTorusPattern T, sosRgTemperatureTorusFat K hK β cutoff T hT P →
        2 * Real.sqrt β < (rgTorusPatternSize P : ℝ) ∧
        rgIsFatTorusPattern T P ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩) ∧
      ∀ root m, ((rgTorusRootedPatterns T root m
        (sosRgTemperatureTorusFat K hK β cutoff T hT)).ncard : ℝ) ≤
          Real.exp ((e β + 1 / (T.scale : ℝ)) * (m : ℝ)) := by
  have H := sosCanonicalFermions_grassmannBounds_of_mixedEnvelopes
    sosMixedEnvelopes_statement_node
  obtain ⟨_, η, e, _, hη, he, h⟩ := H.torusEntropy
  refine ⟨η, e, hη, he, ?_⟩
  filter_upwards [h K hK] with β hβ
  obtain ⟨hηβ, hrβ, N, hN⟩ := hβ
  refine ⟨hηβ, hrβ, N, ?_⟩
  rintro cutoff hcut T ⟨⟨n, a, b⟩, hp, rfl⟩
  let T := hmsosRgTorusShape n a b
  let hL : rgPeriodLattice T.basis = diagonalLattice n a b := hmsosRgPeriodBasis_lattice n a b
  let hT : T ∈ sosRgTemperatureTori K β cutoff := ⟨(n, a, b), hp, rfl⟩
  obtain ⟨B⟩ := hp.2.2
  obtain ⟨_, hgeometry, hcount⟩ := hN n a b (hcut.trans ((le_max_right _ _).trans hp.1)) hp.2.1 B
  let native (P : RGTorusPattern T) := hmsosRgPattern T n a b hL P.1
  have hfat (P : RGTorusPattern T) (hP : sosRgTemperatureTorusFat K hK β cutoff T hT P) :
      (sosCanonicalCoefficients K hK B (native P)).2.2 ≠ 0 := by
    intro hz
    apply hP
    rw [sosRgTemperatureTorusParts_diagonal K hK β cutoff (n,a,b) hp B P]
    change (sosCanonicalCoefficients K hK B (native P)).2.2.toReal = 0
    rw [hz, ENNReal.toReal_zero]
  refine ⟨?_, ?_⟩
  · intro P hP
    obtain ⟨hs, hg⟩ := hgeometry (native P) (hmsosRgPattern_connected T n a b hL P) (hfat P hP)
    exact ⟨by simpa only [native, hmsosRgPattern_card, rgTorusPatternSize] using hs,
      (hmsosRgPlaneEquiv_fatPattern n a b P _ _).2 hg⟩
  · intro root m
    by_cases hm : 0 < m
    · let A := rgTorusRootedPatterns T root m (sosRgTemperatureTorusFat K hK β cutoff T hT)
      let target := sosCanonicalRootedFatPatterns K hK B (rgQuotientVertexEquiv hL root) m
      have ht := hcount (rgQuotientVertexEquiv hL root) (⟨m, hm⟩ : ℕ+)
      let f (P : A) : target := ⟨native P.val,
        hmsosRgPattern_black T n a b hL P.val.1,
        (hmsosRgPattern_card T n a b hL P.val.1).trans P.property.1,
        by
          dsimp only [native]
          rw [hmsosRgPattern_support]
          simp only [Finset.mem_image]
          exact ⟨root, P.property.2.2, rfl⟩,
        hmsosRgPattern_connected T n a b hL P.val, hfat P.val P.property.2.1⟩
      have hf : Function.Injective f := by
        intro P Q h
        exact Subtype.ext (Subtype.ext (hmsosRgPattern_injective T n a b hL (congrArg Subtype.val h)))
      letI : Finite target := ht.1
      exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans ht.2
    · have hm' : m = 0 := Nat.eq_zero_of_not_pos hm
      have he : rgTorusRootedPatterns T root m (sosRgTemperatureTorusFat K hK β cutoff T hT) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro P hP
        exact (Finset.card_ne_zero.mpr P.property.1) (hP.1.trans hm')
      rw [he, Set.ncard_empty, Nat.cast_zero]
      exact Real.exp_nonneg _

end TiltedIsing.Impl.RG
