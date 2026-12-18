-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureCoefficients
public import TiltedIsing.Impl.RG.HmsosRgCommonBulk
public import TiltedIsing.Impl.RG.HmsosRgCoordinateBridge
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalTransfer
import TiltedIsing.Impl.Sos.CanonicalFermionsExceptionSize

/-! # Common bulk for the native SOS coefficients

Definition 4.3 [`def:rg-admissible`]; §4.2 [`sec:sos-canonical`]. Small connected patterns have a
geometric lift even in the zero branch of the canonical coefficient.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Tetris
open scoped Classical ENNReal
noncomputable section

local instance sosRgTemperatureTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) :=
  Classical.decEq _

/-- A small SOS torus pattern admits a geometric lift even with no containing reference. -/
theorem sosSmall_geometricLift
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (P : Finset (PeriodicTile n a b)) (hP : PeriodicBlackAnchored P)
    (hm : TorusPatterns.IsLozengeMatching (periodicTilePattern n a b P))
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b P : Set _)).Connected)
    (hs : IsSmallSosCanonicalPattern K hK P) : Nonempty (HmsosRgSmallLift P) := by
  have hne : P.Nonempty := by
    by_contra he
    have he' : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    obtain ⟨v⟩ := hc.nonempty
    simpa [he', periodicPatternSupport] using v.2
  obtain ⟨t, ht⟩ := hne
  obtain ⟨e, he, _, hproj⟩ := periodicBlackTile_exists_edge t (hP t ht)
  let D := sosSmallLocalityCutoff K hK * (n : ℝ)
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hperiod : 6 * (D + 2) < (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (sosSmallLocalityCutoff_le K hK)
      (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    dsimp [D]
    linarith
  exact hmsosRgSmallLift_exists P hP hm hc (triangleCenter e.1) D hperiod hs
    (selectedTile_centroid_mem_region P e he (hproj ▸ ht) e.1 (Or.inl rfl))

/-- Regard a native planar extension as a geometric lift in the sorting chart. -/
def sosExtensionSmallLift {n a b : ℕ+} {P : Finset (PeriodicTile n a b)}
    (E : SosCanonicalPlanarExtension P) : HmsosRgSmallLift P := by
  let Q := hmsosRgInverseRotate E.pattern.toRG
  have hQ : (hmsosRgPlanarEdges Q).image sortingRotateEdge = E.pattern.tiles := by
    rw [← hmsosRgRotate_edges, hmsosRgRotate_inverse, SosPlanarHistoryPattern.toRG_edges]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro e he
    exact Q.blackFirst e (Q.2.1.mem_toFinset.mp he)
  · change (hmsosRgPlanarEdges Q).image (projectPeriodicTile n a b ∘ sortingRotateEdge) = P
    rw [← Finset.image_image, hQ]
    exact E.projects
  · intro e he f hf h
    apply sortingRotateEdge_injective
    apply E.injective
    · rw [← hQ]
      exact Finset.mem_image_of_mem _ he
    · rw [← hQ]
      exact Finset.mem_image_of_mem _ hf
    · exact h

/-- Choose a planar lift independently of the temperature. If possible,
the lift uses a planar SOS extension, which fixes the common coefficient. -/
def sosRgFixedSmallLift (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (n a b : ℕ+) (hn : 1000 ≤ (n : ℕ))
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b) (P : RGTorusPattern T)
    (hs : IsSmallSosCanonicalPattern K hK (hmsosRgPattern T n a b hL P.1)) :
    HmsosRgSmallLift (hmsosRgPattern T n a b hL P.1) :=
  if h : Nonempty (SosCanonicalPlanarExtension (hmsosRgPattern T n a b hL P.1)) then
    sosExtensionSmallLift (Classical.choice h)
  else Classical.choice (sosSmall_geometricLift K hK hn _
    (hmsosRgPattern_black T n a b hL P.1)
    (hmsosRgPattern_matching T n a b hL P.1 P.2.2.1)
    (hmsosRgPattern_connected T n a b hL P) hs)

/-- The native SOS exceptional-size bound yields a common positive linear
cutoff for the geometric lift of every admitted torus pattern. -/
theorem sosRgSmall_of_size (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : RGTorusShape) (n a b : ℕ+),
      T.scale = n → ∀ (hL : rgPeriodLattice T.basis = diagonalLattice n a b)
        (P : RGTorusPattern T),
        (rgTorusPatternSize P : ℝ) < c * (T.scale : ℕ) →
        IsSmallSosCanonicalPattern K hK (hmsosRgPattern T n a b hL P.1) := by
  obtain ⟨c, hc, hex⟩ := sosCanonicalFermions_exceptionSize K hK
  refine ⟨c, hc, ?_⟩
  intro T n a b hscale hL P hsmall
  by_contra hnot
  have hbound := hex n a b _ (hmsosRgPattern_connected T n a b hL P) hnot
  rw [hmsosRgPattern_card, ← hscale] at hbound
  exact (not_le_of_gt hsmall) hbound

/-- The same fixed lift computes all three native SOS parts at each
admitted temperature. -/
theorem sosRgFixedSmallLift_parts (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (n a b : ℕ+) (hn : 1000 ≤ (n : ℕ))
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b) (P : RGTorusPattern T)
    (hs : IsSmallSosCanonicalPattern K hK (hmsosRgPattern T n a b hL P.1))
    (β : ℝ) (B : SosEnlargedCoefficientScales n a b β) :
    sosRGTorusParts K hK B T hL P =
      sosRGPlanarParts β (hmsosRgRotate (sosRgFixedSmallLift K hK T n a b hn hL P hs).pattern) := by
  let U := hmsosRgPattern T n a b hL P.1
  let L := sosRgFixedSmallLift K hK T n a b hn hL P hs
  change sosCanonicalCoefficients K hK B U = sosRGPlanarParts β (hmsosRgRotate L.pattern)
  by_cases he : Nonempty (SosCanonicalPlanarExtension U)
  · rw [sosCanonicalCoefficients_small_eq K hK hn B U hs (Classical.choice he)]
    have hL' : L = sosExtensionSmallLift (Classical.choice he) := by
      unfold L sosRgFixedSmallLift
      rw [dite_eq_left he]
    rw [hL']
    change _ = sosRGPlanarParts β
      (hmsosRgRotate (hmsosRgInverseRotate (Classical.choice he).pattern.toRG))
    rw [hmsosRgRotate_inverse, sosRGPlanarParts_toRG]
  · have hnon : ¬ ∃ φ : PlanarFootprintReference,
        (hmsosRgPlanarEdges (hmsosRgRotate L.pattern) : Set _) ⊆ φ.tiling := by
      rintro ⟨φ, hφ⟩
      let Q := hmsosRgRotate L.pattern
      have hp : (hmsosRgPlanarEdges Q).image (projectPeriodicTile n a b) = U := by
        rw [hmsosRgRotate_edges, Finset.image_image]
        exact L.projects
      have hi : Set.InjOn (projectPeriodicTile n a b) (hmsosRgPlanarEdges Q : Set _) := by
        intro x hx y hy hxy
        rw [hmsosRgRotate_edges] at hx hy
        obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hy
        exact congrArg sortingRotateEdge (L.injective he' hf' hxy)
      exact he ⟨⟨⟨hmsosRgPlanarEdges Q, ⟨φ, hφ⟩, hmsosRgPlanarEdges_connected Q⟩, hp, hi⟩⟩
    rw [sosCanonicalCoefficients_small_unextendable K hK B U hs he]
    simp only [sosRGPlanarParts, dite_eq_right hnon]

end

/-- The native SOS torus coefficient, including its thin and fat parts,
agrees with a size-preserving black-first lift below a uniform linear
threshold. The lift is the one used by the generic locality fields. -/
theorem sosRgTemperatureCommonBulk (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ cstar : ℝ, 0 < cstar ∧
    ∀ β cutoff T (hT : T ∈ sosRgTemperatureTori K β cutoff) (P : RGTorusPattern T),
      (rgTorusPatternSize P : ℝ) < cstar * (T.scale : ℝ) →
      ∃ Q : RGPlanarPattern,
        (∀ e, e ∈ P.1 ↔ ∃ f ∈ Q.1.1, e = rgPlanarEdgeOrbit T f) ∧
        rgTorusPatternSize P = rgPlanarPatternSize Q ∧
        sosRgTemperatureTorusParts K hK β cutoff T hT P = sosRGPlanarParts β Q := by
  obtain ⟨cstar, hcstar, hsmall⟩ := sosRgSmall_of_size K hK
  refine ⟨cstar, hcstar, ?_⟩
  rintro β cutoff T ⟨⟨n, a, b⟩, hp, rfl⟩ P hs
  let T := hmsosRgTorusShape n a b
  let hL : rgPeriodLattice T.basis = diagonalLattice n a b := hmsosRgPeriodBasis_lattice n a b
  have hn : 1000 ≤ (n : ℕ) := (le_max_left _ _).trans hp.1
  let L := sosRgFixedSmallLift K hK T n a b hn hL P (hsmall T n a b rfl hL P hs)
  refine ⟨hmsosRgRotate L.pattern, L.generic_projects T n a b hL P, ?_, ?_⟩
  · rw [hmsosRgRotate_size, L.card]
    exact (hmsosRgPattern_card T n a b hL P.1).symm
  · obtain ⟨B⟩ := hp.2.2
    rw [sosRgTemperatureTorusParts_diagonal K hK β cutoff (n,a,b) hp B P]
    exact sosRgFixedSmallLift_parts K hK T n a b hn hL P _ β B

end TiltedIsing.Impl.RG
