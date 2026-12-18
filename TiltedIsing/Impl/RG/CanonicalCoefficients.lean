-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityNode
public import TiltedIsing.Impl.RG.PeriodicMarkedActivity

/-! # Canonical coefficients on torus partial matchings

§4.1.1 [`sec:canonical-extension`], Proposition 4.15 [`prop:interface-perturbed-positive-completion`]. Small patterns use their
extendable connected planar lift even when no compatible physical-sector
tiling contains them. Large patterns use the reference-independent
periodic coefficient in that sector, and the remaining cases receive zero.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable
local instance canonicalCoefficientsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The fixed positive cutoff from locality, depending only on the compact
slope set, Lemma 4.10 [`lem:periodic-locality`]. It is capped at
`1/1000` to retain one-sheet geometry of connected planar lifts. -/
def periodicLocalityCutoff (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) : ℝ :=
  min (Classical.choose (periodicLocality K hK)) (1/1000)

theorem periodicLocalityCutoff_pos (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    0 < periodicLocalityCutoff K hK :=
  lt_min (Classical.choose_spec (periodicLocality K hK)).1 (by norm_num)

/-- Shrinking the locality cutoff retains the source planar comparison. -/
theorem periodicLocalityCutoff_le_locality (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    periodicLocalityCutoff K hK ≤ Classical.choose (periodicLocality K hK) := min_le_left _ _

/-- An absolute upper bound keeps the connected planar lifts in one sheet. -/
theorem periodicLocalityCutoff_le (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    periodicLocalityCutoff K hK ≤ 1/1000 := min_le_right _ _

/-- The source's smallness criterion uses the diameter of the whole
closed lozenge region on the diagonal torus, §4.1.1 [`sec:canonical-extension`]. -/
def IsSmallCanonicalPattern (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Prop :=
  HasFlatDiameter n Θ₁ Θ₂
    (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (periodicLocalityCutoff K hK * (n : ℕ))

/-- An extendable connected planar lift, §4.1.1 [`sec:canonical-extension`]. The pattern
uses the honeycomb edges; projection includes the same fixed
physical sorting rotation as the locality comparison. A full planar
reference is required, with no prescribed torus-periodicity requirement. -/
structure CanonicalPlanarExtension {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) where
  pattern : Finset (HexVertex × HexVertex)
  reference : PlanarFootprintReference
  in_reference : (pattern : Set _) ⊆ reference.tiling
  connected : (honeycomb.induce (triangleSupport pattern : Set HexVertex)).Connected
  projects : pattern.image (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P
  injective : Set.InjOn (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) (pattern : Set _)

/-- Read all three planar coefficient parts on the same chosen planar
extension. This is exactly the source full/thin/fat rule at §4.1.1 [`sec:canonical-extension`]. -/
def CanonicalPlanarExtension.coefficients {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P)
    (β : ℝ) (hR : 2 ≤ historyRadius β) : ENNReal × ENNReal × ENNReal :=
  (mixedCoefficient E.reference β hR E.pattern,
    mixedThinCoefficient E.reference β hR E.pattern,
    mixedFatCoefficient E.reference β hR E.pattern)

/-- Read the three actual physical periodic parts using one compatible
reference, §4.1.1 [`sec:canonical-extension`]. -/
def canonicalPeriodicParts {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal × ENNReal × ENNReal :=
  (periodicHmsosCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β) hR P,
    periodicHmsosThinCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
      (historyThinThreshold β) hR P,
    periodicHmsosFatCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
      (historyThinThreshold β) hR P)

/-- Proposition 4.15 [`prop:interface-perturbed-positive-completion`], §4.1.1 [`sec:canonical-extension`]: the canonical full,
thin and fat coefficients, with a common choice in every branch. Planar
extendability is a property of the pattern. It does not require a reference
in the prescribed torus sector. Nonextendable small patterns and large
patterns absent from that sector receive exactly the source zero value. -/
def canonicalCoefficients (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal × ENNReal × ENNReal :=
  if IsSmallCanonicalPattern K hK P then
    if h : Nonempty (CanonicalPlanarExtension P) then
      (Classical.choice h).coefficients β hR
    else (0,0,0)
  else
    if h : PeriodicPatternExtendable P then
      canonicalPeriodicParts β hR (Classical.choose h) P
    else (0,0,0)

/-- The small-pattern case applies without any physical-sector
extendability assumption (§4.1.1 [`sec:canonical-extension`]). -/
theorem canonicalCoefficients_small (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : IsSmallCanonicalPattern K hK P)
    (he : Nonempty (CanonicalPlanarExtension P)) :
    canonicalCoefficients K hK β hR P = (Classical.choice he).coefficients β hR := by
  simp only [canonicalCoefficients,if_pos hs,dif_pos he]

/-- The large-pattern branch is independent of the chosen compatible
reference, separately for all three coefficient parts (§4.1.1 [`sec:canonical-extension`]). -/
theorem canonicalCoefficients_large (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : ¬ IsSmallCanonicalPattern K hK P)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (hφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    canonicalCoefficients K hK β hR P = canonicalPeriodicParts β hR φ P := by
  have he : PeriodicPatternExtendable P := ⟨φ,hφ⟩
  simp only [canonicalCoefficients,if_neg hs,dif_pos he]
  obtain ⟨hf,ht,hfat⟩ := periodicLocality_hmsosReferenceIndependent β (Classical.choose he) φ
    _ _ _ _ hR P (Classical.choose_spec he) hφ hc
  exact Prod.ext hf (Prod.ext ht hfat)

/-- A small pattern with no planar extension receives zero in every part. -/
theorem canonicalCoefficients_small_unextendable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : IsSmallCanonicalPattern K hK P)
    (he : ¬ Nonempty (CanonicalPlanarExtension P)) :
    canonicalCoefficients K hK β hR P = (0,0,0) := by
  simp only [canonicalCoefficients,if_pos hs,dif_neg he]

/-- A large pattern in no compatible matching receives zero in every part. -/
theorem canonicalCoefficients_large_unextendable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hs : ¬ IsSmallCanonicalPattern K hK P)
    (he : ¬ PeriodicPatternExtendable P) :
    canonicalCoefficients K hK β hR P = (0,0,0) := by
  simp only [canonicalCoefficients,if_neg hs,dif_neg he]

/-- The physical planar lift supplied by locality is a genuine planar
extension object for the canonical small-pattern case. -/
def LocalityOutputChart.canonicalPlanarExtension {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P)
    (hP : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    CanonicalPlanarExtension P where
  pattern := c.pattern
  reference := periodicSortingPlanarReference φ
  in_reference := sortingOutputLift_subset_tiling φ P c.center c.radius
  connected := c.pattern_connected hP
  projects := sortingOutputLift_image φ P c.occurs c.center c.radius c.diameter c.center_mem
  injective := sortingOutputLift_projection_injective φ P c.center c.radius (by linarith [c.period])

end
end TiltedIsing.Impl.RG

/-!
## Proposition 4.15 [`prop:interface-perturbed-positive-completion`]

```lean
def canonicalCoefficients (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal × ENNReal × ENNReal :=
  if IsSmallCanonicalPattern K hK P then
    if h : Nonempty (CanonicalPlanarExtension P) then
      (Classical.choice h).coefficients β hR
    else (0,0,0)
  else
    if h : PeriodicPatternExtendable P then
      canonicalPeriodicParts β hR (Classical.choose h) P
    else (0,0,0)
```

* Fixed β and physical torus Γ: β, hR and the implicit positive indices n, Θ₁, Θ₂.
* Fixed compact physical slope set: K and hK; periodicLocalityCutoff is
  chosen from periodicLocality and is positive, independently of β and Γ.
* For every connected partial matching P: the definition is total on the
  existing finite torus tile carrier, hence in particular on that class.
* Smallness: IsSmallCanonicalPattern is the printed whole-region diameter
  condition with the locality cutoff η_* n.
* Small and planar extendable: Nonempty (CanonicalPlanarExtension P)
  means existence of a connected planar lift in a full planar reference;
  it carries exact injective projection onto P. Its planar coefficients
  are used, without a physical-sector extension requirement.
* Nonsmall and in the physical sector: PeriodicPatternExtendable P is
  the existing existential compatible-reference condition. The actual
  periodic coefficients of a chosen such reference are used.
* Otherwise zero: the two explicit zero triples cover a small
  nonextendable lift and a nonsmall pattern absent from the physical sector.
* Same rule for thin and fat: the triple has components (full, thin, fat),
  all on the same selected extension/reference and the same scales.
* The second branch is independent of the chosen compatible reference:
  canonicalCoefficients_large proves equality to any such reference on
  every connected P, using all three locality equalities.
* The definition is valid for every n; the source's here-and-below
  large-volume regime is a restriction of this total definition.

This definition chooses a connected planar lift and a planar reference in
its first branch. `CanonicalLiftChoice.lean` proves that the definition
agrees with every admissible planar extension in the source standing
large-volume regime (`n ≥ 1000`), separately for all three coefficient
parts. Its statement records the cutoff cap and the explicit volume
threshold. Completion/partition-function agreement is a separate result.
-/
