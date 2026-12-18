-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistorySectorPattern

/-! # Derived sector realization of the canonical small local data

§4.2 [`sec:sos-canonical`]. This strengthens the local
realization theorem at the sufficiently small chosen cutoff. It is a
proof ingredient for the all-sector marked carrier, never a premise or
an extra branch restriction of the canonical definition.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryCanonicalSectorExtensionTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- At the chosen uniform compact-slope cutoff, the actual finite local
reference-face data of every small canonical extension have a derived
admissible realization in the prescribed sector. -/
theorem sosCanonicalPlanarExtension_sector_realization (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ (P : Finset (PeriodicTile n Θ₁ Θ₂)), IsSmallSosCanonicalPattern K hK P →
      Nonempty (SosCanonicalPlanarExtension P) → Nonempty (SosCanonicalTorusExtension P) := by
  let c := sosCanonicalSlopeLower K hK
  have hc : 0 < c := (sosCanonicalSlopeLower_properties K hK).1
  let N := max 1000 (⌈1000/c⌉₊+1)
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs P hsmall he
  obtain ⟨E⟩ := he
  have hn1000 : 1000 ≤ (n : ℕ) := (le_max_left _ _).trans hn
  have hnceil : ⌈1000/c⌉₊ < (n : ℕ) := by
    have hh := (le_max_right 1000 (⌈1000/c⌉₊+1)).trans hn
    omega
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hlarge : 1000 < c * (n : ℝ) := by
    have hh : 1000/c < (n : ℝ) := (Nat.le_ceil (1000/c)).trans_lt (by exact_mod_cast hnceil)
    have hh' := (div_lt_iff₀ hc).mp hh
    nlinarith
  have hcs := (sosCanonicalSlopeLower_properties K hK).2.2 _ hs
  have hθ₁ : c*(n : ℝ) ≤ (Θ₁ : ℝ) := (le_div_iff₀ hnpos).mp hcs.1
  have hθ₂ : c*(n : ℝ) ≤ (Θ₂ : ℝ) := (le_div_iff₀ hnpos).mp hcs.2
  have hcn : c*(n : ℝ) ≤ (n : ℝ) :=
    mul_le_of_le_one_left hnpos.le (sosCanonicalSlopeLower_properties K hK).2.1
  let D := sosSmallLocalityCutoff K hK * (n : ℝ)
  have hD : 0 ≤ D := mul_nonneg (sosSmallLocalityCutoff_pos K hK).le hnpos.le
  have hDupper : D ≤ (1/1000:ℝ)*(n : ℝ) :=
    mul_le_mul_of_nonneg_right (sosSmallLocalityCutoff_le K hK) hnpos.le
  have hDslope : D ≤ (c/10000)*(n : ℝ) :=
    mul_le_mul_of_nonneg_right (sosSmallLocalityCutoff_le_slope K hK) hnpos.le
  have hper : 6*(D+2) < (n : ℝ) := by nlinarith
  obtain ⟨root⟩ := E.pattern.connected.nonempty
  have hb := E.centroid_bounds D hD hper hsmall root.val root.property
  have hwidth : ∀ q ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles},
      ∀ r ∈ {q ∈ orientedReferenceFaces E.reference.spin | SosFinitePlanarHistory.faceTile q ∈ E.pattern.tiles},
      ∀ j : Fin 3, |(cubeCoord q.1.1 j : ℝ) - (cubeCoord r.1.1 j : ℝ)| ≤ 30*D+61 := by
    intro q hq r hr j
    have hqb := hb (SosFinitePlanarHistory.faceTile q).1
      ((mem_triangleSupport_iff _ _).mpr ⟨_, hq.2, Or.inl rfl⟩)
    have hrb := hb (SosFinitePlanarHistory.faceTile r).1
      ((mem_triangleSupport_iff _ _).mpr ⟨_, hr.2, Or.inl rfl⟩)
    have hh := planarHistory_face_coordinate_width_of_centroid_bounds E.reference
      (triangleCenter root.val) (D+1) q r hq.1 hr.1 hqb hrb j
    linarith
  have hshort : 2*((30*D+61)+2) < c*(n : ℝ) := by nlinarith
  exact E.torusExtension_of_faceWidth (30*D+61) (by positivity) hwidth
    (hshort.trans_le hcn) (hshort.trans_le hθ₁) (hshort.trans_le hθ₂)

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalSectorExtension

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosCanonicalPlanarExtension_sector_realization`

```lean
theorem sosCanonicalPlanarExtension_sector_realization (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (P: Finset (PeriodicTile n Θ₁ Θ₂)), IsSmallSosCanonicalPattern K hK P →
 Nonempty (SosCanonicalPlanarExtension P) → Nonempty (SosCanonicalTorusExtension P)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
