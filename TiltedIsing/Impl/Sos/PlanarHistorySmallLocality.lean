-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLiftComparison
public import TiltedIsing.Impl.Sos.PlanarHistorySmallnessScales
public import TiltedIsing.Impl.Sos.PlanarHistoryBulkCoefficient

/-! # Comparison with the literal reference-free bulk history sums

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The positive smallness
constant is chosen before beta and the admissible size threshold. Every
compatible containing reference supplies a connected finite planar lift
whose literal full/thin/fat history sums equal the actual periodic ones.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistorySmallLocalityTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Periodic coefficient agreement with a connected planar lift,
separately for the three literal history sums. The smallness constant
is uniform over all periods with the specified positive slope lower bound;
the size threshold is after beta and before every reference or pattern. -/
theorem sosPlanarSmallLocality_periodicComparison (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      n₀ ≤ (n : ℕ) → c * (n : ℝ) ≤ Θ₁ → c * (n : ℝ) ≤ Θ₂ →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        HasFlatDiameter n Θ₁ Θ₂
          (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) →
        ∃ Q : SosPlanarHistoryPattern,
          Q.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q.tiles : Set _) ∧
          (sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P,
            sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P,
            sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) = sosPlanarEnlargedParts β Q := by
  obtain ⟨η, hη, hηn⟩ := planarHistory_smallness_scales c hc hc1
  refine ⟨η, hη, ?_⟩
  intro β
  let M := 75 + 6 * |historyRadius β + 11|
  obtain ⟨N, hN⟩ := hηn M
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hθ₁ hθ₂ B φ hφ P hP hconn hdiam
  let D := η * (n : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hscale := hN n hn D le_rfl
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hcn : c * (n : ℝ) ≤ (n : ℝ) := by nlinarith
  have hsmall : 30 * D + 75 < c * (n : ℝ) := by
    dsimp [M] at hscale
    nlinarith [abs_nonneg (historyRadius β + 11)]
  have htube : 6 * (D + historyRadius β + 11) < (n : ℝ) := by
    dsimp [M] at hscale
    nlinarith [le_abs_self (historyRadius β + 11)]
  have hne : P.Nonempty := by
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨t, ht, _⟩ := Finset.mem_biUnion.mp v.property
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hne
  obtain ⟨e, he, heP⟩ := hP ht
  let center := triangleCenter e.1
  have heP' : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := heP.symm ▸ ht
  have hadj : honeycomb.Adj e.1 e.2 :=
    (planarHistory_reference φ hφ).isPerfectMatching.1 e he
  have hcenter := selectedTile_centroid_mem_region P e hadj heP' e.1 (Or.inl rfl)
  let T := physicalOutputLift (physicalFootprintReference φ hφ) P center (D+1)
  have hT : (T : Set _) ⊆ surfacePlaquetteImage φ.1 := fun e he =>
    ((mem_physicalOutputLift _ _ _ _ _).mp he).2.2.1
  have hTconn := physicalOutputLift_connected (physicalFootprintReference φ hφ) P hP center D hscale.2 hdiam hcenter hconn
  let Q : SosPlanarHistoryPattern := ⟨T, ⟨planarHistory_reference φ hφ, hT⟩, hTconn⟩
  refine ⟨Q, physicalOutputLift_image (physicalFootprintReference φ hφ) P hP center D hdiam hcenter,
    physicalOutputLift_projection_injective _ _ _ _ (by linarith [hscale.2]), ?_⟩
  have heq := planarHistory_physicalLift_coefficientComparison B φ hφ P ⟨t, ht⟩ hP center D hdiam hcenter
    c hc hc1 hθ₁ hθ₂ hsmall htube
  have hbulk := sosPlanarEnlargedParts_eq_literal β B.radiusLower Q (planarHistory_reference φ hφ) hT
  exact (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)).trans hbulk.symm

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySmallLocality

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosPlanarSmallLocality_periodicComparison`

```lean
theorem sosPlanarSmallLocality_periodicComparison (c: ℝ) (hc: 0 < c) (hc1 : c ≤ 1):
 ∃ η : ℝ, 0 < η ∧ ∀ β : ℝ, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
 n₀ ≤ (n: ℕ) → c * (n: ℝ) ≤ Θ₁ → c * (n: ℝ) ≤ Θ₂ →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) (η * (n: ℝ)) →
 ∃ Q: SosPlanarHistoryPattern,
 Q.tiles.image (projectPeriodicTile n Θ₁ Θ₂) = P ∧
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Q.tiles: Set _) ∧
 (sosEnlargedCoefficients (φ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
