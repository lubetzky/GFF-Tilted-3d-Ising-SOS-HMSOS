-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputCoefficients
public import TiltedIsing.Impl.RG.PeriodicLocalityOutputGeometry

/-! # Locality with prescribed monodromy

The source node Lemma 4.10 [`lem:periodic-locality`], with the
planar comparison proved by the actual family bijection of the proof of Lemma 4.10 [`lem:periodic-locality`].
There is no large-n premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance localityNodeTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A connected planar lift of P in the planar sorting coordinates of
the physical reference, the proof of Lemma 4.10 [`lem:periodic-locality`]. Rotation is the isometry induced
by the physical cyclic coordinate change; every tile is an actual face. -/
def IsPeriodicPlanarLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (T : Finset (HexVertex × HexVertex)) : Prop :=
  (T : Set _) ⊆ (periodicSortingPlanarReference φ).tiling ∧
    T.image (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P ∧
    Set.InjOn (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) (T : Set _) ∧
    (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected

/-- Lemma 4.10 [`lem:periodic-locality`]. Full, thin and fat periodic
coefficients are reference independent. The same three coefficients equal
the planar coefficients of the connected lift whenever diam(P) ≤ η n,
with η chosen solely from the slope set, before β and every period.
There is no large-n hypothesis. -/
theorem periodicLocality (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      ∀ (β : ℝ) (hR : 2 ≤ historyRadius β)
        (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
      (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      (periodicHmsosCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β) hR P =
        periodicHmsosCoefficient β ψ (historyBudget β) (historyLength β) (historyRadius β) hR P ∧
      periodicHmsosThinCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
        (historyThinThreshold β) hR P =
        periodicHmsosThinCoefficient β ψ (historyBudget β) (historyLength β) (historyRadius β)
          (historyThinThreshold β) hR P ∧
      periodicHmsosFatCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
        (historyThinThreshold β) hR P =
        periodicHmsosFatCoefficient β ψ (historyBudget β) (historyLength β) (historyRadius β)
          (historyThinThreshold β) hR P) ∧
      (HasFlatDiameter n Θ₁ Θ₂
        (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η*(n : ℕ)) →
        ∃ T : Finset (HexVertex × HexVertex), IsPeriodicPlanarLift φ P T ∧
          periodicHmsosCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β) hR P =
            mixedCoefficient (periodicSortingPlanarReference φ) β hR T ∧
          periodicHmsosThinCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
            (historyThinThreshold β) hR P = mixedThinCoefficient (periodicSortingPlanarReference φ) β hR T ∧
          periodicHmsosFatCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
            (historyThinThreshold β) hR P = mixedFatCoefficient (periodicSortingPlanarReference φ) β hR T) := by
  classical
  obtain ⟨η,hη,hchart⟩ := periodicLocality_outputChart K hK
  refine ⟨η,hη,?_⟩
  intro n Θ₁ Θ₂ hs β hR φ ψ P hPφ hPψ hconn
  refine ⟨periodicLocality_hmsosReferenceIndependent β φ ψ _ _ _ _ hR P hPφ hPψ hconn,?_⟩
  intro hdiam
  have hne : P.Nonempty := by
    obtain ⟨v⟩ := hconn.nonempty
    obtain ⟨t,ht,_⟩ := Finset.mem_biUnion.mp v.property
    exact ⟨t,ht⟩
  obtain ⟨c⟩ := hchart n Θ₁ Θ₂ hs φ P hne hPφ hdiam
  have hper : 6*(c.radius+1) < (n : ℕ) := by linarith [c.period]
  refine ⟨c.pattern,⟨sortingOutputLift_subset_tiling φ P c.center c.radius,
    sortingOutputLift_image φ P c.occurs c.center c.radius c.diameter c.center_mem,
    sortingOutputLift_projection_injective φ P c.center c.radius hper,
    c.pattern_connected hconn⟩,?_⟩
  exact c.coefficients β hR

end
end TiltedIsing.Impl.RG

/-!
## `lem:periodic-locality`

```lean
theorem periodicLocality (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      ∀ (β : ℝ) (hR : 2 ≤ historyRadius β)
        (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
      (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      (periodicHmsosCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β) hR P =
        periodicHmsosCoefficient β ψ (historyBudget β) (historyLength β) (historyRadius β) hR P ∧
      periodicHmsosThinCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
        (historyThinThreshold β) hR P =
        periodicHmsosThinCoefficient β ψ (historyBudget β) (historyLength β) (historyRadius β)
          (historyThinThreshold β) hR P ∧
      periodicHmsosFatCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
        (historyThinThreshold β) hR P =
        periodicHmsosFatCoefficient β ψ (historyBudget β) (historyLength β) (historyRadius β)
          (historyThinThreshold β) hR P) ∧
      (HasFlatDiameter n Θ₁ Θ₂
        (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η*(n : ℕ)) →
        ∃ T : Finset (HexVertex × HexVertex), IsPeriodicPlanarLift φ P T ∧
          periodicHmsosCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β) hR P =
            mixedCoefficient (periodicSortingPlanarReference φ) β hR T ∧
          periodicHmsosThinCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
            (historyThinThreshold β) hR P = mixedThinCoefficient (periodicSortingPlanarReference φ) β hR T ∧
          periodicHmsosFatCoefficient β φ (historyBudget β) (historyLength β) (historyRadius β)
            (historyThinThreshold β) hR P = mixedFatCoefficient (periodicSortingPlanarReference φ) β hR T)
```

* Fixed compact slope set: K and CompactPositiveSlopes K; the slope-membership
  premise is on the two physical slope ratios.
* Constant scope: ∃ η, 0 < η precedes every period, β, reference and pattern.
* Physical torus and compatible references: n, Θ₁, Θ₂ and φ, ψ are the PeriodicFootprintReference carrier with the prescribed physical periods.
* Connected P occurring in both references: the two image-subset premises
  and connectedness of the induced graph on periodicPatternSupport P.
* Full coefficient independence: the first equality in the first conjunct.
* Separate thin and fat independence: the next two equalities, at exactly
  the history scales and historyThinThreshold.
* Printed smallness condition: HasFlatDiameter of the whole closed covered
  region at η*n is the premise of the second conjunct. No large-n bound.
* Planar lift: the existential T satisfies IsPeriodicPlanarLift, requiring
  actual reference-face membership, exact projection onto P, injectivity
  and connectedness by paths inside its own triangle support. The fixed
  sorting rotation is the physical cyclic coordinate isometry.
* Planar coefficient agreement: the final three equalities are the actual
  mixedCoefficient, mixedThinCoefficient and mixedFatCoefficient sums on T.
* The scale premise hR is the history-scale radius regime; no
  family-bijection, activity, chart, connectivity-of-candidates or
  nonemptiness hypothesis is added. All are discharged in the proof.

-/
