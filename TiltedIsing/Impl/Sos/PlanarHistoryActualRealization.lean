-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicComparison
public import TiltedIsing.Impl.Sos.PlanarHistoryRealizationCoefficient
public import TiltedIsing.Impl.Sos.SmallLocalityFaceWindow

/-! # Literal planar coefficients realized by actual periodic source sums

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Arbitrarily large auxiliary
admissible sectors realize the full local reference mask and a common
history window. The source scales, complete summand tests and exact
pattern cardinality are all constructed, permitting envelope transfer.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryActualRealizationTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A finite complete pattern has one uniform bound on both endpoint
centroid distances, without assuming a particular containing reference. -/
theorem planarHistory_finite_centroid_bound (Q : Finset (HexVertex × HexVertex)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ a ∈ Q, periodDistance true (triangleCenter a.1) 0 ≤ r ∧
      periodDistance true (triangleCenter a.2) 0 ≤ r := by
  let f := fun a : HexVertex × HexVertex =>
    dist (diagonalEuclidean (triangleCenter a.1)) (diagonalEuclidean 0) +
      dist (diagonalEuclidean (triangleCenter a.2)) (diagonalEuclidean 0)
  refine ⟨∑ a ∈ Q, f a, Finset.sum_nonneg (fun a _ => by dsimp [f]; positivity), ?_⟩
  intro a ha
  have hh : f a ≤ ∑ b ∈ Q, f b := Finset.single_le_sum (fun b _ => by dsimp [f]; positivity) ha
  rw [planarHistory_periodDistance_eq_dist, planarHistory_periodDistance_eq_dist]
  dsimp [f] at hh
  exact ⟨by linarith [dist_nonneg (x := diagonalEuclidean (triangleCenter a.2)) (y := diagonalEuclidean 0)],
    by linarith [dist_nonneg (x := diagonalEuclidean (triangleCenter a.1)) (y := diagonalEuclidean 0)]⟩

/-- The literal bulk history sums, in all three parts, are actual periodic
source sums in every sufficiently large auxiliary equal-slope sector.
Every auxiliary pattern has exactly the original number of tiles. -/
theorem planarHistory_literal_actualPeriodic_realization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PlanarFootprintReference) (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ φ.tiling) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ (ψ : PeriodicTorusSurface N N N) (hψ : IsMonotoneSurface ψ.1)
        (S : SosEnlargedCoefficientScales N N N β),
        (Q.image (projectPeriodicTile N N N)).card = Q.card ∧
        sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S (Q.image (projectPeriodicTile N N N)) =
          sosPlanarEnlargedCoefficientAt φ β Q ∧
        sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S (Q.image (projectPeriodicTile N N N)) =
          sosPlanarEnlargedThinCoefficientAt φ β Q ∧
        sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S (Q.image (projectPeriodicTile N N N)) =
          sosPlanarEnlargedFatCoefficientAt φ β Q := by
  let A := (planarHistory_patternFaces_finite φ Q).toFinset
  let W := A.biUnion (fun q => {q.1.1, q.1.1 + TiltedIsing.unitVec q.1.2})
  obtain ⟨M, hM⟩ := planarHistory_finite_box (A.image (fun q => q.1.1))
  obtain ⟨r, hr, hb⟩ := planarHistory_finite_centroid_bound Q
  obtain ⟨N₁, hN₁⟩ := planarHistory_literal_periodicReference_realization φ β B.radiusLower Q hQ W
  let cw := sosWitnessTorusSystoleConstant
  have hcw : 0 < cw := sosWitnessTorusConstantProperties.2.1
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N₁ : ℝ)
    (max (2 * (M : ℝ) + 14) (max (6 * (r + historyRadius β + 10)) (3 * historyRadius β / cw))))
  refine ⟨k + 1, ?_⟩
  intro N hN
  have hkN : (k : ℝ) < (N : ℝ) := by exact_mod_cast (show k < (N : ℕ) by omega)
  have hlarge := hk.trans hkN
  have hN₁R : (N₁ : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hlarge
  have hrest := (le_max_right _ _).trans_lt hlarge
  have hwidth : 2 * (M : ℝ) + 14 < (N : ℝ) := (le_max_left _ _).trans_lt hrest
  have hrest' := (le_max_right _ _).trans_lt hrest
  have htube : 6 * (r + historyRadius β + 10) < (N : ℝ) := (le_max_left _ _).trans_lt hrest'
  have hrad : 3 * historyRadius β / cw < (N : ℝ) := (le_max_right _ _).trans_lt hrest'
  have hN₁' : N₁ ≤ (N : ℕ) := by exact_mod_cast hN₁R.le
  obtain ⟨ψ, hψ, he, hQψ, hf, ht, hfat⟩ := hN₁ N hN₁'
  let S : SosEnlargedCoefficientScales N N N β := {
    betaPositive := B.betaPositive
    radiusLower := B.radiusLower
    lengthBound := B.lengthBound
    budgetBound := B.budgetBound
    torusRadiusBound := by
      have hm := (div_lt_iff₀ hcw).mp hrad
      have hs := flatTorusSystole_ge_third N N N
      nlinarith [mul_le_mul_of_nonneg_left hs hcw.le] }
  have hends : ∀ q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q},
      ψ.1 q.1.1 = φ.spin q.1.1 ∧ ψ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) = φ.spin (q.1.1 + TiltedIsing.unitVec q.1.2) := by
    intro q hq
    have ha : q ∈ A := (planarHistory_patternFaces_finite φ Q).mem_toFinset.mpr hq
    exact ⟨he _ (Finset.mem_biUnion.mpr ⟨q, ha, by simp⟩), he _ (Finset.mem_biUnion.mpr ⟨q, ha, by simp⟩)⟩
  have hmask := planarHistory_commonLift_of_face_containment φ (planarHistory_reference ψ hψ) Q hQ
    (planarHistory_face_containment_of_endpoints φ (planarHistory_reference ψ hψ) Q hends)
  let L : Fin 3 → ℤ := fun _ => -(M : ℤ)
  let U : Fin 3 → ℤ := fun _ => (M : ℤ)
  have hbox : ∀ q ∈ {q ∈ orientedReferenceFaces ψ.1 | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j := by
    intro q hq j
    have hqφ : q ∈ {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} := by
      rw [hmask]
      exact hq
    have ha : q ∈ A := (planarHistory_patternFaces_finite φ Q).mem_toFinset.mpr hqφ
    have hh := hM q.1.1 (Finset.mem_image.mpr ⟨q, ha, rfl⟩)
    have h₀ : -(M : ℤ) ≤ q.1.1.1 ∧ q.1.1.1 ≤ M := ⟨hh.1.1, hh.2.1⟩
    have h₁ : -(M : ℤ) ≤ q.1.1.2.1 ∧ q.1.1.2.1 ≤ M := ⟨hh.1.2.1, hh.2.2.1⟩
    have h₂ : -(M : ℤ) ≤ q.1.1.2.2 ∧ q.1.1.2.2 ≤ M := ⟨hh.1.2.2, hh.2.2.2⟩
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  have hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ 2 * M := by intro j; dsimp [L, U]; push_cast; linarith
  let G := planarHistory_boxCopyGeometry N N N 1 (by norm_num) le_rfl (by simp) (by simp) L U (2*M) hw (by simpa using hwidth)
  have hparts := G.periodicParts_eq_literal ψ hψ β S S.historyLength_gt_one S.radiusLower Q hQψ hbox 0 r hb htube
  have hinj := planarHistory_tileProjection_injOn_centroidBall (n := N) (Θ₁ := N) (Θ₂ := N)
    (planarHistory_reference ψ hψ) (Q : Set _) hQψ 0 r (by linarith [B.radiusLower]) hb
  exact ⟨ψ, hψ, S, Finset.card_image_iff.mpr hinj, hparts.1.trans hf.symm,
    hparts.2.1.trans ht.symm, hparts.2.2.trans hfat.symm⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryActualRealization

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_finite_centroid_bound`

```lean
theorem planarHistory_finite_centroid_bound (Q: Finset (HexVertex × HexVertex)):
 ∃ r: ℝ, 0 ≤ r ∧ ∀ a ∈ Q, periodDistance true (triangleCenter a.1) 0 ≤ r ∧
 periodDistance true (triangleCenter a.2) 0 ≤ r
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_literal_actualPeriodic_realization`

```lean
theorem planarHistory_literal_actualPeriodic_realization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PlanarFootprintReference) (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ φ.tiling):
 ∃ N₀ : ℕ, ∀ N: ℕ+, N₀ ≤ (N: ℕ) →
 ∃ (ψ : PeriodicTorusSurface N N N) (hψ : IsMonotoneSurface ψ.1)
 (S: SosEnlargedCoefficientScales N N N β),
 (Q.image (projectPeriodicTile N N N)).card = Q.card ∧
 sosEnlargedCoefficients (φ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
