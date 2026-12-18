-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLiteralBox
public import TiltedIsing.Impl.Sos.PlanarHistoryFaceBox
public import TiltedIsing.Impl.Lozenge.GeometryDiameter

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- A vertical graph displacement confined to an integer interval is at most
its number of integer levels. -/
theorem columnHeight_sub_le_of_changes_in_interval (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (z : Square) (L U : ℤ) (hLU : L ≤ U)
    (hc : ∀ k, σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) → L ≤ k ∧ k ≤ U) :
    |TiltedIsing.columnHeight σ z - TiltedIsing.columnHeight τ z| ≤ U - L + 1 := by
  let a := TiltedIsing.columnHeight σ z
  let b := TiltedIsing.columnHeight τ z
  have ha (k) := hσ z k
  have hb (k) := hτ z k
  change |a - b| ≤ _
  rcases lt_trichotomy a b with hab | hab | hab
  · have h₁ := hc a (by rw [ha a, hb a]; simp [a, b] at hab ⊢; omega)
    have h₂ := hc (b - 1) (by rw [ha (b-1), hb (b-1)]; simp [a, b] at hab ⊢; omega)
    rw [abs_of_nonpos (by omega)]
    omega
  · simp [hab]
    omega
  · have h₁ := hc b (by rw [ha b, hb b]; simp [a, b] at hab ⊢; omega)
    have h₂ := hc (a - 1) (by rw [ha (a-1), hb (a-1)]; simp [a, b] at hab ⊢; omega)
    rw [abs_of_nonneg (by omega)]
    omega

/-- Vertical antitone states with ends are actual height graphs. -/
theorem sosColumnCarrier_verticalGraph (σ : Cube → Bool) (he : HasFiberEnds 2 σ)
    (ha : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  have hh := axisHeightGraph_of_antitone 2 σ ha he
  intro z k
  have h := hh z k
  change σ (z.1, z.2, k) = decide (k < charge (column σ z)) at h
  have heq : charge (column σ z) = TiltedIsing.columnHeight σ z := by
    simpa only [column, fiber, setCubeCoord] using charge_column_eq_columnHeight σ z
  rw [heq] at h
  exact h

/-- The physical face coordinate width of a connected pattern is linear
in its number of tiles; all constants are absolute (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosColumnCarrier_face_width (φ : PlanarFootprintReference)
    (A : Finset OrientedReferenceFace) (hA : (A : Set _) ⊆ orientedReferenceFaces φ.spin)
    (hconn : (honeycomb.induce
      (triangleSupport (A.image SosFinitePlanarHistory.faceTile) : Set _)).Connected)
    (q r : OrientedReferenceFace) (hq : q ∈ A) (hr : r ∈ A) (j : Fin 3) :
    |(cubeCoord q.1.1 j : ℝ) - (cubeCoord r.1.1 j : ℝ)| ≤ 300 * A.card + 31 := by
  let Q := A.image SosFinitePlanarHistory.faceTile
  have hm (t : OrientedReferenceFace) (ht : t ∈ A) :
      triangleCenter (SosFinitePlanarHistory.faceTile t).1 ∈ coveredRegion (Q : Set _) := by
    exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨t, ht, rfl⟩,
      Or.inl (triangleCenter_mem_region _)⟩
  have hdist : periodDistance true
      (diagonalCoordinates (planarHistory_faceCenter q))
      (diagonalCoordinates (planarHistory_faceCenter r)) ≤ 20 * A.card + 2 := by
    have hd := coveredRegion_diam_le_supportCells 1 Q hconn
    have hc : (supportCells 1 (triangleSupport Q)).card ≤ 2 * A.card :=
      (card_supportCells_le 1 _).trans ((card_triangleSupport_le Q).trans
        (Nat.mul_le_mul_left 2 (Finset.card_image_le)))
    have hh := Metric.dist_le_diam_of_mem
      (coveredRegion_isBounded Q (by
        intro e he
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
        exact φ.isPerfectMatching.1 _ ⟨⟨t.1,
          (orientedReferenceFace_positive_of_monotone φ.spin (planarHistory_reference_orders φ) t (hA ht)).2⟩, rfl⟩))
      (Set.mem_image_of_mem _ (hm q hq)) (Set.mem_image_of_mem _ (hm r hr))
    have hq' := planarHistory_faceCenter_centroid_distance q
    have hr' := planarHistory_faceCenter_centroid_distance r
    rw [periodDistance_eq_orthonormal_dist] at hq' hr' ⊢
    have ht₁ := dist_triangle (diagonalEuclideanEquiv (diagonalCoordinates (planarHistory_faceCenter q)))
      (diagonalEuclideanEquiv (triangleCenter (SosFinitePlanarHistory.faceTile q).1))
      (diagonalEuclideanEquiv (diagonalCoordinates (planarHistory_faceCenter r)))
    have ht₂ := dist_triangle (diagonalEuclideanEquiv (triangleCenter (SosFinitePlanarHistory.faceTile q).1))
      (diagonalEuclideanEquiv (triangleCenter (SosFinitePlanarHistory.faceTile r).1))
      (diagonalEuclideanEquiv (diagonalCoordinates (planarHistory_faceCenter r)))
    rw [dist_comm] at hr'
    have hc' : ((supportCells 1 (triangleSupport Q)).card : ℝ) ≤ 2 * A.card := by exact_mod_cast hc
    norm_num at hd
    change dist (diagonalEuclideanEquiv _) (diagonalEuclideanEquiv _) ≤ _ at hh
    linarith
  have hh := planarHistory_faceCoordinate_distance φ q r (hA hq) (hA hr) j
  linarith

/-- Quantitative planar part of the column-confinement argument, on the
actual carried-footprint carrier (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosColumnCarrier_planar_of_footprints (φ : PlanarFootprintReference)
    (A : Finset OrientedReferenceFace) (hne : A.Nonempty)
    (hA : (A : Set _) ⊆ orientedReferenceFaces φ.spin)
    (hconn : (honeycomb.induce
      (triangleSupport (A.image SosFinitePlanarHistory.faceTile) : Set _)).Connected)
    (h : SosFinitePlanarHistory φ) (hP : ∀ d, h.assignedFootprint d ⊆ (A : Set _)) :
    let L := planarHistory_faceBoxLower A hne
    let U := planarHistory_faceBoxUpper A hne
    (∀ c, (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
      ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
    (∀ z : Square,
      (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
      |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
        700 * A.card) := by
  intro L U
  have hb := planarHistory_faceBox_bounds A hne
  have hwidth : ((U 2 - L 2 : ℤ) : ℝ) ≤ 300 * A.card + 31 :=
    planarHistory_faceBox_width A hne _ (fun q hq r hr j => sosColumnCarrier_face_width φ A hA hconn q r hq hr j) 2
  have hLU : L 2 ≤ U 2 := by
    obtain ⟨q, hq⟩ := hne
    exact (hb q hq 2).1.trans (hb q hq 2).2
  have hH (c) (hc : h.intermediate.1 c ≠ φ.spin c) :=
    h.outer_box (A : Set _) (fun a => hP (Sum.inl a)) L U hb c hc
  have hS (c) (hc : h.finalState.1 c ≠ h.intermediate.1 c) :=
    h.final_relative_box (A : Set _) hP L U hb c hc
  refine ⟨?_, ?_⟩
  · intro c hc j
    rcases hc with hc | hc
    · have hh := hH c hc j
      omega
    · exact hS c hc j
  · intro z
    have hgφ := sosColumnCarrier_verticalGraph φ.spin (φ.ends 2) (planarHistory_reference_orders φ).2.2
    have hgH := sosColumnCarrier_verticalGraph h.intermediate.1
      (planarHistory_state_ends h.intermediate 2 (φ.ends 2)) h.spinConstraints.2.2.2.1
    have hgS := sosColumnCarrier_verticalGraph h.finalState.1
      (planarHistory_state_ends h.finalState 2 (φ.ends 2)) h.spinConstraints.2.2.2.2
    have h₁ := columnHeight_sub_le_of_changes_in_interval _ _ hgH hgφ z (L 2 - 1) (U 2 + 1)
      (by omega) (fun k hk => by
        have hh := hH (z.1,z.2,k) hk 2
        change L 2 ≤ k ∧ k ≤ U 2 at hh
        exact ⟨by omega, by omega⟩)
    have h₂ := columnHeight_sub_le_of_changes_in_interval _ _ hgS hgH z (L 2 - 1) (U 2 + 1)
      (by omega) (fun k hk => by simpa [cubeCoord] using hS (z.1,z.2,k) hk 2)
    have h₁' : (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) ≤
        (U 2 : ℝ) - L 2 + 3 := by
      have hh : |TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| ≤ U 2 - L 2 + 3 := by omega
      exact_mod_cast hh
    have h₂' : (|TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| : ℝ) ≤
        (U 2 : ℝ) - L 2 + 3 := by
      have hh : |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤ U 2 - L 2 + 3 := by omega
      exact_mod_cast hh
    have ha : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr hne
    push_cast at hwidth ⊢
    linarith

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `columnHeight_sub_le_of_changes_in_interval`

```lean
theorem columnHeight_sub_le_of_changes_in_interval (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (z : Square) (L U : ℤ) (hLU : L ≤ U)
    (hc : ∀ k, σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) → L ≤ k ∧ k ≤ U) :
    |TiltedIsing.columnHeight σ z - TiltedIsing.columnHeight τ z| ≤ U - L + 1
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnCarrier_verticalGraph`

```lean
theorem sosColumnCarrier_verticalGraph (σ : Cube → Bool) (he : HasFiberEnds 2 σ)
    (ha : AntitoneIn 2 σ) : IsGraphConfiguration σ
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnCarrier_face_width`

```lean
theorem sosColumnCarrier_face_width (φ : PlanarFootprintReference)
    (A : Finset OrientedReferenceFace) (hA : (A : Set _) ⊆ orientedReferenceFaces φ.spin)
    (hconn : (honeycomb.induce
      (triangleSupport (A.image SosFinitePlanarHistory.faceTile) : Set _)).Connected)
    (q r : OrientedReferenceFace) (hq : q ∈ A) (hr : r ∈ A) (j : Fin 3) :
    |(cubeCoord q.1.1 j : ℝ) - (cubeCoord r.1.1 j : ℝ)| ≤ 300 * A.card + 31
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.

### `sosColumnCarrier_planar_of_footprints`

```lean
theorem sosColumnCarrier_planar_of_footprints (φ : PlanarFootprintReference)
    (A : Finset OrientedReferenceFace) (hne : A.Nonempty)
    (hA : (A : Set _) ⊆ orientedReferenceFaces φ.spin)
    (hconn : (honeycomb.induce
      (triangleSupport (A.image SosFinitePlanarHistory.faceTile) : Set _)).Connected)
    (h : SosFinitePlanarHistory φ) (hP : ∀ d, h.assignedFootprint d ⊆ (A : Set _)) :
    let L := planarHistory_faceBoxLower A hne
    let U := planarHistory_faceBoxUpper A hne
    (∀ c, (h.intermediate.1 c ≠ φ.spin c ∨ h.finalState.1 c ≠ h.intermediate.1 c) →
      ∀ j, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1) ∧
    (∀ z : Square,
      (|TiltedIsing.columnHeight h.intermediate.1 z - TiltedIsing.columnHeight φ.spin z| : ℝ) +
      |TiltedIsing.columnHeight h.finalState.1 z - TiltedIsing.columnHeight h.intermediate.1 z| ≤
        700 * A.card)
```

* Typed binders retain the actual history, reference, event, box and pattern carriers.
* The explicit quantifiers retain their displayed order and constant scope.
* The final equality, bound or definition is the helper interface used by the source nodes; additional proof inputs remain confined to this helper.
-/
