-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingCells
public import TiltedIsing.Impl.Lozenge.GeometryEntropy

/-!
# Area of a wrapping footprint's deterministic witness

See the proof of Proposition 3.10 [`prop:periodic-witness`]. Only the connected realized loop is used in the net
diameter argument, so the area lower bound does not require a separate
assumption about connectedness of the full witness.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Metric Filter TiltedIsing.Impl.Tetris
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- The diagonal systole has the absolute lower bound n/3 for all positive
windings. In particular it supplies the source's `λ ≥ c_* n`. -/
theorem flatTorusSystole_ge_third (n Θ₁ Θ₂ : ℕ+) :
    (n : ℝ) / 3 ≤ flatTorusSystole n Θ₁ Θ₂ := by
  apply le_csInf
  · refine ⟨periodDistance true (realHex (diagonalPeriods n Θ₁ Θ₂ (1, 0))) 0, ?_⟩
    refine ⟨diagonalPeriods n Θ₁ Θ₂ (1, 0), ⟨(1, 0), rfl⟩, ?_, rfl⟩
    intro hz
    have hh := diagonalPeriods_injective n Θ₁ Θ₂ (hz.trans (map_zero _).symm)
    have hx := congrArg Prod.fst hh
    norm_num at hx
  · rintro r ⟨d, hd, hne, rfl⟩
    have hl := diagonalLattice_shortest n Θ₁ Θ₂ d hd hne
    have hlR : (n : ℝ) ≤ coordinateLength (realHex d) := by
      dsimp [coordinateLength, realHex]
      exact_mod_cast hl
    have hm := (periodDistance_comparison true (realHex d) 0).1
    simp only [sub_zero] at hm
    linarith

/-- The deterministic witness for an actual quotient footprint, with its
local dot/wall cover (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicFootprintWitness {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R) :
    Finset (PeriodicTile n Θ₁ Θ₂) :=
  (periodicStackEnlargement_finite n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    (periodicFootprintPattern φ D)
    (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L hR).toFinset

/-- The realized noncontractible path forces a cell budget of at least
Rλ/4 inside any finite pattern containing the actual footprint. -/
theorem wrappingPath_cells_lower {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hwrap : PeriodicSupportWraps D)
    (W : Finset (PeriodicTile n Θ₁ Θ₂))
    (hTW : periodicFootprintPattern φ D ⊆ W)
    {R : ℝ} (hR : 0 < R) (N : FlatTorusNet n Θ₁ Θ₂ R) :
    R * flatTorusSystole n Θ₁ Θ₂ / 4 ≤ R ^ 2 *
      ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W))).card : ℝ) := by
  obtain ⟨x, γ, hγ, hne, hpath⟩ := periodicFootprint_nonzero_lift φ D hwrap
  let p := hpath.somePath
  let Q := orthonormalTorusProjection n Θ₁ Θ₂ '' Set.range p
  have hQ : IsConnected Q := (isConnected_range p.continuous).image _
    (continuous_orthonormalTorusProjection n Θ₁ Θ₂).continuousOn
  have hsub : Q ⊆ quotientAnchorRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) := by
    rintro z ⟨y, ⟨t, rfl⟩, rfl⟩
    obtain ⟨u, hu, he⟩ := hpath.somePath_mem t
    rw [← he, ← diagonalEuclideanEquiv_apply, orthonormalTorusProjection_diagonalEuclidean]
    apply periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ _
    apply periodicCoveredSupportRegion_mono n Θ₁ Θ₂ (periodicPatternSupport_mono n Θ₁ Θ₂ hTW)
    rw [periodicFootprintRegion_eq_image]
    exact ⟨u, hu, rfl⟩
  have hlower := torusDiameter_lower_of_nonzero_lift n Θ₁ Θ₂ (Set.range p) hγ hne
    (show JoinedIn (Set.range p) x (x + γ) from ⟨p, fun t => ⟨t, rfl⟩⟩)
  have heq : orthonormalTorusEquiv n Θ₁ Θ₂ '' Q =
      (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂) '' Set.range p := by
    rw [Set.image_image]
    simp only [orthonormalTorusProjection, AddEquiv.apply_symm_apply]
  have hupper : diam (orthonormalTorusEquiv n Θ₁ Θ₂ '' Q) ≤
      2 * R * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂ W))).card : ℝ) := by
    apply diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hh := N.pair_dist_le_occupiedCells hR.le Q hQ ha hb
    have hc := Finset.card_le_card (N.occupiedCells_mono hsub)
    have hcR : ((N.occupiedCells Q).card : ℝ) ≤
        (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W))).card := by
      exact_mod_cast hc
    exact hh.trans (mul_le_mul_of_nonneg_left hcR (by positivity))
  rw [heq] at hupper
  have hh := mul_le_mul_of_nonneg_left (hlower.trans hupper) hR.le
  nlinarith

/-- Absolute area lower bound at admissible scales, before specializing to
β. All cell and remainder budgets come from the actual footprint cover. -/
theorem periodicFootprintWitness_wrappingArea_of_scales :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (D : Finset (TransverseTorus n Θ₁ Θ₂)) (R L B : ℝ),
      ∀ hR : 2 ≤ R, C * R ^ 2 ≤ L → C * L ≤ B →
      R ≤ flatTorusSystole n Θ₁ Θ₂ → (C * L / B) * R ^ 2 ≤ 1 →
      PeriodicSupportWraps D → B * D.card ≤ (periodicFootprintPattern φ D).card →
      (1 / 400000 : ℝ) * R * (n : ℝ) ≤ (periodicFootprintWitness φ D L R hR).card := by
  obtain ⟨C, hC, hc⟩ := periodicStackEnlargement_radiusCells_of_eq 75 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ φ D R L B hR hL hB hsys hδ hwrap hmass
  let T := periodicFootprintPattern φ D
  let pieces := periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)
  let W := periodicFootprintWitness φ D L R hR
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  have hW : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) T pieces L R :=
    Set.Finite.coe_toFinset _
  obtain ⟨hdots, hstacks, hpieces, hcover, hrows, hmult⟩ := periodicWitness_footprintStackCover n Θ₁ Θ₂ φ D
  have hcover' : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) := rfl
  have hrows' : ∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin :=
    fun i J hi => (hrows i J hi).1
  have hinj : ∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) :=
    fun i _ J hi => (hrows i J hi).2
  have hD : 1 ≤ (D.card : ℝ) := by
    obtain ⟨a, _, _, _, _, _⟩ := hwrap
    have hne : D.Nonempty := ⟨_, a.property⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hp : (Fintype.card (↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) ⊕
      (↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) × Fin 2)) : ℝ) ≤ 75 * D.card := by
    exact_mod_cast hpieces
  have hm : ∀ q ∈ T,
      ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ 75 := by
    intro q _
    have hh := hmult q
    exact (by exact_mod_cast hh : (_ : ℝ) ≤ 1).trans (by norm_num)
  have hRpos : 0 < R := by linarith
  obtain ⟨N⟩ := exists_flatTorusNet n Θ₁ Θ₂ hRpos
  have hcells := hc n Θ₁ Θ₂ R L B D.card hR hL hB hD hsys _
    (surfacePlaquetteImage φ.spin) hφ φ.matching φ.matching_agreement T W pieces
    hcover' hp hm hrows' hinj hmass hW N
  have hTW : T ⊆ W := by
    intro t ht
    rw [← Finset.mem_coe, hW]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ _ T pieces L hR hrows' ht
  have hlower := wrappingPath_cells_lower φ D hwrap W hTW hRpos N
  have hlambda := flatTorusSystole_ge_third n Θ₁ Θ₂
  have hsysR := mul_le_mul_of_nonneg_left hlambda hRpos.le
  have hδW := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg W.card)
  nlinarith

/-- `prop:periodic-witness#wrapping-area`, the proof of Proposition 3.10 [`prop:periodic-witness`].
The β threshold and the geometric constant precede every torus, reference
and support. The nonzero lifted path and diameter lower bound are included,
and the area bound is for the same deterministic footprint witness. -/
theorem periodicWitness_wrappingArea :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (D : Finset (TransverseTorus n Θ₁ Θ₂)),
      witnessRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      PeriodicSupportWraps D →
      witnessBudget β * D.card ≤ (periodicFootprintPattern φ D).card →
      ∃ hR : 2 ≤ witnessRadius β,
        (∃ x γ : GeometryPlane, γ ∈ orthonormalPeriodLattice n Θ₁ Θ₂ ∧ γ ≠ 0 ∧
          JoinedIn (diagonalEuclidean '' liftedFootprintRegion φ D) x (x + γ)) ∧
        flatTorusSystole n Θ₁ Θ₂ / 4 ≤ periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) ∧
        c * witnessRadius β * (n : ℝ) ≤
          (periodicFootprintWitness φ D (witnessLength β) (witnessRadius β) hR).card := by
  obtain ⟨C, hC, harea⟩ := periodicFootprintWitness_wrappingArea_of_scales
  refine ⟨1 / 400000, by norm_num, ?_⟩
  filter_upwards [witnessScales_eventually hC (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)] with β hβ
  intro n Θ₁ Θ₂ φ D hsys hwrap hmass
  have hR := hβ.1
  have hRpos : 0 < witnessRadius β := by linarith
  have hδ : (C * witnessLength β / witnessBudget β) * witnessRadius β ^ 2 ≤ 1 := by
    have hh := hβ.2.2.2.2.2.2.2.2
    change witnessDelta C β ≤ 1 / witnessRadius β ^ 2 at hh
    exact (le_div_iff₀ (sq_pos_of_pos hRpos)).mp hh
  refine ⟨hR, periodicFootprint_nonzero_lift φ D hwrap, ?_, ?_⟩
  · have hh := periodicFootprint_wrapping_diameter φ D hwrap
    have hp := flatTorusSystole_pos n Θ₁ Θ₂
    linarith
  · apply harea n Θ₁ Θ₂ φ D _ _ _ hR hβ.2.2.1 hβ.2.2.2.1
    · have hp := flatTorusSystole_pos n Θ₁ Θ₂; linarith
    · exact hδ
    · exact hwrap
    · exact hmass

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:periodic-witness#wrapping-area`

```lean
theorem periodicWitness_wrappingArea :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (D : Finset (TransverseTorus n Θ₁ Θ₂)),
      witnessRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      PeriodicSupportWraps D →
      witnessBudget β * D.card ≤ (periodicFootprintPattern φ D).card →
      ∃ hR : 2 ≤ witnessRadius β,
        (∃ x γ : GeometryPlane, γ ∈ orthonormalPeriodLattice n Θ₁ Θ₂ ∧ γ ≠ 0 ∧
          JoinedIn (diagonalEuclidean '' liftedFootprintRegion φ D) x (x + γ)) ∧
        flatTorusSystole n Θ₁ Θ₂ / 4 ≤ periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) ∧
        c * witnessRadius β * (n : ℝ) ≤
          (periodicFootprintWitness φ D (witnessLength β) (witnessRadius β) hR).card
```

* Absolute constant: `∃ c : ℝ, 0 < c`, before β, torus, reference and support.
* β large: `∀ᶠ β : ℝ in atTop`; the threshold follows from the existing
  rounded-scale theorem `witnessScales_eventually`.
* Period setting and positive windings: `n Θ₁ Θ₂ : ℕ+`; `φ` is the actual
  monotone Γ-periodic reference, including its coordinate-fiber ends.
* Support: `D : Finset (TransverseTorus n Θ₁ Θ₂)`; connectedness is not
  needed for this bound because only the realized loop is used.
* Rβ ≤ cλ: the first implication.
* Noncontractible support loop: `PeriodicSupportWraps D`, the finite lifted
  star-walk definition with nonzero transverse deck displacement.
* Large footprint: `witnessBudget β * D.card ≤ (periodicFootprintPattern φ D).card`.
* Reference-loop realization and nonzero Υγ: the existential `x γ` and
  `JoinedIn (diagonalEuclidean '' liftedFootprintRegion φ D) x (x + γ)`.
  The proof transports the actual physical period via `diagonalProjection_injOn`.
* Diameter at least λ/4: the second conclusion, measured on the actual
  quotient footprint's whole closed covered region.
* λ ≥ c_*n: `flatTorusSystole_ge_third` proves the stronger absolute n/3 bound
  for these positive-winding diagonal periods, without adding a premise.
* Small remainder CLβ/Bβ ≤ c/Rβ²: derived from `witnessScales_eventually`;
  never a source-node hypothesis.
* Area |Wφ(D)| ≥ c Rβ n: the final inequality for `periodicFootprintWitness`,
  whose definition is exactly the deterministic projected-tube enlargement
  of the original local dot/wall cover.

-/
