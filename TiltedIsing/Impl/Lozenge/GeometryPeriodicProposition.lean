-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintConnectivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFatness
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicUnions

/-!
# Periodic geometric witnesses

All conclusions refer to the same deterministic projected-tube witness.
Source: Proposition 3.10 [`prop:periodic-witness`]. Quotient footprints use the physical sorting
plane and the diagonal honeycomb, including period crossings.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Metric Filter
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- Increasing the two counting budgets leaves the same periodic geometry. -/
def PeriodicSixUnionPresentation.mono {n Θ₁ Θ₂ : ℕ+} {R δ κ δ' κ' : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (hδ : δ ≤ δ') (hκ : κ ≤ κ') :
    PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ' κ' s root :=
  { p with
    remainder_le := p.remainder_le.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg s))
    exceptional_le := p.exceptional_le.trans (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg s)) }

/-- Fatness is monotone in its error parameter on the same quotient region. -/
theorem IsFatTorusPattern.mono_error {n Θ₁ Θ₂ : ℕ+}
    {P : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {ε ε' r : {x : ℝ // 0 < x}} (h : IsFatTorusPattern n Θ₁ Θ₂ P ε r)
    (he : ε.val ≤ ε'.val) : IsFatTorusPattern n Θ₁ Θ₂ P ε' r := by
  obtain ⟨A, E, hU, hA, hE⟩ := h
  exact ⟨A, E, hU, hA, hE.trans (by gcongr)⟩

/-- The geometric conclusions of Proposition 3.10 [`prop:periodic-witness`] for the same deterministic
periodic witness. The six-class presentation places the actual witness in
the rooted family counted by `periodicUnions`. -/
structure PeriodicStackWitnessConclusion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (C c R L B : ℝ) (φ : Set (HexVertex × HexVertex))
    (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) : Prop where
  construction : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R
  contains : T ⊆ W
  in_tiling : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ
  connected : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ W : Set _)).Connected
  diameter : periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) ≤
    periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T) + C * R
  size : (W.card : ℝ) ≤ C * R * T.card
  remainder_size : ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤ C * L / B * T.card
  exceptional_counts : (∑ p : Fin 3 × Fin 3,
    ({q ∈ (projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow pieces L) p R : Set (PeriodicTile n Θ₁ Θ₂)) |
      q.2 = p.2}.encard : ENNReal)) ≤ ENNReal.ofReal (C * R ^ 2 / L * T.card)
  fatness : ∃ (hε : 0 < C / R + C * L / B) (hr : 0 < R / 2),
    IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ W : Set _)
      ⟨C / R + C * L / B, hε⟩ ⟨R / 2, hr⟩
  classes : ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ W,
    ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R (C * L / B) (C * R ^ 2 / L) W.card root,
      p.tiles = periodicTilePattern n Θ₁ Θ₂ W ∧ p.tiling = φ ∧
      p.remainder = periodicTilePattern n Θ₁ Θ₂ (periodicRowRemainder n Θ₁ Θ₂ T pieces L) ∧
      (∀ i, p.classes i = periodicTilePattern n Θ₁ Θ₂
        (projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow pieces L) (sixTubeClassPair i) R))
  area_diameter : C * L / B ≤ c / R ^ 2 →
    c * R * periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) ≤ W.card ∧
    periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T) ≤
      periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W)

/-- The source parameter and cover hypotheses on the diagonal torus.
Rows are injective lifts; the tubes need not project injectively. -/
def PeriodicWitnessCover (C c C₀ : ℝ) : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ+) (R L B m : ℝ),
    2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
    R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
    ∀ (ι : Type) [Fintype ι] (φ : Set (HexVertex × HexVertex))
      (hφ : IsPerfectHoneycombMatching φ)
      (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)),
    (∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) →
    ∀ (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece),
    (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ →
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ T : Set _)).Connected →
    T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) →
    (Fintype.card ι : ℝ) ≤ C₀ * m →
    (∀ q ∈ T,
      ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀) →
    (∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ φ) →
    (∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) →
    B * m ≤ T.card →
    ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
      PeriodicStackWitnessConclusion n Θ₁ Θ₂ C c R L B φ T W pieces

/-- Assembly from the original cover hypotheses, with all proof ingredients
derived by the earlier periodic geometry lemmas. -/
theorem periodicWitness_of_cover (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PeriodicWitnessCover C c C₀ := by
  obtain ⟨Cp, hCp, hp⟩ := periodicStackEnlargement_presentation_of_eq C₀ hC₀
  obtain ⟨Cf, hCf, hf⟩ := periodicStackEnlargement_fatness_of_eq C₀ hC₀
  obtain ⟨Cw, hCw, hw⟩ := periodicStackEnlargement_countBounds C₀ hC₀
  let C := 70 + Cp + 32 * Cf + Cw
  have hCp0 : 0 < Cp := by linarith
  have hCf0 : 0 < Cf := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hpC : Cp ≤ C := by dsimp [C]; nlinarith
  have hfC : Cf ≤ C := by dsimp [C]; nlinarith
  have hwC : Cw ≤ C := by dsimp [C]; nlinarith
  have h70 : 70 ≤ C := by dsimp [C]; nlinarith
  have h32 : 32 * Cf ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, 1 / 256000, hC, by norm_num, ?_⟩
  intro n Θ₁ Θ₂ R L B m hR hL hB hm hsys ι _ φ hφ M hM T pieces hT hconn
    hcover hpieces hmult hrows hinj hmass
  have hRpos : 0 < R := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hRpos)) hL
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hC hLpos) hB
  have hsys' : R ≤ flatTorusSystole n Θ₁ Θ₂ := by
    have hh := flatTorusSystole_pos n Θ₁ Θ₂; linarith
  have hsys2 : 2 < flatTorusSystole n Θ₁ Θ₂ := by linarith
  have hLK (K : ℝ) (hK : K ≤ C) : K * R ^ 2 ≤ L :=
    (mul_le_mul_of_nonneg_right hK (sq_nonneg R)).trans hL
  have hBK (K : ℝ) (hK : K ≤ C) : K * L ≤ B :=
    (mul_le_mul_of_nonneg_right hK hLpos.le).trans hB
  let W := (periodicStackEnlargement_finite n Θ₁ Θ₂ φ hφ T pieces L hR).toFinset
  have hW : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R := Set.Finite.coe_toFinset _
  have hTW : T ⊆ W := by
    intro q hq; rw [← Finset.mem_coe, hW]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L hR hrows hq
  have hWφ : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ := by
    rw [hW]; exact periodicStackEnlargement_subset_tiling n Θ₁ Θ₂ φ T pieces L R hT
  have hconnW := periodicStackEnlargement_connected_of_eq n Θ₁ Θ₂ φ hφ T W pieces
    hLpos hR hrows hcover hconn hW
  have hdiam := periodicStackEnlargement_diameter_of_eq n Θ₁ Θ₂ φ hφ T W pieces L hR hrows hcover hW
  obtain ⟨hsize, hexc, hrem⟩ := hw n Θ₁ Θ₂ R L B m hR (hLK _ hwC) (hBK _ hwC) hm
    ι φ hφ T pieces hcover hpieces hmult hrows hinj hmass
  have hsize' : (W.card : ℝ) ≤ Cw * R * T.card := by
    rw [← hW, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hsize
    have hh : ENNReal.ofReal (W.card : ℝ) ≤ ENNReal.ofReal (Cw * R * T.card) := by simpa using hsize
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hfat := hf n Θ₁ Θ₂ R L B m hR (hLK _ hfC) (hBK _ hfC) hm hsys2
    ι φ hφ M hM T W pieces hT hconn hcover hpieces hmult hrows hinj hmass hW
  have hpres (root) (hroot : root ∈ periodicPatternSupport n Θ₁ Θ₂ W) :=
    hp n Θ₁ Θ₂ R L B m hR (hLK _ hpC) (hBK _ hpC) hm hsys2
      ι φ hφ M hM T W pieces hT hconn hcover hpieces hmult hrows hinj hmass hW root hroot
  refine ⟨W, ⟨hW, hTW, hWφ, hconnW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hdiam.2.trans (by gcongr; linarith)
  · exact hsize'.trans (by gcongr)
  · exact hrem.trans (by gcongr)
  · exact hexc.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  · refine ⟨by positivity, by positivity, hfat.mono_error ?_⟩
    change 70 / R + 32 * (Cf * L / B) ≤ C / R + C * L / B
    have hh₁ := div_le_div_of_nonneg_right h70 hRpos.le
    have hh₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hLpos.le) hBpos.le
    calc
      _ = 70 / R + (32 * Cf) * L / B := by ring
      _ ≤ C / R + C * L / B := add_le_add hh₁ hh₂
  · intro root hroot
    obtain ⟨p, hpt, hpφ, hpE, hpclasses⟩ := hpres root hroot
    refine ⟨p.mono (by gcongr) (by gcongr), hpt, hpφ, hpE, hpclasses⟩
  · intro hsmall
    obtain ⟨root⟩ := hconnW.nonempty
    obtain ⟨p, hpt, _, _, _⟩ := hpres root.val root.property
    have hδ : (Cp * L / B) * R ^ 2 ≤ 1 := by
      have hh : Cp * L / B ≤ C * L / B := by gcongr
      have hs := (le_div_iff₀ (sq_pos_of_pos hRpos)).mp hsmall
      have ht := mul_le_mul_of_nonneg_right hh (sq_nonneg R)
      linarith
    have hWcard : 0 < W.card := by
      have hTcard : 0 < (T.card : ℝ) := lt_of_lt_of_le (mul_pos hBpos (by linarith)) hmass
      have hh : 0 < T.card := by exact_mod_cast hTcard
      exact hh.trans_le (Finset.card_le_card hTW)
    let p' : PeriodicSixUnionPresentation n Θ₁ Θ₂ R (Cp * L / B) (Cp * R ^ 2 / L)
        (⟨W.card, hWcard⟩ : ℕ+) root.val := p
    have hd := p'.covered_diameter_bound hR hsys' (by positivity) hδ
    rw [hpt, periodicTilePattern_support] at hd
    change R * periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) ≤ 256000 * (W.card : ℝ) at hd
    refine ⟨?_, hdiam.1⟩
    change (1 / 256000 : ℝ) * R * periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) ≤ W.card
    nlinarith

/-- The actual rooted periodic class-union entropy bound, Proposition 3.10 [`prop:periodic-witness`].
The encoding coefficient depends only on l and all constants precede torus data. -/
def PeriodicWitnessEnumeration : Prop :=
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∃ C_l : ℝ → ℝ,
      (∀ l, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (l R δ κ : ℝ) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      2 ≤ l → l ≤ R / C → R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      δ * l ^ 2 ≤ 1 → 0 ≤ κ → κ ≤ 1 →
      Finite (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) ∧
      (Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) : ℝ) ≤
        C_l l * Real.exp (C * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
          (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) * (s : ℝ))

/-- The wrapping assertion for the same deterministic footprint witness,
Proposition 3.10 [`prop:periodic-witness`], including the nonzero footprint lift. -/
def PeriodicWrappingWitnesses : Prop :=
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

/-- Applying the construction to the actual footprint of every connected
sorting support, Proposition 3.10 [`prop:periodic-witness`]; the proof of Proposition 3.10 [`prop:periodic-witness`]. All connectivity and cover
ingredients are derived from the reference and the original support. -/
def PeriodicFootprintWitnesses (C c : ℝ) : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)), PeriodicSupportConnected D →
    ∀ R L B : ℝ, ∀ hR : 2 ≤ R, C * R ^ 2 ≤ L → C * L ≤ B →
    R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
    B * D.card ≤ (periodicFootprintPattern φ D).card →
    PeriodicStackWitnessConclusion n Θ₁ Θ₂ C c R L B (surfacePlaquetteImage φ.spin)
      (periodicFootprintPattern φ D) (periodicFootprintWitness φ D L R hR)
      (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D))

/-- Lowering the allowed multiplicity restricts the source cover family. -/
theorem PeriodicWitnessCover.mono_multiplicity {C c C₀ C₁ : ℝ}
    (h : PeriodicWitnessCover C c C₁) (hC : C₀ ≤ C₁) : PeriodicWitnessCover C c C₀ := by
  intro n Θ₁ Θ₂ R L B m hR hL hB hm hsys ι _ φ hφ M hM T pieces hT hconn
    hcover hpieces hmult hrows hinj hmass
  apply h n Θ₁ Θ₂ R L B m hR hL hB hm hsys ι φ hφ M hM T pieces hT hconn hcover
  · exact hpieces.trans (mul_le_mul_of_nonneg_right hC (by linarith))
  · intro q hq; exact (hmult q hq).trans hC
  · exact hrows
  · exact hinj
  · exact hmass

/-- The abstract cover theorem applies to physical footprints without adding
any cover, periodic-matching or connectivity hypothesis to the source. -/
theorem periodicFootprintWitnesses_of_cover {C c C₀ : ℝ}
    (h : PeriodicWitnessCover C c C₀) (h75 : 75 ≤ C₀) : PeriodicFootprintWitnesses C c := by
  intro n Θ₁ Θ₂ φ D hD R L B hR hL hB hsys hmass
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  let T := periodicFootprintPattern φ D
  let pieces := periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)
  obtain ⟨_, _, hpieces, _, hrows, hmult⟩ := periodicWitness_footprintStackCover n Θ₁ Θ₂ φ D
  have hm : 1 ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hD.1
  have hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    rw [periodicFootprintPattern_coe]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨surfacePlaquetteEdge φ.spin q, ⟨q, rfl⟩, rfl⟩
  have hpc : (Fintype.card (↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) ⊕
      (↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) × Fin 2)) : ℝ) ≤ C₀ * D.card := by
    have hh : (Fintype.card (↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) ⊕
      (↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) × Fin 2)) : ℝ) ≤ 75 * D.card := by
      exact_mod_cast hpieces
    exact hh.trans (mul_le_mul_of_nonneg_right h75 (Nat.cast_nonneg D.card))
  have hmc : ∀ q ∈ T,
      ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀ := by
    intro q hq
    have hh : ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ 1 := by
      exact_mod_cast hmult q
    linarith
  obtain ⟨W, hW⟩ := h n Θ₁ Θ₂ R L B D.card hR hL hB hm hsys _
    (surfacePlaquetteImage φ.spin) hφ φ.matching φ.matching_agreement T pieces hT
    (periodicFootprintPattern_connected φ D hD) rfl hpc hmc
    (fun i J hi => (hrows i J hi).1) (fun i _ J hi => (hrows i J hi).2) hmass
  have heq : W = periodicFootprintWitness φ D L R hR := by
    apply Finset.coe_injective
    exact hW.construction.trans (Set.Finite.coe_toFinset _).symm
  rwa [heq] at hW

/-- Proposition 3.10 [`prop:periodic-witness`], with the proof of Proposition 3.10 [`prop:periodic-witness`].
The construction and every geometric estimate hold for the original cover;
the entropy is the actual rooted periodic class-union count. The theorem
also applies to every actual connected HMSOS footprint, and wrapping
footprints obey the β-scale area lower bound with an absolute constant. -/
theorem periodicWitness (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PeriodicWitnessEnumeration ∧
      PeriodicWitnessCover C c C₀ ∧ PeriodicFootprintWitnesses C c ∧ PeriodicWrappingWitnesses := by
  obtain ⟨C, c, hC, hc, hcover⟩ := periodicWitness_of_cover (max C₀ 75) ((by norm_num : (1 : ℝ) ≤ 75).trans (le_max_right _ _))
  refine ⟨C, c, hC, hc, periodicUnions,
    hcover.mono_multiplicity (le_max_left _ _),
    periodicFootprintWitnesses_of_cover hcover (le_max_right _ _), periodicWitness_wrappingArea⟩

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:periodic-witness`

```lean
theorem periodicWitness (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PeriodicWitnessEnumeration ∧
      PeriodicWitnessCover C c C₀ ∧ PeriodicFootprintWitnesses C c ∧ PeriodicWrappingWitnesses
```

* Fixed cover multiplicity: `(C₀ : ℝ) (hC₀ : 1 ≤ C₀)`.
* Constant scope: `∃ C c : ℝ, 0 < C ∧ 0 < c`, before every period,
  radius, cutoff, budget, pattern, tiling and cover in the conclusion predicates.
* Period setting: `PeriodicWitnessCover` quantifies `n Θ₁ Θ₂ : ℕ+` and the
  existing periodic honeycomb matching `M`; `φ` is its full-plane lift,
  identified by the orientation-agreement clause, on the carriers.
* Original stack-witness scales: the `R L B m` quantifiers and
  `2 ≤ R`, `C * R^2 ≤ L`, `C * L ≤ B`, `1 ≤ m` in `PeriodicWitnessCover`.
* Small radius: `R ≤ c * flatTorusSystole ...` in that same predicate.
* Finite connected quotient pattern in the tiling: `T : Finset ...`,
  its subset clause and induced-honeycomb connectedness in `PeriodicWitnessCover`.
* Original cover: the union equality, piece-cardinality and per-tile
  multiplicity bounds, and `B * m ≤ T.card` in `PeriodicWitnessCover`.
* Finite lifted straight rows in the lifted tiling: `StackCoverPiece`,
  `StraightRow`, and the row-subset clause in `PeriodicWitnessCover`.
* Injective projected rows: its `Set.InjOn (projectPeriodicTile ...)` clause;
  only retained rows need this for the proof, so the result also applies
  under the source's stronger requirement on every cover row.
* Construction and containment: `PeriodicStackWitnessConclusion.construction`,
  `.contains`, `.in_tiling`, `.connected`, for the same W.
* Diameter, size and fatness: `.diameter`, `.size`, `.fatness`, with diameter
  in the actual flat quotient metric and error `C/R + CL/B` at radius R/2.
* At most six actual radius-R class unions: `.classes`, including its exact
  equality to `projectedTubeClassTiles` and the closure fields of the presentation.
* Remainder at most δ|T|, with δ=CL/B: `.remainder_size`.
* Sum of actual exceptional counts at most κ|T|, with κ=CR²/L:
  `.exceptional_counts`. The ENNReal encard agrees with the finite count;
  no bound relative only to |W| is substituted for the source's |T| bound.
* Area–diameter when δ≤c/R²: `.area_diameter`, whose second clause is
  `diam T ≤ diam W`, equivalently the source inequality after multiplying
  by the positive cR.
* Entropy is the actual periodic count: `PeriodicWitnessEnumeration`, whose
  definition is the full rooted `eq:periodic-union-count` formula and
  quantifies C_l independently of the torus. The `.classes` presentations
  put the constructed witnesses in exactly that counted geometric family.
* Applies to every connected HMSOS footprint: `PeriodicFootprintWitnesses C c`;
  `PeriodicSupportConnected` is quotient star-connectedness expressed by
  lifted walks with endpoints allowed to differ by deck translations.
  `periodicFootprintPattern_connected`, the local cover, its injectivity,
  and the reference's periodic matching are proved, not input premises.
* Wrapping supports at the prescribed rounded β scales:
  `PeriodicWrappingWitnesses`, the full statement of
  `periodicWitness_wrappingArea`, including the actual nonzero footprint
  lift, λ/4 diameter bound and `|Wφ(D)| ≥ c Rβ n`.

-/
