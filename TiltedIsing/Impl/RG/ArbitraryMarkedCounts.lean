-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ArbitraryMarkedGeometry
public import TiltedIsing.Impl.RG.PeriodicMarkedFatCount

/-! # Rooted counts from arbitrary-envelope six-class geometry

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Only the output pattern is counted;
references and presentations are not extra labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance arbitraryMarkedCountsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance arbitraryMarkedCountsVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Physical pattern membership supplies black anchoring and a genuine matching. -/
theorem arbitraryMarkedPattern_properties {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : P ∈ periodicMarkedPatterns ρ) :
    PeriodicBlackAnchored P ∧ TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ P) := by
  have hsub := (Finset.mem_filter.mp hP).2.2.1
  have hφ := (monotoneSurface_isPerfectMatching (ρ P).spin (ρ P).monotone (ρ P).ends).2
  refine ⟨?_,periodicTilePattern_matching n Θ₁ Θ₂ _ hφ (ρ P).matching (ρ P).matching_agreement P hsub⟩
  intro e he
  obtain ⟨b,hb,rfl⟩ := hsub he
  exact projectPeriodicTile_black n Θ₁ Θ₂ b (hφ.1 b hb)

/-- Any nonzero coefficient filter has at most the universal connected-pattern count. -/
theorem arbitraryMarked_thinCount {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (ct : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (m : ℕ) :
    (((periodicMarkedPatterns ρ).filter (fun P =>
      v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ ct P ≠ 0 ∧ P.card = m)).card : ℝ) ≤ (729:ℝ)^m := by
  let S := (periodicMarkedPatterns ρ).filter (fun P =>
    v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ ct P ≠ 0 ∧ P.card = m)
  let f : ↥S → rootedPeriodicMarkedSupports (fun _ => 1) v m := fun P =>
    ⟨P.val,(arbitraryMarkedPattern_properties ρ (Finset.mem_filter.mp P.property).1).1,
      (Finset.mem_filter.mp P.property).2.2.2,
      (arbitraryMarkedPattern_properties ρ (Finset.mem_filter.mp P.property).1).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp P.property).1).2.2.2,
      (Finset.mem_filter.mp P.property).2.1,one_ne_zero⟩
  have hi : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    exact congrArg (fun U : rootedPeriodicMarkedSupports (fun _ => 1) v m => U.val) h
  haveI : Finite (rootedPeriodicMarkedSupports (fun _ => 1) v m) := by
    unfold rootedPeriodicMarkedSupports
    infer_instance
  have hc := (Nat.card_le_card_of_injective f hi).trans
    (rootedPeriodicMarkedSupports_count (fun _ => 1) v m)
  simpa only [Nat.card_eq_finsetCard,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc

/-- Six-class membership bounds the rooted coefficient count, with no
assumption about which references realize its presentations. -/
theorem arbitraryMarked_fatCount_of_witnessCount {n Θ₁ Θ₂ : ℕ+}
    (K β E : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (hcf : ∀ P ∈ periodicMarkedPatterns ρ, cf P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily K β n Θ₁ Θ₂)
    (hcount : ∀ (m : ℕ+) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      historyBudget β ≤ (m : ℝ) →
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ m v) : ℝ) ≤ Real.exp (E * (m : ℝ)))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (m : ℕ) :
    (((periodicMarkedPatterns ρ).filter (fun P =>
      v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ cf P ≠ 0 ∧ P.card = m)).card : ℝ) ≤ Real.exp (E*m) := by
  let S := (periodicMarkedPatterns ρ).filter (fun P =>
    v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ cf P ≠ 0 ∧ P.card = m)
  have hmem (P : ↥S) := hcf P.val (Finset.mem_filter.mp P.property).1
    (Finset.mem_filter.mp P.property).2.2.1
  have hcard (P : ↥S) : (periodicTilePattern n Θ₁ Θ₂ P.val).card = m :=
    (periodicTilePattern_card_black
      (arbitraryMarkedPattern_properties ρ (Finset.mem_filter.mp P.property).1).1).trans
      (Finset.mem_filter.mp P.property).2.2.2
  by_cases hS : S.Nonempty
  · obtain ⟨P,hP⟩ := hS
    have hm : 0 < m := by
      rw [← (Finset.mem_filter.mp hP).2.2.2]
      exact Finset.card_pos.mpr (periodicMarkedPatterns_nonempty ρ (Finset.mem_filter.mp hP).1)
    have hsize : historyBudget β ≤ (m : ℝ) := by
      simpa only [hcard ⟨P,hP⟩] using (hmem ⟨P,hP⟩).1
    let f : ↥S → rootedMarkedWitnesses K β n Θ₁ Θ₂ m v := fun Q =>
      ⟨periodicTilePattern n Θ₁ Θ₂ Q.val,hmem Q,hcard Q,
        by simpa only [periodicTilePattern_support] using (Finset.mem_filter.mp Q.property).2.1⟩
    have hi : Function.Injective f := by
      intro Q R h
      apply Subtype.ext
      exact periodicMarkedPatterns_decode_injective ρ
        (Finset.mem_filter.mp Q.property).1 (Finset.mem_filter.mp R.property).1 (congrArg Subtype.val h)
    haveI : Finite (rootedMarkedWitnesses K β n Θ₁ Θ₂ m v) := by
      unfold rootedMarkedWitnesses
      infer_instance
    apply le_trans _ (hcount ⟨m,hm⟩ v hsize)
    have hc : S.card ≤ Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ m v) := by
      simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hi
    exact_mod_cast hc
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card : ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact Real.exp_nonneg _

end
end TiltedIsing.Impl.RG
end
