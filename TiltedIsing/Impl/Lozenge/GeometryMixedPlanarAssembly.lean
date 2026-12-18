-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarClasses
public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarSplit

/-! # Simultaneous six-class geometry of planar mixed summands

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The construction takes classwise unions in the fixed
reference tiling. Its input is the actual defect family, with no
presentation hypothesis and no decomposition labels in the output family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Aggregate the fixed classes at arbitrary admissible scales. -/
theorem planarMixedSixClass_of_scales :
    ∃ C : ℝ, 0 < C ∧ ∀ (R L B d : ℝ) (hR : 2 ≤ R),
      C * R ^ 2 ≤ L → C * L ≤ B →
      ∀ (φ : PlanarFootprintReference) (ι : Type*) [Fintype ι]
        (D : ι → Finset Square),
      (∀ j, IsPlanarDefectSupport (D j)) →
      (∀ i j, i ≠ j → ¬ footprintIncompatible (D i) (D j)) →
      ∀ P : Finset (HexVertex × HexVertex),
      P = Finset.univ.biUnion (fun j => enlargedPatternAtScales φ B L R hR (D j)) →
      (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected →
      (∑ j, if ((footprintStackPattern φ.spin (D j)).card : ℝ) < B * (D j).card
        then ((footprintStackPattern φ.spin (D j)).card : ℝ) else 0) ≤ d * P.card →
      (∑ j, ((footprintStackPattern φ.spin (D j)).card : ℝ)) ≤ 25 * P.card ∧
      ∃ p : SixUnionPresentation R (d + C * L / B) (C * R ^ 2 / L) P.card,
        p.tiling = φ.tiling ∧ p.tiles = P ∧
        (∀ i, p.orientations i = (sixTubeClassPair i).2) := by
  classical
  obtain ⟨C₀,hC₀,hw⟩ := planarMixedClassPiece_exists
  let C := 25 * C₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro R L B d hR hL hB φ ι _ D hD hsep P hP hconn hgood
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := (mul_pos hC (sq_pos_of_pos hRp)).trans_le hL
  have hBp : 0 < B := (mul_pos hC hLp).trans_le hB
  have hL₀ : C₀ * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg R)).trans hL
  have hB₀ : C₀ * L ≤ B := (mul_le_mul_of_nonneg_right hC₀C hLp.le).trans hB
  choose p hpE hpX using fun j => hw R L B hR hL₀ hB₀ φ (D j) (hD j)
  let U := fun i => Finset.univ.biUnion fun j => (p j).classes i
  let E := Finset.univ.biUnion fun j => (p j).remainder
  let Z := fun i => ⋃ j, (p j).centers i
  have hTP (j : ι) : footprintStackPattern φ.spin (D j) ⊆ P := by
    rw [hP]
    exact (footprintStackPattern_subset_enlargedPatternAtScales φ B L R hR (D j)).trans
      (Finset.subset_biUnion_of_mem (fun j => enlargedPatternAtScales φ B L R hR (D j)) (Finset.mem_univ j))
  have hmass := planarFootprintPattern_sum_card_le φ D hsep P hTP
  have hPE : P = (Finset.univ.biUnion U) ∪ E := by
    rw [hP]
    ext e
    simp only [(p _).union_eq, U, E, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨i,hi⟩ | hj⟩
      · exact Or.inl ⟨i,j,hi⟩
      · exact Or.inr ⟨j,hj⟩
    · rintro (⟨i,j,hij⟩ | ⟨j,hj⟩)
      · exact ⟨j,Or.inl ⟨i,hij⟩⟩
      · exact ⟨j,Or.inr hj⟩
  have hclosure (i : Fin 6) : (U i : Set _) =
      tilingClosure φ.tiling (diagonalEuclidean ⁻¹' ballUnion (Z i) R) := by
    have hball : ballUnion (Z i) R = ⋃ j, ballUnion ((p j).centers i) R := by
      ext x
      simp only [Z, ballUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨c,⟨j,hjc⟩,hxc⟩
        exact ⟨j,c,hjc,hxc⟩
      · rintro ⟨j,c,hjc,hxc⟩
        exact ⟨c,⟨j,hjc⟩,hxc⟩
    rw [hball, Set.preimage_iUnion, tilingClosure_iUnion]
    ext e
    simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Set.mem_iUnion]
    exact exists_congr fun j => by rw [← (p j).closure_eq]; rfl
  have hE : (E.card : ℝ) ≤ (d + C * L / B) * P.card := by
    calc
      _ ≤ ∑ j, (((p j).remainder).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j, ((if ((footprintStackPattern φ.spin (D j)).card : ℝ) < B * (D j).card
          then ((footprintStackPattern φ.spin (D j)).card : ℝ) else 0) +
          C₀ * L / B * (footprintStackPattern φ.spin (D j)).card) :=
        Finset.sum_le_sum (fun j _ => by simpa only [Nat.cast_ite, Nat.cast_zero] using hpE j)
      _ = (∑ j, if ((footprintStackPattern φ.spin (D j)).card : ℝ) < B * (D j).card
          then ((footprintStackPattern φ.spin (D j)).card : ℝ) else 0) +
          C₀ * L / B * ∑ j, ((footprintStackPattern φ.spin (D j)).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ d * P.card + C₀ * L / B * (25 * P.card) :=
        add_le_add hgood (mul_le_mul_of_nonneg_left hmass (by positivity))
      _ ≤ (d + C * L / B) * P.card := by
        have hh := mul_le_mul_of_nonneg_right (show 25 * C₀ ≤ C by dsimp [C]; linarith)
          (show 0 ≤ L / B * P.card by positivity)
        convert add_le_add_left hh (d * P.card) using 1 <;> ring
  have hX : (∑ i, (((U i).filter fun e =>
      edgeOrientation e.1 e.2 = (sixTubeClassPair i).2).card : ℝ)) ≤
      C * R ^ 2 / L * P.card := by
    calc
      _ ≤ ∑ i, ∑ j, ((((p j).classes i).filter fun e =>
          edgeOrientation e.1 e.2 = (sixTubeClassPair i).2).card : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [U]
        rw [Finset.filter_biUnion]
        exact_mod_cast Finset.card_biUnion_le
      _ = ∑ j, ∑ i, ((((p j).classes i).filter fun e =>
          edgeOrientation e.1 e.2 = (sixTubeClassPair i).2).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ j, C₀ * R ^ 2 / L * (footprintStackPattern φ.spin (D j)).card :=
        Finset.sum_le_sum (fun j _ => hpX j)
      _ = C₀ * R ^ 2 / L * ∑ j, ((footprintStackPattern φ.spin (D j)).card : ℝ) :=
        (Finset.mul_sum ..).symm
      _ ≤ C₀ * R ^ 2 / L * (25 * P.card) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ C * R ^ 2 / L * P.card := by
        have hh := mul_le_mul_of_nonneg_right (show 25 * C₀ ≤ C by dsimp [C]; linarith)
          (show 0 ≤ R ^ 2 / L * P.card by positivity)
        convert hh using 1 <;> ring
  refine ⟨hmass,⟨{ tiling := φ.tiling
                   perfect := φ.isPerfectMatching
                   centers := Z
                   centers_finite := fun i => Set.finite_iUnion fun j => (p j).centers_finite i
                   tiles := P
                   remainder := E
                   classes := U
                   orientations := fun i => (sixTubeClassPair i).2
                   size_eq := rfl
                   subset_tiling := ?_
                   union_eq := hPE
                   connected := hconn
                   closure_eq := hclosure
                   remainder_le := hE
                   exceptional_le := hX },rfl,rfl,fun _ => rfl⟩⟩
  rw [hP]
  intro e he
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
  exact enlargedPatternAtScales_subset_tiling φ B L R hR (D j) hj

/-- `prop:mixed-envelopes#simultaneous-six-class`, planar version,
the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Constants are absolute and precede the temperature.
Every actual fat summand supplies the presentation; it is not a premise. -/
theorem mixedEnvelopes_planarSimultaneousSixClass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β,
      ∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex))
        (F : Finset (Finset Square)),
      IsPlanarMixedSummand φ β hR P F →
      mixedGoodMass φ β F < historyThinThreshold β * P.card →
      (∑ D : F, ((footprintStackPattern φ.spin D.val).card : ℝ)) ≤ 25 * P.card ∧
      ∃ p : SixUnionPresentation (historyRadius β)
        (historyThinThreshold β + C * historyLength β / historyBudget β)
        (C * historyRadius β ^ 2 / historyLength β) P.card,
        p.tiling = φ.tiling ∧ p.tiles = P ∧
        (∀ i, p.orientations i = (sixTubeClassPair i).2) := by
  obtain ⟨C,hC,hgeom⟩ := planarMixedSixClass_of_scales
  refine ⟨C,hC,?_⟩
  filter_upwards [historyScales C hC] with β hsc
  refine ⟨hsc.2.2.2.2.2.1,?_⟩
  intro φ P F hF hgood
  apply hgeom _ _ _ _ hsc.2.2.2.2.2.1 hsc.2.2.2.2.2.2.1 hsc.2.2.2.2.2.2.2 φ F
    (fun D => D.val) (fun D => hF.2.1 D.val D.property)
    (fun D E hne => hF.2.2.1 D.property E.property (fun he => hne (Subtype.ext he))) P
  · rw [← hF.2.2.2.2]
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, enlargedPattern]
    exact ⟨fun ⟨D,hD,he⟩ => ⟨⟨D,hD⟩,he⟩, fun ⟨D,he⟩ => ⟨D.val,D.property,he⟩⟩
  · exact mixedSummand_pattern_connected φ β _ P F hF
  · have he := Finset.sum_coe_sort F (fun D : Finset Square =>
        if ((footprintStackPattern φ.spin D).card : ℝ) < historyBudget β * D.card
        then ((footprintStackPattern φ.spin D).card : ℝ) else 0)
    exact he.le.trans hgood.le

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:mixed-envelopes#simultaneous-six-class` (planar)

```lean
theorem mixedEnvelopes_planarSimultaneousSixClass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β,
      ∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex))
        (F : Finset (Finset Square)),
      IsPlanarMixedSummand φ β hR P F →
      mixedGoodMass φ β F < historyThinThreshold β * P.card →
      (∑ D : F, ((footprintStackPattern φ.spin D.val).card : ℝ)) ≤ 25 * P.card ∧
      ∃ p : SixUnionPresentation (historyRadius β)
        (historyThinThreshold β + C * historyLength β / historyBudget β)
        (C * historyRadius β ^ 2 / historyLength β) P.card,
        p.tiling = φ.tiling ∧ p.tiles = P ∧
        (∀ i, p.orientations i = (sixTubeClassPair i).2)
```

* Absolute constant: `∃ C`, before β, reference, pattern and summand.
* Large inverse temperature: `∀ᶠ β in atTop`; history scales supply `hR`.
* Actual summand: `IsPlanarMixedSummand φ β hR P F`; it includes compatibility and the exact union.
* Fat allocation: `mixedGoodMass φ β F < historyThinThreshold β * P.card`.
* Total bad-footprint mass: the first conclusion bounds even ALL footprints by `25 * P.card`.
* Simultaneous six unions and removed pieces: `p : SixUnionPresentation ...`, `p.tiles = P`, and its `union_eq` and `closure_eq` fields.
* Common reference and orientation labels: `p.tiling = φ.tiling` and `p.orientations i = (sixTubeClassPair i).2`.
* Remainder: `p.remainder_le`, with δβ = dβ + CLβ/Bβ.
* Exceptional count: `p.exceptional_le`, with κβ = CRβ²/Lβ, incorporating the factor twenty-five into C.
* All ball centers are finite: `p.centers_finite`; no presentation is assumed.
-/
