-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryEntropy
public import TiltedIsing.Impl.Lozenge.GeometryStackDiameter

/-!
# The assembled planar stack-witness proposition

The deterministic construction and every estimate in Proposition 3.6 [`prop:stack-witness`] are
assembled from the source steps, with constants fixed before the cover.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric Filter Topology

/-- The full six-union family count used at Proposition 3.6 [`prop:stack-witness`]. -/
def SixUnionCounting : Prop :=
    ∃ C : ℝ, 1 ≤ C ∧ ∃ C_l : ℝ → ℝ,
      (∀ l : ℝ, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (l R δ κ : ℝ) (s : ℕ+),
        2 ≤ l → C * l ≤ R → δ * l ^ 2 ≤ 1 → 0 ≤ κ → κ ≤ 1 →
        Finite (sixUnionPatternOrbits R δ κ s) ∧
        (Nat.card (sixUnionPatternOrbits R δ κ s) : ℝ) ≤
          C_l l * Real.exp (C *
            (1 / l ^ 2 + l / R + δ * l ^ 2 + sixUnionEntropy κ) * (s : ℝ))

/-- The beta-scale family assertion in Proposition 3.6 [`prop:stack-witness`], including its
explicit rounded scales, exponent and fatness limits. -/
def StackWitnessEntropy (C : ℝ) : Prop :=
    ∃ (D K : ℝ) (Cβ : ℝ → ℝ), 1 ≤ D ∧ 0 < K ∧
      Tendsto (fun β => 1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / witnessRadius β)
        atTop (𝓝 0) ∧
      Tendsto (witnessEntropyRate C D) atTop (𝓝 0) ∧
      Tendsto (witnessFatnessError C) atTop (𝓝 0) ∧
      Tendsto (fun β => witnessRadius β / 2) atTop atTop ∧
      Tendsto (fun β => witnessDelta C β * witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
      Tendsto (witnessKappa C) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
        witnessDelta C β * witnessEncodingScale β ^ 2 ≤ K * β ^ (-(39 / 100 : ℝ)) ∧
        witnessKappa C β ≤ K * β ^ (-(8 / 100 : ℝ)) ∧
        2 ≤ witnessRadius β ∧ 2 ≤ witnessEncodingScale β ∧
        C * witnessRadius β ^ 2 ≤ witnessLength β ∧
        C * witnessLength β ≤ witnessBudget β ∧
        D * witnessEncodingScale β ≤ witnessRadius β ∧
        witnessDelta C β * witnessEncodingScale β ^ 2 ≤ 1 ∧
        0 ≤ witnessKappa C β ∧ witnessKappa C β ≤ 1 ∧
        1 ≤ Cβ β ∧ Cβ β ≤ D * witnessRadius β ∧
        ∀ s : ℕ+,
          Finite (sixUnionPatternOrbits (witnessRadius β) (witnessDelta C β) (witnessKappa C β) s) ∧
          (Nat.card (sixUnionPatternOrbits (witnessRadius β) (witnessDelta C β)
            (witnessKappa C β) s) : ℝ) ≤ Cβ β * Real.exp (witnessEntropyRate C D β * s) ∧
          ∀ p : SixUnionPresentation (witnessRadius β) (witnessDelta C β) (witnessKappa C β) s,
            ∃ (hε : 0 < witnessFatnessError C β) (hr : 0 < witnessRadius β / 2),
              IsFat (coveredRegion (p.tiles : Set _))
                ⟨witnessFatnessError C β, hε⟩ ⟨witnessRadius β / 2, hr⟩

/-- All geometric conclusions for the same deterministic witness, Proposition 3.6 [`prop:stack-witness`]. The presentation records the actual six class unions. -/
structure StackWitnessConclusion {ι : Type*} [Fintype ι]
    (C c R L B : ℝ) (φ : Set (HexVertex × HexVertex))
    (T W : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece) : Prop where
  construction : (W : Set _) = stackEnlargement φ T pieces L R
  contains : T ⊆ W
  in_tiling : (W : Set _) ⊆ φ
  connected : (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected
  diameter : diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤
    diam (diagonalEuclidean '' coveredRegion (T : Set _)) + C * R
  size : (W.card : ℝ) ≤ C * R * T.card
  fatness : ∃ (hε : 0 < C / R + C * L / B) (hr : 0 < R / 2),
    IsFat (coveredRegion (W : Set _)) ⟨C / R + C * L / B, hε⟩ ⟨R / 2, hr⟩
  classes : ∃ p : SixUnionPresentation R (C * L / B) (C * R ^ 2 / L) W.card,
    p.tiling = φ ∧ p.tiles = W ∧ p.remainder = rowRemainder T pieces L ∧
    (p.remainder.card : ℝ) ≤ C * L / B * T.card ∧
    (∑ i, (((p.classes i).filter fun e =>
      edgeOrientation e.1 e.2 = p.orientations i).card : ℝ)) ≤ C * R ^ 2 / L * T.card
  area_diameter : C * L / B ≤ c / R ^ 2 →
    c * R * diam (diagonalEuclidean '' coveredRegion (W : Set _)) ≤ W.card ∧
    c * R * diam (diagonalEuclidean '' coveredRegion (T : Set _)) ≤
      c * R * diam (diagonalEuclidean '' coveredRegion (W : Set _))

/-- Enlarging the two count budgets does not change the geometric pattern. -/
def SixUnionPresentation.mono {R δ κ δ' κ' : ℝ} {s : ℕ}
    (p : SixUnionPresentation R δ κ s) (hδ : δ ≤ δ') (hκ : κ ≤ κ') :
    SixUnionPresentation R δ' κ' s :=
  { p with
    remainder_le := p.remainder_le.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg s))
    exceptional_le := p.exceptional_le.trans (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg s)) }

/-- Proposition 3.6 [`prop:stack-witness`]. All constants precede every
scale and every original cover. The beta family is the actual six-union
translation-orbit family, whose members contain the constructed witnesses. -/
theorem stackWitness (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SixUnionCounting ∧ StackWitnessEntropy C ∧
      ∀ R L B m : ℝ,
        2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
        ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
        IsPerfectHoneycombMatching φ →
        ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
        (T : Set _) ⊆ φ →
        (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
        T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
        (Fintype.card ι : ℝ) ≤ C₀ * m →
        (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
        B * m ≤ T.card →
        ∃ W : Finset (HexVertex × HexVertex), StackWitnessConclusion C c R L B φ T W pieces := by
  obtain ⟨Cw, hCw, hw⟩ := stackWitness_tubeUnionBounds C₀ hC₀
  obtain ⟨Cf, hCf, hf⟩ := stackWitness_fatness C₀ hC₀
  obtain ⟨Ce, hCe, he⟩ := stackWitness_classExceptionalCount C₀ hC₀
  obtain ⟨Cd, c, hCd, hc, hd⟩ := stackWitness_areaDiameter C₀ hC₀
  let C := max (max Cw Cf) (max Ce Cd)
  have hwC : Cw ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hfC : Cf ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have heC : Ce ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hdC : Cd ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := hCw.trans_le hwC
  refine ⟨C, c, hC, hc, sixUnions, stackWitness_entropyExponent C hC, ?_⟩
  intro R L B m hR hL hB hm ι _ φ hφ T pieces hT hconn hcover hpieces hmult hmass
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hRp)) hL
  have hBp : 0 < B := lt_of_lt_of_le (mul_pos hC hLp) hB
  have hL' (K : ℝ) (hK : K ≤ C) : K * R ^ 2 ≤ L :=
    (mul_le_mul_of_nonneg_right hK (sq_nonneg R)).trans hL
  have hB' (K : ℝ) (hK : K ≤ C) : K * L ≤ B :=
    (mul_le_mul_of_nonneg_right hK hLp.le).trans hB
  obtain ⟨W, hW, hTW, hWφ, hWconn, hdiam, hsize⟩ := hw R L B m hR (hL' _ hwC)
    (hB' _ hwC) hm ι φ hφ T pieces hT hconn hcover hpieces hmult hmass
  obtain ⟨Wf, hε, hr, hWf, hfat⟩ := hf R L B m hR (hL' _ hfC)
    (hB' _ hfC) hm ι φ hφ T pieces hT hconn hcover hpieces hmult hmass
  have hWfW : Wf = W := Finset.coe_injective (hWf.trans hW.symm)
  rw [hWfW] at hfat
  obtain ⟨p, hpφ, hpW, hpE, _, _, hprem, hpexc, _⟩ := he R L B m hR (hL' _ heC)
    (hB' _ heC) hm ι φ hφ T pieces hT hconn hcover hpieces hmult hmass
  have hpWW : p.tiles = W := Finset.coe_injective (hpW.trans hW.symm)
  have hs : (stackEnlargement φ T pieces L R).ncard = W.card := by
    rw [← hW, Set.ncard_coe_finset]
  have hδ : Ce * L / B ≤ C * L / B := by gcongr
  have hκ : Ce * R ^ 2 / L ≤ C * R ^ 2 / L := by gcongr
  let p' := p.mono hδ hκ
  refine ⟨W, ⟨hW, hTW, hWφ, hWconn, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hdiam.trans (by gcongr)
  · exact hsize.trans (by gcongr)
  · refine ⟨by positivity, hr, hfat.mono_error ?_⟩
    change Cf / R + Cf * L / B ≤ C / R + C * L / B
    gcongr
  · have hpres : ∃ q : SixUnionPresentation R (C * L / B) (C * R ^ 2 / L)
        (stackEnlargement φ T pieces L R).ncard,
        q.tiling = φ ∧ q.tiles = W ∧ q.remainder = rowRemainder T pieces L ∧
        (q.remainder.card : ℝ) ≤ C * L / B * T.card ∧
        (∑ i, (((q.classes i).filter fun e =>
          edgeOrientation e.1 e.2 = q.orientations i).card : ℝ)) ≤ C * R ^ 2 / L * T.card := by
      refine ⟨p', hpφ, hpWW, hpE, hprem.trans ?_, hpexc.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)
    rwa [hs] at hpres
  · intro hsmall
    have hδd : Cd * L / B ≤ C * L / B := by gcongr
    obtain ⟨_, _, ha, hb⟩ := hd R L B m hR (hL' _ hdC) (hB' _ hdC) hm
      (hδd.trans hsmall) ι φ hφ T W pieces hT hconn hcover hpieces hmult hmass hW
    exact ⟨ha, hb⟩

end TiltedIsing.Impl.Lozenge

/-!
## `prop:stack-witness`

```lean
theorem stackWitness (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SixUnionCounting ∧ StackWitnessEntropy C ∧
      ∀ R L B m : ℝ,
        2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
        ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
        IsPerfectHoneycombMatching φ →
        ∀ (T : Finset (HexVertex × HexVertex)) (pieces : ι → StackCoverPiece),
        (T : Set _) ⊆ φ →
        (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected →
        T = Finset.univ.biUnion (fun i => pieceTiles (pieces i)) →
        (Fintype.card ι : ℝ) ≤ C₀ * m →
        (∀ e ∈ T, ((Finset.univ.filter fun i => e ∈ pieceTiles (pieces i)).card : ℝ) ≤ C₀) →
        B * m ≤ T.card →
        ∃ W : Finset (HexVertex × HexVertex), StackWitnessConclusion C c R L B φ T W pieces
```

* Constants: fix `C₀ ≥ 1`; `∃ C c`, both positive, precedes all scales and covers.
* Source scales: `∀ R L B m`, followed by `2 ≤ R`, `C * R² ≤ L`, `C * L ≤ B`, `1 ≤ m`.
* Full-plane tiling: `φ`, `IsPerfectHoneycombMatching φ`.
* Finite connected pattern: `T`, `(T : Set _) ⊆ φ`, connected induced triangle support.
* Given bounded-multiplicity cover: `pieces`, union equality, piece-count and tile-multiplicity premises.
* Mass hypothesis: `B * m ≤ T.card`.
* Deterministic connected enlargement: `∃ W`, with `StackWitnessConclusion.construction`,
  `.contains`, `.in_tiling`, `.connected`.
* Diameter bound: `StackWitnessConclusion.diameter`, in the existing orthonormal chart of Υ.
* Tile bound: `StackWitnessConclusion.size`.
* Exact fatness parameters: `StackWitnessConclusion.fatness`, error `C/R + CL/B`, radius R/2.
* At most six class unions: `StackWitnessConclusion.classes` supplies the `SixUnionPresentation R (C*L/B) (C*R²/L) W.card`, with six finite ball-center classes
  and their tiling closures; `p.tiles = W`, `p.tiling = φ`.
* Remainder: `.classes` identifies `p.remainder` with the deterministic `rowRemainder`
  and bounds its size by `(CL/B)|T|`.
* Exceptional counts: `.classes` bounds their sum by `(CR²/L)|T|`, without restrictions on overlaps.
* Family count for every admissible l: `SixUnionCounting`, whose definition above is
  the verbatim conclusion of the compiled `sixUnions` declaration.
* Small-remainder hypothesis and both area–diameter comparisons: `.area_diameter`,
  conditional precisely on `C*L/B ≤ c/R²`.
* Rounded β scales and translation-orbit family count: `StackWitnessEntropy C`;
  its definition above is the complete conclusion of `stackWitness_entropyExponent`.
* Vanishing ηβ, vanishing εβ, diverging Rβ: explicit limits inside `StackWitnessEntropy C`.

-/
