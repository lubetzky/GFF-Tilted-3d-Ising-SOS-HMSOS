-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryUnionCount

/-!
# Geometric source patterns and their enumeration codes

The data below are exactly the six class unions of §3.1.2 [`sec:fattening`]. Ball centers,
classes, and the full-plane tiling remain existential witnesses, rather than
additional inputs to the counted pattern. The counted carrier consists of actual
lozenge sets modulo ordinary lattice translations.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- A presentation of a source six-union pattern, §3.1.2 [`sec:fattening`]. -/
structure SixUnionPresentation (R δ κ : ℝ) (s : ℕ) where
  tiling : Set (HexVertex × HexVertex)
  perfect : IsPerfectHoneycombMatching tiling
  centers : Fin 6 → Set GeometryPlane
  centers_finite : ∀ i, (centers i).Finite
  tiles : Finset (HexVertex × HexVertex)
  remainder : Finset (HexVertex × HexVertex)
  classes : Fin 6 → Finset (HexVertex × HexVertex)
  orientations : Fin 6 → Fin 3
  size_eq : tiles.card = s
  subset_tiling : (tiles : Set _) ⊆ tiling
  union_eq : tiles = (Finset.univ.biUnion classes) ∪ remainder
  connected : (honeycomb.induce (triangleSupport tiles : Set HexVertex)).Connected
  closure_eq : ∀ i, (classes i : Set _) =
    tilingClosure tiling (diagonalEuclidean ⁻¹' ballUnion (centers i) R)
  remainder_le : (remainder.card : ℝ) ≤ δ * s
  exceptional_le :
    (∑ i, (((classes i).filter fun e => edgeOrientation e.1 e.2 = orientations i).card : ℝ)) ≤ κ * s

/-- Actual source lozenge patterns up to translations, §3.1.2 [`sec:fattening`].
Presentations are existential and are not counted with multiplicity. -/
def sixUnionPatternOrbits (R δ κ : ℝ) (s : ℕ) :=
  {q : Quotient lozengePatternTranslationSetoid //
    ∃ p : SixUnionPresentation R δ κ s,
      Quotient.mk _ (sixUnionUnorderedPattern p.tiles) = q}

/-- Every source presentation has a normalized actual-union code. No support or
matching budget is supplied as an extra premise, §3.1.2 [`sec:fattening`]. -/
theorem SixUnionPresentation.has_combinedCode {R δ κ l : ℝ} {s : ℕ}
    (p : SixUnionPresentation R δ κ s) (n : ℕ+) (hl : 2 ≤ l)
    (hn : (n : ℕ) = ⌊l⌋₊) (hR : 64 * l ≤ R) (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) :
    ∃ (d : HexCoord) (c : SixUnionCombinedCodes n
      (Nat.ceil (98312 * (s : ℝ) / l ^ 2))
      (Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (s : ℝ))) s δ κ),
      c.2.2.val = translateLozengePattern n d (sixUnionUnorderedPattern p.tiles) := by
  classical
  have hUW : ∀ i, p.classes i ⊆ p.tiles := by
    intro i e he
    rw [p.union_eq]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
  have hrem : (p.remainder.card : ℝ) ≤ δ * p.tiles.card := by
    simpa only [p.size_eq] using p.remainder_le
  have ha := sixUnionSupports_admissible n p.tiling p.perfect p.centers hl hn hR hδ hδl
    p.tiles p.remainder p.classes p.closure_eq hUW hrem p.union_eq p.connected
  rw [p.size_eq] at ha
  obtain ⟨d, c, hc⟩ := admissibleSupportTuple_has_rootedCode n _ _ _ ha
  have hclasses : (fun i : Fin 6 => sixUnionCodeSupports c i.castSucc) =
      (fun i => translateTriangleSupport n d (triangleSupport (p.classes i))) := by
    funext i
    simpa [sixUnionCodeSupports, sixUnionTriangleSupport] using hc i.castSucc
  have hzero : sixUnionCodeSupports c 6 =
      translateTriangleSupport n d (triangleSupport p.remainder) := by
    simpa [sixUnionCodeSupports, sixUnionTriangleSupport] using hc 6
  obtain ⟨hb, hr⟩ := sixUnion_geometricCandidateBudgets p.tiling p.perfect p.tiles
    p.remainder p.classes p.subset_tiling p.union_eq hrem
  rw [p.size_eq] at hb hr
  let cb : SixUnionBudgetedSupportCodes n
      (Nat.ceil (98312 * (s : ℝ) / l ^ 2))
      (Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (s : ℝ))) s δ := ⟨c, by
    constructor
    · have hc' (i : Fin 6) := congrFun hclasses i
      simpa only [hc', blackVertexCount_translate] using hb
    · simpa only [hzero, blackVertexCount_translate] using hr⟩
  have hm : (∑ i, ((p.classes i).filter fun e =>
      edgeOrientation e.1 e.2 = p.orientations i).card) ≤ ⌊κ * s⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast p.exceptional_le
  obtain ⟨Z, hZ⟩ := sixUnionGeometricUnion_mem_fiber p.tiling p.perfect p.tiles
    p.remainder p.classes p.subset_tiling p.union_eq p.orientations ⌊κ * s⌋₊ hm
  have hex : ∃ Zc : SixUnionPatternFiber
      (fun i => sixUnionCodeSupports c i.castSucc) (sixUnionCodeSupports c 6)
        p.orientations ⌊κ * s⌋₊,
      Zc.val = translateLozengePattern n d (sixUnionUnorderedPattern p.tiles) := by
    rw [hclasses, hzero]
    exact ⟨Z.translate n d, by rw [SixUnionPatternFiber.translate_val, hZ]⟩
  obtain ⟨Zc, hZc⟩ := hex
  exact ⟨d, ⟨cb, p.orientations, Zc⟩, hZc⟩

/-- A source translation orbit has an actual union code representing the same
orbit, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionPatternOrbit_has_code {R δ κ l : ℝ} {s : ℕ}
    (n : ℕ+) (hl : 2 ≤ l) (hn : (n : ℕ) = ⌊l⌋₊) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) (q : sixUnionPatternOrbits R δ κ s) :
    ∃ c : SixUnionCombinedCodes n
      (Nat.ceil (98312 * (s : ℝ) / l ^ 2))
      (Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (s : ℝ))) s δ κ,
      Quotient.mk lozengePatternTranslationSetoid c.2.2.val = q.val := by
  obtain ⟨p, hp⟩ := q.property
  obtain ⟨d, c, hc⟩ := p.has_combinedCode n hl hn hR hδ hδl
  refine ⟨c, ?_⟩
  rw [← hp]
  apply Quotient.sound
  refine ⟨(-((n : ℤ) * d.1), -((n : ℤ) * d.2)), ?_⟩
  rw [hc, translateLozengePattern_as_unit n d, translateLozengePattern_add]
  simp only [Prod.mk_add_mk, neg_add_cancel]
  exact translateLozengePattern_zero 1 _

/-- Source pattern orbits choose codes without counting their presentations. -/
noncomputable def sixUnionPatternOrbitCode {R δ κ l : ℝ} {s : ℕ}
    (n : ℕ+) (hl : 2 ≤ l) (hn : (n : ℕ) = ⌊l⌋₊) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) (q : sixUnionPatternOrbits R δ κ s) :
    SixUnionCombinedCodes n (Nat.ceil (98312 * (s : ℝ) / l ^ 2))
      (Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (s : ℝ))) s δ κ :=
  (sixUnionPatternOrbit_has_code n hl hn hR hδ hδl q).choose

/-- Different actual translation orbits have different combined codes. -/
theorem sixUnionPatternOrbitCode_injective {R δ κ l : ℝ} {s : ℕ}
    (n : ℕ+) (hl : 2 ≤ l) (hn : (n : ℕ) = ⌊l⌋₊) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) :
    Function.Injective (sixUnionPatternOrbitCode (κ := κ) (s := s) n hl hn hR hδ hδl) := by
  intro q r h
  apply Subtype.ext
  have hq := (sixUnionPatternOrbit_has_code n hl hn hR hδ hδl q).choose_spec
  have hr := (sixUnionPatternOrbit_has_code n hl hn hR hδ hδl r).choose_spec
  change Quotient.mk lozengePatternTranslationSetoid
    (sixUnionPatternOrbitCode n hl hn hR hδ hδl q).2.2.val = q.val at hq
  change Quotient.mk lozengePatternTranslationSetoid
    (sixUnionPatternOrbitCode n hl hn hR hδ hδl r).2.2.val = r.val at hr
  rw [h] at hq
  exact hq.symm.trans hr

/-- The source entropy is nonnegative throughout its stated range. -/
theorem sixUnionEntropy_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (hκone : κ ≤ 1) :
    0 ≤ sixUnionEntropy κ := by
  by_cases hz : κ = 0
  · simp [hz]
  have hp : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hz)
  have he : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp (by norm_num)
  have hq : 1 ≤ Real.exp 1 / κ := (one_le_div hp).mpr (hκone.trans he)
  exact mul_nonneg hκ (Real.log_nonneg hq)

/-- Lemma 3.5 [`lem:class-unions`], §3.1.2 [`sec:fattening`]. The counted family is the actual geometric
source family modulo translations. Constants are absolute and chosen before every
scale, tiling, class presentation, and size. -/
theorem sixUnions :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ C_l : ℝ → ℝ,
      (∀ l : ℝ, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (l R δ κ : ℝ) (s : ℕ+),
        2 ≤ l → C * l ≤ R → δ * l ^ 2 ≤ 1 → 0 ≤ κ → κ ≤ 1 →
        Finite (sixUnionPatternOrbits R δ κ s) ∧
        (Nat.card (sixUnionPatternOrbits R δ κ s) : ℝ) ≤
          C_l l * Real.exp (C *
            (1 / l ^ 2 + l / R + δ * l ^ 2 + sixUnionEntropy κ) * (s : ℝ)) := by
  let E : ℝ := Real.exp 560000
  let C : ℝ := 729 * E + 55200000020
  let C_l : ℝ → ℝ := fun _ => 729 * E
  have hE : 1 ≤ E := Real.one_le_exp (by norm_num)
  have hC : 64 ≤ C := by dsimp [C]; linarith
  refine ⟨C, by linarith, C_l, ?_, ?_⟩
  · intro l hl
    have hl2 : 1 ≤ l ^ 2 := by nlinarith
    constructor
    · dsimp [C_l]; linarith
    · dsimp [C_l, C]
      nlinarith [sq_nonneg l]
  · intro l R δ κ s hl hR hδl hκ hκone
    by_cases hδ : 0 ≤ δ
    · have hlpos : 0 < l := by linarith
      have hR64 : 64 * l ≤ R := by nlinarith
      have hRpos : 0 < R := by nlinarith
      let n : ℕ+ := ⟨⌊l⌋₊, Nat.floor_pos.mpr (by linarith)⟩
      have hn : (n : ℕ) = ⌊l⌋₊ := rfl
      let M := Nat.ceil (98312 * (s : ℝ) / l ^ 2)
      let K := Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (s : ℝ))
      have hi := sixUnionPatternOrbitCode_injective (κ := κ) (s := s) n hl hn hR64 hδ hδl
      refine ⟨Finite.of_injective _ hi, ?_⟩
      have hc := Nat.card_le_card_of_injective _ hi
      have hcR : (Nat.card (sixUnionPatternOrbits R δ κ s) : ℝ) ≤
          Nat.card (SixUnionCombinedCodes n M K s δ κ) := by exact Nat.cast_le.mpr hc
      have hs := rootedSupportEncoding_source_scale_count l R δ s hl hR64 hδ hδl s.pos n hn
      have hf := sixUnionCombinedCodes_card_le n M K s hδ hκ hκone
      have hbase : 0 ≤ 1 / l ^ 2 + l / R + δ * l ^ 2 := by positivity
      have hent := sixUnionEntropy_nonneg hκ hκone
      have hδbase : δ ≤ 1 / l ^ 2 + l / R + δ * l ^ 2 := by
        have hl2 : 1 ≤ l ^ 2 := by nlinarith
        have hq : 0 ≤ l / R := by positivity
        have hi : 0 ≤ 1 / l ^ 2 := by positivity
        nlinarith
      have hcoeff : E + 55200000000 + 10 ≤ C := by dsimp [C]; linarith
      have hC10 : 10 ≤ C := by linarith
      have hex : (E + 55200000000) *
          (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) +
          10 * (δ + sixUnionEntropy κ) * (s : ℝ) ≤
          C * (1 / l ^ 2 + l / R + δ * l ^ 2 + sixUnionEntropy κ) * (s : ℝ) := by
        have h₁ := mul_le_mul_of_nonneg_right hcoeff hbase
        have h₂ := mul_le_mul_of_nonneg_right hC10 hent
        have h₃ : (E + 55200000000) * (1 / l ^ 2 + l / R + δ * l ^ 2) +
            10 * (δ + sixUnionEntropy κ) ≤
            C * (1 / l ^ 2 + l / R + δ * l ^ 2 + sixUnionEntropy κ) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (s : ℝ) by positivity)]
      calc
        _ ≤ (Nat.card (SixUnionCombinedCodes n M K s δ κ) : ℝ) := hcR
        _ ≤ (Nat.card (supportAnimalCodeFamily n M K) : ℝ) * 729 *
            Real.exp (10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := hf
        _ ≤ (E * Real.exp ((E + 55200000000) *
            (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ))) * 729 *
            Real.exp (10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := by gcongr
        _ = (729 * E) * Real.exp ((E + 55200000000) *
            (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) +
            10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := by rw [Real.exp_add]; ring
        _ ≤ _ := by
          dsimp [C_l]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)
    · have hempty : IsEmpty (sixUnionPatternOrbits R δ κ s) := by
        refine ⟨fun q => ?_⟩
        obtain ⟨p, _⟩ := q.property
        have hspos : 0 < (s : ℝ) := by exact_mod_cast s.pos
        have hr : 0 ≤ δ * (s : ℝ) := (Nat.cast_nonneg p.remainder.card).trans p.remainder_le
        have hn : δ < 0 := lt_of_not_ge hδ
        nlinarith
      letI := hempty
      exact ⟨inferInstance, by simp only [Nat.card_of_isEmpty, Nat.cast_zero]; positivity⟩

end TiltedIsing.Impl.Lozenge

/-!
## Lemma 3.5 [`lem:class-unions`]

Lean statement verbatim:

```lean
theorem sixUnions :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ C_l : ℝ → ℝ,
      (∀ l : ℝ, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (l R δ κ : ℝ) (s : ℕ+),
        2 ≤ l → C * l ≤ R → δ * l ^ 2 ≤ 1 → 0 ≤ κ → κ ≤ 1 →
        Finite (sixUnionPatternOrbits R δ κ s) ∧
        (Nat.card (sixUnionPatternOrbits R δ κ s) : ℝ) ≤
          C_l l * Real.exp (C *
            (1 / l ^ 2 + l / R + δ * l ^ 2 + sixUnionEntropy κ) * (s : ℝ))
```

- Absolute constant: `∃ C : ℝ, 1 ≤ C` before every scale and pattern datum.
- Scale-dependent prefactor: `∃ C_l : ℝ → ℝ`, with `1 ≤ C_l l ≤ C*l²` for `l ≥ 2`.
- Every admissible scale: `∀ l R δ κ`, `2 ≤ l`, `C*l ≤ R`, `δ*l² ≤ 1`, `0 ≤ κ ≤ 1`.
- Remainder fraction: no extra nonnegativity premise on δ is imposed. The proof
  derives it from a source presentation, and proves the counted family empty when δ < 0.
- Connected positive size: `s : ℕ+`; `SixUnionPresentation.size_eq` and `.connected`.
- Actual full-plane tiling pattern: `.tiling`, `.perfect`, `.tiles`, `.subset_tiling`.
- At most six classes and remainder: `.classes : Fin 6 → Finset ...`, `.remainder`,
  `.union_eq`, and `.remainder_le`; unused classes may have empty center sets.
- Each class is a tiling closure of finitely many radius-R balls: `.centers`,
  `.centers_finite`, `.closure_eq`, in the diagonal-plane isometric chart.
- Fixed class orientations: `.orientations : Fin 6 → Fin 3`.
- Total exceptional tiles at most κs: `.exceptional_le`, summed across all classes.
- Count up to translations: `sixUnionPatternOrbits` is the subtype of ordinary
  lattice-translation orbits containing at least one such presentation. The
  presentation is existential, so it is never counted with multiplicity.
- Carrier transfer: `sixUnionUnorderedPattern` is the existing `PatternCount`
  lozenge carrier; its support and tile count equal those of the geometric patch.
- Finiteness: the first conclusion supplies `Finite` explicitly. The injection
  `sixUnionPatternOrbitCode_injective` rules out a vacuous `Nat.card` count.
- Enumeration: second conclusion is the displayed source bound.
- Zero entropy convention: `sixUnionEntropy_zero` gives κlog(e/κ) = 0 at κ = 0.
- Overlaps: no multiplicity bound on balls, tubes, or classes is assumed.
- Final matching-count clause, §3.1.2 [`sec:fattening`]: `sixUnionCombinedCodes_card_le`
  multiplies the actual union-fiber count by the rooted support-code count and
  the 729 orientation choices. `SixUnionPresentation.has_combinedCode` supplies
  these codes for every geometric source presentation, with no extra budget premise.

-/
