-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchEntropySelection
public import TiltedIsing.External.FreeLiquidLawExistence
import Mathlib.Tactic

/-! # Large partition function on an actual selected boundary patch

Lemma 5.3 [`lem:entropy-patch`]. The two external premises are exactly the free-liquid existence and
entropy–pressure inputs. The threshold obtained here is uniform over all normalized
liquid weights, hence in particular on every compact slope set.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The selected interior contains all but at most `8L` vertices of
each color in the square of `L²` fundamental cells. -/
theorem selectedPatchInterior_color_count (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (c : Bool) :
    (L : ℝ)^2 - 8 * L ≤
      Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = c} := by
  classical
  let Q := (entropySquare L).filter fun v => v.2 = c
  let D := (entropyInterior L T).filter fun v => v.2 = c
  have hsub : D ⊆ Q := by
    intro v hv
    obtain ⟨hv,hc⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨((mem_entropyInterior L T v).mp hv).1,hc⟩
  have hQ : Q = (entropyCells L).product ({c} : Finset Bool) := by
    ext v
    simp only [Q, entropySquare, Finset.product_eq_sprod, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_singleton]
  have hQcard : Q.card = L^2 := by
    rw [hQ, Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton, mul_one]
    simp [entropyCells, Finset.card_product, Int.card_Ico, pow_two]
  have hdiff : Q \ D = (entropySquare L \ entropyInterior L T).filter (fun v => v.2 = c) := by
    ext v
    simp only [Q, D, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hcount := Finset.card_sdiff_add_card_eq_card hsub
  rw [hQcard, hdiff] at hcount
  have hremoved := entropyInterior_removed_card_le L T c
  let e : {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = c} ≃ D :=
    Equiv.subtypeEquivRight (fun v => by simp [D])
  have hDcard : Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = c} = D.card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [hDcard]
  have hn : L^2 ≤ D.card + 8*L := by omega
  have hn' : (L : ℝ)^2 ≤ D.card + 8*L := by exact_mod_cast hn
  linarith

/-- Node `lem:entropy-patch` (Lemma 5.3 [`lem:entropy-patch`]), conditional exactly on
the free-liquid existence and entropy–pressure inputs. `T` constructs the actual balanced region,
its canonical enumeration, and its positive weighted partition function.
The threshold and the boundary-loss constant precede every weight. -/
theorem entropyPatchNode_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ w : LiquidHoneycombWeights,
      ∃ T : Dimers.PlaneHoneycombMatching,
        (∀ v ∈ entropySquare L \ entropyInterior L T, v ∈ entropyBoundary L) ∧
        (∀ c : Bool, (L : ℝ)^2 - C * L ≤
          Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = c}) ∧
        Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} =
          Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = false} ∧
        let Z := entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w)
        ‖(bipartiteSourceKernel (entropyInteriorEnumeration L T).graph
          (fun e => (entropyInteriorKernel L T w e : ℂ)) 0).det‖ = Z ∧
          Real.exp ((freeDimerPressure w - δ) * (L : ℝ)^2) ≤ Z := by
  obtain ⟨C₀,hC₀,hselect⟩ := entropyPatchSelectedPartition_of_entropyPressureInput hpressure
  let C := max C₀ 8
  refine ⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro δ hδ
  obtain ⟨L₀,hL₀⟩ := exists_nat_ge (C₀ / δ)
  refine ⟨L₀,?_⟩
  intro L hL w
  obtain ⟨μ,hprob,hlim,_,hμ⟩ := hexistence w
  letI := hprob
  obtain ⟨T,_,_,hdet,hbound⟩ := hselect w μ hlim hμ L
  refine ⟨T, ?_, ?_, entropyInterior_balanced L T, hdet, ?_⟩
  · intro v hv
    obtain ⟨hvQ,hvD⟩ := Finset.mem_sdiff.mp hv
    exact entropyCrossing_boundary L T v hvQ (fun hm =>
      hvD ((mem_entropyInterior L T v).mpr ⟨hvQ,hm⟩))
  · intro c
    have h := selectedPatchInterior_color_count L T c
    have hCL := mul_le_mul_of_nonneg_right (le_max_right C₀ 8) (Nat.cast_nonneg L)
    change (L : ℝ)^2 - max C₀ 8 * L ≤ _
    linarith
  · exact hbound δ hδ (hL₀.trans (by exact_mod_cast hL))

end TiltedIsing.Impl.RG

/-!
## EntropyPatchNode_of_externalInputs

Lean statement, verbatim:

```lean
theorem entropyPatchNode_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ w : LiquidHoneycombWeights,
      ∃ T : Dimers.PlaneHoneycombMatching,
        (∀ v ∈ entropySquare L \ entropyInterior L T, v ∈ entropyBoundary L) ∧
        (∀ c : Bool, (L : ℝ)^2 - C * L ≤
          Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = c}) ∧
        Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} =
          Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = false} ∧
        let Z := entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w)
        ‖(bipartiteSourceKernel (entropyInteriorEnumeration L T).graph
          (fun e => (entropyInteriorKernel L T w e : ℂ)) 0).det‖ = Z ∧
          Real.exp ((freeDimerPressure w - δ) * (L : ℝ)^2) ≤ Z
```

* Premises: `hexistence : FreeLiquidLawExistenceInput` is exactly the free-liquid law-existence input and `hpressure : FreeLiquidEntropyPressureInput` is exactly the free-liquid entropy–pressure input.
* Constant scope (Lemma 5.3 [`lem:entropy-patch`]; the proof of Lemma 5.3 [`lem:entropy-patch`]): `C` is positive and quantified before `δ`, `L`, and all weights.
* Error and size (Lemma 5.3 [`lem:entropy-patch`]): `∀ δ > 0, ∃ L₀, ∀ L ≥ L₀`.
* Uniformity (Lemma 5.3 [`lem:entropy-patch`]): `L₀` precedes `w`, giving uniformity over all normalized liquid weights, stronger than uniformity on a compact set.
* Selected actual region: the existential sample `T` constructs `entropyInterior L T`, a subset of `entropySquare L` by its definition; its size and balanced enumeration are constructed, not assumed.
* Fixed-width boundary removal: the first conjunct puts every removed vertex in the actual width-one `entropyBoundary L`.
* Counts of both colors: `∀ c : Bool`, the color count is at least `L² - C L`; the proof derives the estimate from the cardinality `L²` of the square and the absolute `8L` removed-vertex bound.
* Balance: equality of the two color counts follows from the sampled mate involution, `entropyInterior_balanced`.
* Determinant and partition function (Lemma 5.3 [`lem:entropy-patch`]): the final two conjuncts give the actual determinant norm equal to the positive weighted partition sum, at least the printed exponential.
* No entropy–pressure or free-law theorem is asserted unconditionally. Both hypotheses are the exact interfaces; all finite selection, weight, phase and cardinality arguments are internal.
-/
