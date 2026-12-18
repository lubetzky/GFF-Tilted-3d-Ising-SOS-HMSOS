-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotPhases
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchGram
public import TiltedIsing.Impl.RG.TorusFatTransformationKernel
import Mathlib.Tactic

/-! # The phase of one projected canonical input (part of step (c))

The comparison of the principal images with the planar summands (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: "the periodized propagator with character `θ` is the sum over the
period lattice of the plane propagator at the translated positions, multiplied
by unit phases") collects, for every input of a BBF summand, three unit phases:

* the slot phases of its `n` white and `n` black slots (`torusFirstStepSlotPhase`,
  whose product does not depend on the lift, `torusFirstStep_slotPhase_prod_lift`);
* the twists `y(r)` of its dimers in the torus edge coefficients
  (`rgBerezinEdgeCoefficient`), absent from the planar coefficients at unit twist;
* the diagonal gauges `gB`, `gW` relating the projected torus patch matrix to the
  planar selected matrix (`torusFirstStep_projectedCanonicalPatch_matrix_gauge`),
  hence the determinant ratio `det K / det M = ∏ gB · ∏ gW`.

`torusFirstStep_canonicalInput_slotPhase_edgeTwist` shows that these cancel:
(slot phases) · (dimer twists) = ∏ gB · ∏ gW. The proof is per slot and per dimer:
the slot phases and the gauges differ by `μ · τ(R b) / τ(R w)` at each slot
(`b`, `w` its black and white sites), the black and white sites of the slots are
the black and white endpoints of the dimers of the pattern, and across a dimer
`τ(R(w − b)) = μ · y(r)` (`rgTorusLocalTwistGauge_step`).

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The orientation character at a mode-coordinate honeycomb offset is the mode
gauge times the twist of that orientation. -/
theorem torusFirstStepOrientationCharacter_modeOffset (y : Fin 3 → ℂ) (hy0 : y 0 = 1)
    (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (r : Fin 3) :
    torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (honeycombOffset r)) =
      torusFirstStepModeGauge y * y r := by
  have hy1' : y 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hy1
    exact zero_ne_one hy1
  have h := rgTorusLocalTwistGauge_step y 0 hy0 hy1' hy2 r
  have h2 : honeycombOffset (2 : Fin 3) = 0 := rfl
  rw [h2, sub_zero, zero_add,
    torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2] at h
  rw [h]
  simp [rgTorusLocalTwistGauge]

/-- A dimer of a planar pattern runs from its black endpoint to the white vertex
at the honeycomb offset of its orientation. -/
theorem rgPlanarPattern_edge_eq (Q : RGPlanarPattern) (e : HexVertex × HexVertex)
    (he : e ∈ rgPlanarPatternEdges Q) :
    e.1 = blackVertex e.1.1 ∧
      e.2 = whiteVertex (e.1.1 + honeycombOffset (edgeOrientation e.1 e.2)) := by
  have hmem : e ∈ Q.1.1 := Q.2.1.mem_toFinset.mp he
  have hb : e.1.2 = true := Q.blackFirst e hmem
  have he1 : e.1 = blackVertex e.1.1 := Prod.ext rfl (by simp [blackVertex, hb])
  refine ⟨he1, ?_⟩
  have hadj := Q.1.2.1 e hmem
  rw [he1] at hadj
  obtain ⟨i, hi⟩ := (honeycomb_adj_black_iff _ _).mp hadj
  have hor : edgeOrientation e.1 e.2 = i := by
    rw [he1, hi, edgeOrientation_blackNeighbor]
  rw [hor, hi]
  congr 1
  rcases e with ⟨⟨⟨px, py⟩, c⟩, w⟩
  fin_cases i <;> simp [honeycombNeighborCoord, honeycombOffset, sub_eq_add_neg]

/-- Two dimers of a planar pattern with the same black endpoint coincide. -/
theorem rgPlanarPattern_edge_eq_of_black (Q : RGPlanarPattern) {e f : HexVertex × HexVertex}
    (he : e ∈ rgPlanarPatternEdges Q) (hf : f ∈ rgPlanarPatternEdges Q)
    (h : e.1.1 = f.1.1) : e = f := by
  have h1 : e.1 = f.1 := by
    rw [(rgPlanarPattern_edge_eq Q e he).1, (rgPlanarPattern_edge_eq Q f hf).1, h]
  exact Q.1.2.2 e (Q.2.1.mem_toFinset.mp he) f (Q.2.1.mem_toFinset.mp hf) (Or.inl h1)

/-- Two dimers of a planar pattern with the same white endpoint coincide. -/
theorem rgPlanarPattern_edge_eq_of_white (Q : RGPlanarPattern) {e f : HexVertex × HexVertex}
    (he : e ∈ rgPlanarPatternEdges Q) (hf : f ∈ rgPlanarPatternEdges Q)
    (h : e.2.1 = f.2.1) : e = f := by
  have h2 : e.2 = f.2 := by
    have hc : e.2.2 = f.2.2 := by
      rw [(rgPlanarPattern_edge_eq Q e he).2, (rgPlanarPattern_edge_eq Q f hf).2]
      rfl
    exact Prod.ext h hc
  exact Q.1.2.2 e (Q.2.1.mem_toFinset.mp he) f (Q.2.1.mem_toFinset.mp hf)
    (Or.inr (Or.inr (Or.inr h2)))

/-- **The black sites of a canonical input are the black endpoints of its
dimers.** -/
theorem firstTreeCanonicalInputData_black_image (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) :
    Finset.univ.image (firstTreeCanonicalInputData L M p).2.2.black =
      (rgPlanarPatternEdges p.1).image (fun e => e.1.1) := by
  set S := (firstTreeCanonicalInputData L M p).2.2
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have he : firstTreePatchVertexEquiv (blackVertex (S.black i)) ∈ firstTreePatchSupport S := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [firstTreeCanonicalInputData_support] at he
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp he
    have hv' : blackVertex (S.black i) ∈ rgPlanarPatternSupportFinset p.1 :=
      (firstTreePatchVertexEquiv.injective heq) ▸ hv
    obtain ⟨e, hE, hx⟩ := Finset.mem_biUnion.mp hv'
    refine Finset.mem_image.mpr ⟨e, hE, ?_⟩
    have hEq := rgPlanarPattern_edge_eq p.1 e hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [← hx]
      rfl
    · have hc := congrArg Prod.snd hx
      rw [hEq.2] at hc
      simp [blackVertex, whiteVertex] at hc
  · rw [Finset.card_image_of_injOn (fun e he f hf h => rgPlanarPattern_edge_eq_of_black p.1 he hf h),
      Finset.card_image_of_injective _ S.black_injective, Finset.card_univ, Fintype.card_fin,
      rgPlanarPatternEdges_card, firstTreeCanonicalInputData_size]

/-- **The white sites of a canonical input are the white endpoints of its
dimers.** -/
theorem firstTreeCanonicalInputData_white_image (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput) :
    Finset.univ.image (firstTreeCanonicalInputData L M p).2.2.white =
      (rgPlanarPatternEdges p.1).image (fun e => e.2.1) := by
  set S := (firstTreeCanonicalInputData L M p).2.2
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have he : firstTreePatchVertexEquiv (whiteVertex (S.white i)) ∈ firstTreePatchSupport S := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [firstTreeCanonicalInputData_support] at he
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp he
    have hv' : whiteVertex (S.white i) ∈ rgPlanarPatternSupportFinset p.1 :=
      (firstTreePatchVertexEquiv.injective heq) ▸ hv
    obtain ⟨e, hE, hx⟩ := Finset.mem_biUnion.mp hv'
    refine Finset.mem_image.mpr ⟨e, hE, ?_⟩
    have hEq := rgPlanarPattern_edge_eq p.1 e hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · have hc := congrArg Prod.snd hx
      rw [hEq.1] at hc
      simp [blackVertex, whiteVertex] at hc
    · rw [← hx]
      rfl
  · rw [Finset.card_image_of_injOn (fun e he f hf h => rgPlanarPattern_edge_eq_of_white p.1 he hf h),
      Finset.card_image_of_injective _ S.white_injective, Finset.card_univ, Fintype.card_fin,
      rgPlanarPatternEdges_card, firstTreeCanonicalInputData_size]

/-- **Slot phases, dimer twists and the patch gauges of one canonical input.**
For a canonical planar input `p` with patch data `(n, S)`, the product of the
slot phases of its `n` white and `n` black slots at the zero lift, times the
twists `y(r)` of its dimers, equals the product of the diagonal gauges `gB`, `gW`
of `torusFirstStep_projectedCanonicalPatch_matrix_gauge`. -/
theorem torusFirstStep_canonicalInput_slotPhase_edgeTwist (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) :
    let n := (firstTreeCanonicalInputData L M p).1
    let S := (firstTreeCanonicalInputData L M p).2.2
    let gB (i : Fin n) := if S.patch i = none then 1 else
      (torusFirstStepModeGauge y)⁻¹ *
        (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹
    let gW (j : Fin n) := if S.patch j = none then 1 else
      rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))
    (∏ i, torusFirstStepSlotPhase y S 0 i true * torusFirstStepSlotPhase y S 0 i false) *
        ∏ e ∈ rgPlanarPatternEdges p.1, y (edgeOrientation e.1 e.2) =
      (∏ i, gB i) * ∏ j, gW j := by
  intro n S gB gW
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let μ := torusFirstStepModeGauge y
  have hμ : μ ≠ 0 := Complex.exp_ne_zero _
  have hτ (x : HexCoord) : τ x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  have hloc (x : HexCoord) : rgTorusLocalTwistGauge y x = τ x :=
    torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2 x
  have h2 : honeycombOffset (2 : Fin 3) = 0 := rfl
  -- per slot: slot phases = gauges times `μ τ(R b) / τ(R w)`
  have hslot (i : Fin n) :
      torusFirstStepSlotPhase y S 0 i true * torusFirstStepSlotPhase y S 0 i false =
        gB i * gW i * (μ * τ (R (S.black i)) * (τ (R (S.white i)))⁻¹) := by
    simp only [τ, R, μ]
    unfold torusFirstStepSlotPhase torusFirstStepProjectedColumnPhase
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, map_zero,
      AddChar.map_zero_eq_one, one_mul, gB, gW, hloc, h2, sub_zero]
    simp only [τ]
    have h1 := hτ (R (S.black i))
    have h3 := hτ (R (S.white i))
    simp only [τ] at h1 h3
    by_cases hp : S.patch i = none
    · simp only [hp, ite_true, one_mul]
      field_simp
    · simp only [hp, ite_false]
      have hμ' : torusFirstStepModeGauge y ≠ 0 := hμ
      field_simp
      rw [div_self h3, div_self (mul_ne_zero h3 h1)]
  -- the black and white sites are the endpoints of the dimers
  have hblack : ∏ i, τ (R (S.black i)) = ∏ e ∈ rgPlanarPatternEdges p.1, τ (R e.1.1) := by
    rw [← Finset.prod_image (f := fun x => τ (R x)) (fun i _ j _ h => S.black_injective h),
      firstTreeCanonicalInputData_black_image L M p,
      Finset.prod_image (fun e he f hf h => rgPlanarPattern_edge_eq_of_black p.1 he hf h)]
  have hwhite : ∏ i, τ (R (S.white i)) = ∏ e ∈ rgPlanarPatternEdges p.1, τ (R e.2.1) := by
    rw [← Finset.prod_image (f := fun x => τ (R x)) (fun i _ j _ h => S.white_injective h),
      firstTreeCanonicalInputData_white_image L M p,
      Finset.prod_image (fun e he f hf h => rgPlanarPattern_edge_eq_of_white p.1 he hf h)]
  have hn : n = (rgPlanarPatternEdges p.1).card := by
    rw [rgPlanarPatternEdges_card]
    exact firstTreeCanonicalInputData_size L M p
  -- across a dimer, `μ τ(R b) / τ(R w) · y(r) = 1`
  have hedge (e : HexVertex × HexVertex) (he : e ∈ rgPlanarPatternEdges p.1) :
      μ * τ (R e.1.1) * (τ (R e.2.1))⁻¹ * y (edgeOrientation e.1 e.2) = 1 := by
    have hE := (rgPlanarPattern_edge_eq p.1 e he).2
    have hw : e.2.1 = e.1.1 + honeycombOffset (edgeOrientation e.1 e.2) :=
      congrArg Prod.fst hE
    have hoff := torusFirstStepOrientationCharacter_modeOffset y hy0 hy1 hy2
      (edgeOrientation e.1 e.2)
    have hy : y (edgeOrientation e.1 e.2) ≠ 0 := by
      intro h0
      have : τ (R (honeycombOffset (edgeOrientation e.1 e.2))) = 0 := by
        change torusFirstStepOrientationCharacter y _ = 0
        rw [hoff, h0, mul_zero]
      exact hτ _ this
    rw [hw, map_add, AddChar.map_add_eq_mul]
    change μ * τ (R e.1.1) * (τ (R e.1.1) * torusFirstStepOrientationCharacter y
      (torusFirstStepModeCoordinates (honeycombOffset (edgeOrientation e.1 e.2))))⁻¹ *
        y (edgeOrientation e.1 e.2) = 1
    rw [hoff]
    have h1 := hτ (R e.1.1)
    simp only [τ, R, μ] at h1 hμ ⊢
    field_simp
  calc (∏ i, torusFirstStepSlotPhase y S 0 i true * torusFirstStepSlotPhase y S 0 i false) *
          ∏ e ∈ rgPlanarPatternEdges p.1, y (edgeOrientation e.1 e.2)
      = ((∏ i, gB i) * ∏ j, gW j) * (μ ^ n * (∏ i, τ (R (S.black i))) *
          (∏ i, τ (R (S.white i)))⁻¹ *
            ∏ e ∈ rgPlanarPatternEdges p.1, y (edgeOrientation e.1 e.2)) := by
        simp only [hslot, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        ring
    _ = ((∏ i, gB i) * ∏ j, gW j) * ∏ e ∈ rgPlanarPatternEdges p.1,
          (μ * τ (R e.1.1) * (τ (R e.2.1))⁻¹ * y (edgeOrientation e.1 e.2)) := by
        have hμn : μ ^ n = ∏ _e ∈ rgPlanarPatternEdges p.1, μ := by
          rw [Finset.prod_const, ← hn]
        rw [hblack, hwhite, hμn]
        simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    _ = (∏ i, gB i) * ∏ j, gW j := by
        rw [Finset.prod_eq_one hedge, mul_one]

end TiltedIsing.Impl.RG

/-! ## Statements

All declarations are proof structure for the phase bookkeeping of
`lem:finite-size-source-kernels` at the first integration (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`],
"multiplied by unit phases"; used by Theorem 5.15 [`thm:torus-first-step`]). None is
a source node; no premise of a source statement is involved.

* `torusFirstStepOrientationCharacter_modeOffset` — `τ(R(off r)) = μ · y(r)` for
  `y 0 = 1`, `|y 1| = |y 2| = 1` (from `rgTorusLocalTwistGauge_step` at `0` and
  `rgTorusLocalTwistGauge = τ`).
* `rgPlanarPattern_edge_eq`, `rgPlanarPattern_edge_eq_of_black`,
  `rgPlanarPattern_edge_eq_of_white` — a dimer of a planar pattern is
  `(black p, white (p + off r))` with `r` its orientation; dimers sharing an
  endpoint coincide (the pattern is a matching).
* `firstTreeCanonicalInputData_black_image`, `firstTreeCanonicalInputData_white_image`
  — the black (white) sites of the canonical patch data of either label are
  exactly the black (white) endpoints of the dimers (support identity
  `firstTreeCanonicalInputData_support` and `n = |P|`).
* `torusFirstStep_canonicalInput_slotPhase_edgeTwist` — for every canonical input
  `p` and unit twist `y` (`y 0 = 1`, `|y 1| = |y 2| = 1`):
  `(∏_i slotPhase(i, white) · slotPhase(i, black)) · ∏_{e ∈ P} y(r_e) = ∏ gB · ∏ gW`,
  with `gB`, `gW` the gauges of `torusFirstStep_projectedCanonicalPatch_matrix_gauge`.
  Computation: at slot `i` the left factor is `gB_i gW_i · μ τ(R b_i)/τ(R w_i)`
  (both for identity slots and for transformed slots); the products over slots of
  `τ(R b_i)`, `τ(R w_i)` are the products over dimers of the black and white
  endpoints; across a dimer `w = b + off r` and `τ(R off r) = μ y(r)`, so
  `μ τ(R b)/τ(R w) · y(r) = 1`.
-/
