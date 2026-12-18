-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
import all TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopProbeMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # The bare top placement sums at every fixed external degree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG
open scoped BigOperators ENNReal

private theorem topExternal_card_le {s d : ℕ} (degree : Fin s → ℕ) :
    Fintype.card (Fin (2 * (d + 1)) ↪ PlaneSlot degree) ≤
      (2 * (d + 1)).factorial * 16 ^ Fintype.card (PlaneSlot degree) := by
  classical
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left (by decide) _))

private theorem rootedTopOrder_sum_le {s d : ℕ} (a R : ℝ) (hR : 0 ≤ R)
    (M : Position → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (horder : ∀ γ : Fin 4, planeTopRootedSupportOrder a (16 * R) 1 M (0, γ) s ≤
      ENNReal.ofReal (B * |bareCoordinate a| * (1 / 2 : ℝ) ^ s))
    (hd : ∀ (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d),
      let V := ((planeTopRestoredDatum_byWords (s + 1) d).symm (planeTopRestoreDatum Subtype.val (w, D))).1
      ENNReal.ofReal ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight s (w, D)‖ ≤
        bareTuple a R M V / ((s + 1).factorial : ℝ≥0∞))
    (U : Finset (RootedTopWord d × PlaneWickDatum (s + 1) d)) :
    (∑ i ∈ U, ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight s i‖) ≤
      ((2 * (d + 1)).factorial : ℝ) * (4 * B) * |bareCoordinate a| * (1 / 2 : ℝ) ^ s := by
  let E := planeTopRestoredDatum_byWords (s + 1) d
  let f (i : RootedTopWord d × PlaneWickDatum (s + 1) d) :=
    E.symm (planeTopRestoreDatum Subtype.val i)
  let mass (V : Fin (s + 1) → PlaneTopBareVertex) :=
    bareTuple a R M V / ((s + 1).factorial : ℝ≥0∞)
  let C : ℝ≥0∞ := (2 * (d + 1)).factorial
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  calc
    _ ≤ ∑ i ∈ U, mass (f i).1 := Finset.sum_le_sum fun ⟨w, D⟩ _ => hd w D
    _ ≤ ∑' i, mass (f i).1 := ENNReal.sum_le_tsum _
    _ ≤ ∑' V, ∑' _e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun j => (V j).1), mass V := by
      rw [← ENNReal.tsum_sigma]
      exact ENNReal.tsum_comp_le_tsum_of_injective
        (E.symm.injective.comp (planeTopRestoreDatum_injective Subtype.val Subtype.val_injective))
        (fun V => mass V.1)
    _ ≤ ∑' V, C * (bareTuple a (16 * R) M V / ((s + 1).factorial : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro V
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← bareTuple_reserve a R hR M]
      have hc : (Fintype.card (Fin (2 * (d + 1)) ↪ PlaneSlot (fun j => (V j).1)) : ℝ≥0∞) ≤
          C * (16 : ℝ≥0∞) ^ Fintype.card (PlaneSlot (fun j => (V j).1)) := by
        dsimp only [C]
        exact_mod_cast topExternal_card_le (d := d) (fun j => (V j).1)
      calc
        _ ≤ (C * (16 : ℝ≥0∞) ^ Fintype.card (PlaneSlot (fun j => (V j).1))) * mass V :=
          mul_le_mul' hc le_rfl
        _ = _ := by simp only [mass, div_eq_mul_inv]; ac_rfl
    _ = C * ∑ γ : Fin 4, planeTopRootedSupportOrder a (16 * R) 1 M (0, γ) s := by
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      apply congrArg (C * ·)
      exact planeTopBareVertex_tree_originMass_eq a (16 * R) 1 M s
    _ ≤ C * ∑ _γ : Fin 4, ENNReal.ofReal (B * |bareCoordinate a| * (1 / 2 : ℝ) ^ s) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun γ _ => horder γ)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      let N := (2 * (d + 1)).factorial
      change (N : ℝ≥0∞) * 4 * ENNReal.ofReal (B * |bareCoordinate a| * (1 / 2 : ℝ) ^ s) = _
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) * 4)]
      apply congrArg ENNReal.ofReal
      dsimp only [N]
      ring

/-- The same bare radius gives the rooted first moment at each fixed
external degree. The outgoing factorial in the count of retained
embeddings is independent of the perturbative order. -/
theorem rootedTopWick_norm_summable_allDegrees :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ d : ℕ,
      Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
        ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖) := by
  obtain ⟨R, hR, M, hM, hM₀, hdatum⟩ := planeTopWeightedWickDatum_tree_bound_of_moment
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have h16R : 1 ≤ 16 * R := by linarith
  obtain ⟨r, B, hr, hB, horder⟩ := planeTopRootedSupportOrder_geometric (16 * R) h16R 1 M hM hM₀
  refine ⟨r, hr, fun a ha d => ?_⟩
  refine summable_geometric_sigma
    (fun s (i : RootedTopWord d × PlaneWickDatum (s + 1) d) =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight s i‖)
    (fun _ _ => norm_nonneg _) (q := 1 / 2) (by norm_num) (by norm_num)
    (B := ((2 * (d + 1)).factorial : ℝ) * (4 * B) * |bareCoordinate a|) ?_
  intro s U
  apply rootedTopOrder_sum_le a R hR₀ M B hB (fun γ => horder a ha (0, γ) s) _ U
  intro w D
  exact wick_norm_le_bareTuple a R hR₀ M Subtype.val rootedTopWeight w D w.property
    (hdatum a Subtype.val rootedTopWeight w D (rootedTopWeight_le_support w D))

private theorem topTreeValue_of_rootedMass {a w : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (τ : GN 0 d) (q : Probe 1 (2 * (d + 1))) :
    TreeValue a 0 (fun _ => (w, 0)) d τ q
      (topCarryValue a d q τ + ∑' t : Fin τ.1 → Position,
        torusPairing q (topPlacementFastSymbol a τ.2 t d q.color)) := by
  rcases τ with ⟨s, endpoints⟩
  let τ : GN 0 d := ⟨s, endpoints⟩
  let E := topPlacementEquiv endpoints
  let carry := topCarryValue a d q τ
  have hc : HasSum (fun _ : Fin s → Position => carry) carry := by
    by_cases hs : s = 0
    · subst s
      exact hasSum_single (fun j => Fin.elim0 j) fun _ hn => False.elim (hn (Subsingleton.elim _ _))
    · have hz : carry = 0 := by simp [carry, τ, topCarryValue, hs]
      simpa only [hz] using (hasSum_zero : HasSum (fun _ : Fin s → Position => (0 : ℂ)) 0)
  have hf := topFast_hasSum_placements_of_rootedMass h τ q
  have hfull := hc.add hf
  change (∀ i : Fin 1, dressingDefined i.val 0) ∧ HasSum (fun p : ShellTree.Positions 0 ⟨s, endpoints⟩ =>
    torusPairing q ((ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p).symbol d q.color)) _
  refine ⟨?_, (E.hasSum_iff.mpr hfull).congr_fun fun p => ?_⟩
  · intro i p _
    simp
  · rw [top_words_eq_append, torusPairing_symbol_append]
    congr 1
    · by_cases hs : s = 0 <;> simp [carry, topCarryValue, τ, hs, TreeWords.symbol, torusPairing]
    · congr 1
      funext k
      rw [contractFastWords_symbol_top]
      rfl

/-- The placement sum of each bare top tree in (6.58), p. 58,
exists throughout a common small bare interval. -/
theorem topTreeValue_exists :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ (w : ℝ) (d : ℕ)
      (τ : GN 0 d) (q : Probe 1 (2 * (d + 1))),
      ∃ u, TreeValue a 0 (fun _ => (w, 0)) d τ q u := by
  obtain ⟨r, hr, h⟩ := rootedTopWick_norm_summable_allDegrees
  exact ⟨r, hr, fun a ha w d τ q => ⟨_, topTreeValue_of_rootedMass (h a ha d) τ q⟩⟩

/-- The bare top shell has a tested successor in all external degrees
on one small interval, with both summation levels of (6.57)–(6.58),
p. 58. No later shell enters this construction. -/
theorem topStep_exists :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∃ U : Action 1, Step a 0 (fun _ => (bareCoordinate a, 0)) U := by
  classical
  obtain ⟨r, hr, h⟩ := rootedTopWick_norm_summable_allDegrees
  refine ⟨r, hr, fun a ha => ⟨fun d q => torusPairing q (bareSymbol a d q.color) +
    torusPairing q (fun k => ∑' i : TopRelativePlacement d, topOrderedPlacementSymbol a i q.color k),
    ?_⟩⟩
  intro d q
  let endpointsCountable : Countable BareEndpoint := bareEndpoint_countable
  let treesCountable : Countable (GN 0 d) :=
    show Countable (Σ s : ℕ, Fin (s + 1) → BareEndpoint) from inferInstance
  let placementsCountable : Countable (TopRelativePlacement d) := inferInstance
  have hf := torusPairing_hasSum_of_norm_bound q
    (fun i : TopRelativePlacement d => topOrderedPlacementSymbol a i q.color)
    (fun i => continuous_topOrderedPlacementSymbol a i q.color) (topOrderedPlacementBound_summable (h a ha d))
    (fun i => norm_topOrderedPlacementSymbol_le a i q.color)
  have hs := hf.sigma fun τ => (hf.summable.sigma_factor τ).hasSum
  have hs' : HasSum (fun τ : GN 0 d => ∑' t : Fin τ.1 → Position,
    torusPairing q (topPlacementFastSymbol a τ.2 t d q.color)) _ := hs.congr_fun fun τ =>
      tsum_congr fun t => (torusPairing_topOrderedPlacementSymbol ⟨τ, t⟩ q).symm
  refine ⟨_, fun τ => topTreeValue_of_rootedMass (h a ha d) τ q, ?_⟩
  exact (topCarryValue_hasSum a d q).add hs'

end TiltedIsing.Impl.Reference.GMT17Printed
