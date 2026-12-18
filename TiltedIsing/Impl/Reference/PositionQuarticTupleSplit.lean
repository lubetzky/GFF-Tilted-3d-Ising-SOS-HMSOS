-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticCarry
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import Mathlib.Tactic

/-! # Separating the carried quartic from the contracted tuples -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- In each tuple the untrimmed quartic contact sum at the outgoing
normalization splits into the actual Wick contact sum and the
no-contraction sum. At positive logarithm order the latter vanishes. -/
theorem nativePositionQuarticTuple_split
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let G := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let ζ := nativeDivisor D g (j+1)
    let S := NativePositionRetainedSubset (fun l => labels.degree _ (p l))
      (fun l => labels.colors _ (p l))
    let e := nativePositionRetainedSubsetSlotsEquiv (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l))
    let f (K : S) := nativePositionContactAmplitude (m := 0)
      (K.trim (fun l => labels.directions _ (p l)) (by decide)) G K.colors 1
      (nativePositionUndividedTupleRow labels D g j L U p (e.symm K))
      (.inr nativePositionLocalQuarticColors)
    let F := ζ⁻¹ ^ 2 * ((r+1 : ℕ) : ℂ)⁻¹
    F * (∑ k, f (e k)) =
      (∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
        (.inr nativePositionLocalQuarticColors) U p K) +
      F * (∑ K : {K : S // ¬ 0 < K.pairs}, f K.val) ∧
    (0 < r → (∑ K : {K : S // ¬ 0 < K.pairs}, f K.val) = 0) := by
  classical
  intro T R G ζ S e f F
  constructor
  · rw [e.sum_comp f, ← Fintype.sum_subtype_add_sum_subtype (fun K : S => 0 < K.pairs) f,
      mul_add, Finset.mul_sum, tsum_fintype]
    congr 1
    apply Finset.sum_congr rfl
    intro K _
    rw [nativePositionConnectedQuarticContact_eq_undivided]
    dsimp only [F, f, ζ, G, R, T, e]
    ring
  · intro hr
    apply Finset.sum_eq_zero
    intro K _
    have hPair : K.val.pairs < r := (Nat.eq_zero_of_not_pos K.property).trans_lt hr
    let dirs := fun l => labels.directions _ (p l)
    have hRow : nativePositionUndividedTupleRow labels D g j L U p (e.symm K.val) = 0 := by
      change (e (e.symm K.val)).coefficient (nativePositionShellGeometryT D g j L) 0 dirs
        (Fin.elim0 : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val)
        (fun l => U _ (p l)) (fun _ => 1) 1 = 0
      rw [e.apply_symm_apply]
      exact K.val.coefficient_eq_zero_of_pairs_lt hPair _ _ _ _ _ _ _
    dsimp only [f]
    rw [hRow]
    have h := nativePositionQuarticContactT_smul (K.val.trim dirs (nativePositionSourceDegree_le 0))
        T R (inv_pos.mpr (pow_pos zero_lt_two _)) K.val.colors 1 0
        (0 : VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ)
    simp only [zero_smul, zero_mul] at h
    exact h

/-- In a single incoming word the full retained subset is the only term
without Wick pairs. -/
theorem nativePosition_noPairs_sum_oneVertex
    {f : Fin (0+1) → ℕ} (hf : ∀ l, Even (f l)) (hpos : ∀ l, 0 < f l)
    (β : ∀ l, Fin (f l) → Bool × Bool)
    (read : NativePositionRetainedSubset f β → ℂ) :
    (∑ K : {K : NativePositionRetainedSubset f β // ¬ 0 < K.pairs}, read K.val) =
      read (nativePositionFullRetainedSubset hf hpos β) := by
  classical
  let full : {K : NativePositionRetainedSubset f β // ¬ 0 < K.pairs} :=
    ⟨nativePositionFullRetainedSubset hf hpos β, by
      rw [nativePositionFullRetainedSubset_pairs]
      exact lt_irrefl 0⟩
  rw [Fintype.sum_eq_single full]
  intro K hK
  exfalso
  apply hK
  refine Subtype.ext (NativePositionRetainedSubset.eq_of_slots_eq (funext fun l => ?_))
  exact K.val.slots_eq_univ_of_pairs_eq_zero (Nat.eq_zero_of_not_pos K.property) l

end TiltedIsing.Impl.Reference.Packet7R1
