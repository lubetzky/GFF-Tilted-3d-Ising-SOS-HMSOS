-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticSeriesSplit
import Mathlib.Tactic

/-! # Signed comparison of the undivided and carried quartic contacts -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The contracted terms agree exactly. The discrepancy of the two
quartic series consists of the signed, single-vertex discrepancies.
The summability of the carried terms follows from the undivided
series and the summable discrepancies. -/
theorem nativePositionQuarticTaylor_sub_of_singleVertex
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) :
    let R := ((2 : ℝ)^j)⁻¹
    let G := nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L) R
      (inv_pos.mpr (pow_pos zero_lt_two _))
    let ζ := nativeDivisor D g (j+1)
    let S {r} (p : NativePositionShellTuple I 0 r) :=
      NativePositionRetainedSubset (fun l => labels.degree _ (p l)) (fun l => labels.colors _ (p l))
    let e {r} (p : NativePositionShellTuple I 0 r) :=
      nativePositionRetainedSubsetSlotsEquiv (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l))
    let f {r} (p : NativePositionShellTuple I 0 r) (K : S p) :=
      nativePositionContactAmplitude (m := 0)
        (K.trim (fun l => labels.directions _ (p l)) (by decide)) G K.colors 1
        (nativePositionUndividedTupleRow labels D g j L U p ((e p).symm K))
        (.inr nativePositionLocalQuarticColors)
    let a (p : NativePositionShellTuple I 0 0) :=
      f p (nativePositionFullRetainedSubset (fun l => labels.even _ (p l))
        (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l)))
    let b (i : I 0) := nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      G (labels.colors 0 i) 1 (U 0 i) (.inr nativePositionLocalQuarticColors)
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      ((x.1+1 : ℕ) : ℂ)⁻¹ * f x.2.1 x.2.2) →
    Summable (fun p => a p - b (p 0)) →
    ζ⁻¹ ^ 2 * nativePositionUndividedQuarticContacts labels D g j L U -
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        G (nativeDivisor D g j) ζ U 0 (.inr nativePositionLocalQuarticColors) =
      ζ⁻¹ ^ 2 * ∑' p, (a p - b (p 0)) := by
  classical
  intro R G ζ S e f a b hf hDiff
  let full (p : NativePositionShellTuple I 0 0) : S p :=
    nativePositionFullRetainedSubset (fun l => labels.even _ (p l))
      (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l))
  have ha : Summable a := by
    have hi : Function.Injective (fun p : NativePositionShellTuple I 0 0 =>
        (⟨p, full p⟩ : Σ p : NativePositionShellTuple I 0 0, S p)) :=
      fun _ _ h => congrArg Sigma.fst h
    simpa only [Function.comp_def, Nat.zero_add, Nat.cast_one, inv_one, one_mul, a, full] using
      (hf.sigma_factor 0).comp_injective hi
  have hb : Summable (fun p : NativePositionShellTuple I 0 0 => b (p 0)) :=
    (ha.sub hDiff).congr (fun p => sub_sub_cancel _ _)
  let ev : NativePositionShellTuple I 0 0 ≃ I 0 :=
    (nativePositionRootedTupleEquiv (I := I) 0 0).symm.trans (Equiv.prodUnique _ _)
  have hEval (p : NativePositionShellTuple I 0 0) : ev p = p 0 := rfl
  have hSum : (∑' p : NativePositionShellTuple I 0 0, b (p 0)) = ∑' i, b i := by
    simpa only [hEval] using ev.tsum_eq b
  have hWick := nativePositionUndividedQuarticContacts_split_of_summable labels D g j L U hf
  rw [hWick, ha.tsum_sub hb, hSum]
  have hCarry (i : I 0) :
      nativePositionContactAmplitude (nativePositionCarryTrim labels i) G
        (labels.colors 0 i) ζ (U 0 i) (.inr nativePositionLocalQuarticColors) =
        ζ⁻¹ ^ 2 * b i := by
    by_cases h : labels.degree 0 i = 4
    · simp [nativePositionContactAmplitude, b, h]
    · have hn : labels.degree 0 i ≠ nativePositionLocalWordLabels.degree 0
          (.inr nativePositionLocalQuarticColors) := h
      simp only [nativePositionContactAmplitude, b, dite_eq_right hn, mul_zero]
  have hContact :
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        G (nativeDivisor D g j) ζ U 0 (.inr nativePositionLocalQuarticColors) =
        ζ⁻¹ ^ 2 * (∑' i, b i) +
          ∑' r, ∑' p : NativePositionShellTuple I 0 r,
            ∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
              (.inr nativePositionLocalQuarticColors) U p K := by
    unfold nativePositionShellTaylorContacts
    simp only [ite_true, one_pow, one_smul]
    rw [← tsum_mul_left, tsum_congr hCarry]
    rfl
  rw [hContact]
  change _ + ζ⁻¹ ^ 2 * (∑' p, a p) - _ = _
  ring

end TiltedIsing.Impl.Reference.Packet7R1
