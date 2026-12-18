-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticWickContact
import all TiltedIsing.Impl.Reference.PositionQuarticSeriesSplit
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import Mathlib.Tactic

/-! # Signed separation of the carried and contracted quadratic contacts -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The signed quadratic Taylor series before applying the outgoing divisor.
This is the same untrimmed tuple series as in the ordinary quadratic
mesh expansion. -/
@[expose] noncomputable def nativePositionUndividedQuadraticContacts
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) (β : Fin 2 → Bool × Bool)
    (slope : Option (Fin 2 × Fin 2)) : ℂ :=
  let T := packet7InitialRadius D / 2 * L
  let R := ((2 : ℝ)^j)⁻¹
  ∑' x : (Σ r, Σ p : NativePositionShellTuple I 0 r,
      {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}),
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (x.2.1 l))
      (fun l => labels.colors _ (x.2.1 l)) x.2.2
    ((x.1+1 : ℕ) : ℂ)⁻¹ * nativePositionContactAmplitude (m := 0)
      (K.trim (fun l => labels.directions _ (x.2.1 l)) (by decide))
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))) K.colors 1
      (nativePositionUndividedTupleRow labels D g j L U x.2.1 x.2.2)
      (.inl (β, slope))

/-- In each tuple the untrimmed quadratic contact sum at the outgoing
normalization splits into the actual Wick contact sum and the
no-contraction sum. At positive logarithm order the latter vanishes. -/
theorem nativePositionQuadraticTuple_split
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r) :
    ∀ (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)),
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
      (.inl (β, slope))
    let F := ζ⁻¹ * ((r+1 : ℕ) : ℂ)⁻¹
    F * (∑ k, f (e k)) =
      (∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
        (.inl (β, slope)) U p K) +
      F * (∑ K : {K : S // ¬ 0 < K.pairs}, f K.val) ∧
    (0 < r → (∑ K : {K : S // ¬ 0 < K.pairs}, f K.val) = 0) := by
  classical
  intro β slope T R G ζ S e f F
  constructor
  · rw [e.sum_comp f, ← Fintype.sum_subtype_add_sum_subtype (fun K : S => 0 < K.pairs) f,
      mul_add, Finset.mul_sum, tsum_fintype]
    congr 1
    apply Finset.sum_congr rfl
    intro K _
    rw [nativePositionConnectedQuadraticContact_eq_undivided]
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
    have h := nativePositionQuadraticContactAmplitudeT_smul
      (K.val.trim dirs (nativePositionSourceDegree_le 0)) T R
      (inv_pos.mpr (pow_pos zero_lt_two _)) K.val.colors 1 0
      (0 : VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ) β slope
    simp only [zero_smul, Complex.ofReal_zero, zero_mul] at h
    exact h

/-- Absolute summability permits the finite-tuple split to be summed in
the native quadratic series. The no-pair correction takes only the
single-vertex term. -/
theorem nativePositionUndividedQuadraticContacts_split_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) :
    ∀ (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)),
    let G := nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L)
      ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _))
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
        (.inl (β, slope))
    let w (r : ℕ) : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      w x.1 * f x.2.1 x.2.2) →
    ζ⁻¹ * nativePositionUndividedQuadraticContacts labels D g j L U β slope =
      (∑' r, ∑' p : NativePositionShellTuple I 0 r,
        ∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
          (.inl (β, slope)) U p K) +
      ζ⁻¹ * ∑' p : NativePositionShellTuple I 0 0,
        f p (nativePositionFullRetainedSubset (fun l => labels.even _ (p l))
          (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l))) := by
  classical
  intro β slope G ζ S e f w hs
  let A (x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p) := ζ⁻¹ * (w x.1 * f x.2.1 x.2.2)
  let W (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    ∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
      (.inl (β, slope)) U p K
  let C (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    (ζ⁻¹ * w r) * ∑ K : {K : S p // ¬ 0 < K.pairs}, f p K.val
  have hA : Summable A := hs.mul_left _
  have hSplit (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (∑' K : S p, A ⟨r, p, K⟩) = W r p + C r p := by
    have h := (nativePositionQuadraticTuple_split labels D g j L U p β slope).1
    change (ζ⁻¹ * w r) * (∑ k, f p (e p k)) = W r p + C r p at h
    rw [(e p).sum_comp (f p)] at h
    rw [← h]
    simp only [A, tsum_fintype, ← mul_assoc, ← Finset.mul_sum]
    rfl
  have hC (r : ℕ) : Summable (C r) := by
    let inject (x : Σ p : NativePositionShellTuple I 0 r, {K : S p // ¬ 0 < K.pairs}) :
        Σ p : NativePositionShellTuple I 0 r, S p := ⟨x.1, x.2.val⟩
    have hi : Function.Injective inject := by
      intro x y h
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
      cases x with
      | mk p a =>
        cases y with
        | mk q b =>
          dsimp [inject] at h₁ h₂
          subst q
          exact congrArg (Sigma.mk p) (Subtype.ext (eq_of_heq h₂))
    have h := ((hA.sigma_factor r).comp_injective hi).sigma
    refine h.congr fun p => ?_
    change (∑' K : {K : S p // ¬ 0 < K.pairs}, A ⟨r, p, K.val⟩) = C r p
    simp only [A, C, tsum_fintype, ← mul_assoc, Finset.mul_sum]
  have hCpos (r : ℕ) (hr : 0 < r) : ∀ p, C r p = 0 := by
    intro p
    dsimp only [C]
    rw [(nativePositionQuadraticTuple_split labels D g j L U p β slope).2 hr, mul_zero]
  have hGrouped : ζ⁻¹ * nativePositionUndividedQuadraticContacts labels D g j L U β slope =
      ∑' x, A x := by
    unfold nativePositionUndividedQuadraticContacts
    rw [← tsum_mul_left]
    let E := Equiv.sigmaCongrRight fun r : ℕ =>
      Equiv.sigmaCongrRight fun p : NativePositionShellTuple I 0 r => e p
    exact E.tsum_eq A
  rw [hGrouped, tsum_partition_by_order A W C hA hC hCpos hSplit]
  congr 1
  simp only [C, w, Nat.zero_add,
    Nat.cast_one, inv_one, mul_one, tsum_mul_left]
  apply congrArg (fun z : ℂ => ζ⁻¹ * z)
  apply tsum_congr
  intro p
  exact nativePosition_noPairs_sum_oneVertex (fun l => labels.even _ (p l))
    (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l)) (f p)

/-- The contracted terms agree exactly. The discrepancy of the two
quadratic series consists of the signed, single-vertex discrepancies.
The summability of the carried terms follows from the undivided
series and the summable discrepancies. -/
theorem nativePositionQuadraticTaylor_sub_of_singleVertex
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) :
    ∀ (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)),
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
        (.inl (β, slope))
    let a (p : NativePositionShellTuple I 0 0) :=
      f p (nativePositionFullRetainedSubset (fun l => labels.even _ (p l))
        (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l)))
    let b (i : I 0) := nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      G (labels.colors 0 i) 1 (U 0 i) (.inl (β, slope))
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      ((x.1+1 : ℕ) : ℂ)⁻¹ * f x.2.1 x.2.2) →
    Summable (fun p => a p - b (p 0)) →
    ζ⁻¹ * nativePositionUndividedQuadraticContacts labels D g j L U β slope -
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        G (nativeDivisor D g j) ζ U 0 (.inl (β, slope)) =
      ζ⁻¹ * ∑' p, (a p - b (p 0)) := by
  classical
  intro β slope R G ζ S e f a b hf hDiff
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
  have hWick := nativePositionUndividedQuadraticContacts_split_of_summable labels D g j L U β slope hf
  rw [hWick, ha.tsum_sub hb, hSum]
  have hCarry (i : I 0) :
      nativePositionContactAmplitude (nativePositionCarryTrim labels i) G
        (labels.colors 0 i) ζ (U 0 i) (.inl (β, slope)) =
        ζ⁻¹ * b i := by
    have h := nativePositionContactAmplitude_eq_rescale (m := 0) (nativePositionCarryTrim labels i)
      G (labels.colors 0 i) ζ (U 0 i) (.inl (β, slope))
    simpa only [b, show nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) = 2 from rfl,
      Nat.reduceDiv, pow_one] using h
  have hContact :
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        G (nativeDivisor D g j) ζ U 0 (.inl (β, slope)) =
        ζ⁻¹ * (∑' i, b i) +
          ∑' r, ∑' p : NativePositionShellTuple I 0 r,
            ∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
              (.inl (β, slope)) U p K := by
    unfold nativePositionShellTaylorContacts
    simp only [ite_true, one_pow, one_smul]
    rw [← tsum_mul_left, tsum_congr hCarry]
    rfl
  rw [hContact]
  change _ + ζ⁻¹ * (∑' p, a p) - _ = _
  ring

end TiltedIsing.Impl.Reference.Packet7R1
