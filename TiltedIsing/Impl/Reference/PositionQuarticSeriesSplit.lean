-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticTupleSplit
import Mathlib.Tactic

/-! # Grouping the normalized quartic series by Wick contractions -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem tsum_partition_by_order {I : ℕ → Type*} {S : ∀ r, I r → Type*}
    (A : (Σ r, Σ p, S r p) → ℂ) (W C : ∀ r, I r → ℂ)
    (hA : Summable A)
    (hC : ∀ r, Summable (C r))
    (hCpos : ∀ r, 0 < r → ∀ p, C r p = 0)
    (hSplit : ∀ r p, (∑' k, A ⟨r, p, k⟩) = W r p + C r p) :
    (∑' x, A x) = (∑' r, ∑' p, W r p) + ∑' p, C 0 p := by
  let total (r : ℕ) (p : I r) := ∑' k : S r p, A ⟨r, p, k⟩
  have hOrders (r : ℕ) : (∑' y : Σ p, S r p, A ⟨r, y⟩) = ∑' p, total r p :=
    (hA.sigma_factor r).tsum_sigma' (fun p => (hA.sigma_factor r).sigma_factor p)
  have hTotal : ∀ r, Summable (total r) := fun r => (hA.sigma_factor r).sigma
  have hWhole : Summable (fun r => ∑' p, total r p) := hA.sigma.congr hOrders
  have hW (r : ℕ) : Summable (W r) := by
    refine ((hTotal r).sub (hC r)).congr fun p => ?_
    rw [show total r p = W r p + C r p from hSplit r p, add_sub_cancel_right]
  have hTerms (r : ℕ) : (∑' p, total r p) = (∑' p, W r p) + (∑' p, C r p) := by
    rw [← (hW r).tsum_add (hC r)]
    exact tsum_congr (hSplit r)
  have hCS : Summable (fun r => ∑' p, C r p) := by
    exact (summable_nat_add_iff 1).mp (summable_zero.congr (fun n => by
      simp only [hCpos (n+1) (Nat.succ_pos n), tsum_zero]))
  have hWS : Summable (fun r => ∑' p, W r p) := by
    refine (hWhole.sub hCS).congr fun r => ?_
    rw [hTerms, add_sub_cancel_right]
  calc
    (∑' x, A x) = ∑' r, ∑' p, total r p :=
      (hA.tsum_sigma' (fun r => hA.sigma_factor r)).trans (tsum_congr hOrders)
    _ = (∑' r, ∑' p, W r p) + (∑' r, ∑' p, C r p) :=
      (tsum_congr hTerms).trans (hWS.tsum_add hCS)
    _ = _ := by
      rw [tsum_eq_zero_add' (f := fun r => ∑' p, C r p) ((summable_nat_add_iff 1).mpr hCS)]
      simp only [hCpos _ (Nat.succ_pos _), tsum_zero, add_zero]

/-- Absolute summability permits the finite-tuple split to be summed in
the native quartic series. The no-pair correction takes only the
single-vertex term. -/
theorem nativePositionUndividedQuarticContacts_split_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) :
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
        (.inr nativePositionLocalQuarticColors)
    let w (r : ℕ) : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      w x.1 * f x.2.1 x.2.2) →
    ζ⁻¹ ^ 2 * nativePositionUndividedQuarticContacts labels D g j L U =
      (∑' r, ∑' p : NativePositionShellTuple I 0 r,
        ∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
          (.inr nativePositionLocalQuarticColors) U p K) +
      ζ⁻¹ ^ 2 * ∑' p : NativePositionShellTuple I 0 0,
        f p (nativePositionFullRetainedSubset (fun l => labels.even _ (p l))
          (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l))) := by
  classical
  intro G ζ S e f w hs
  let A (x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p) := ζ⁻¹ ^ 2 * (w x.1 * f x.2.1 x.2.2)
  let W (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    ∑' K, nativePositionConnectedContactRowT (m := 0) labels D g j L
      (.inr nativePositionLocalQuarticColors) U p K
  let C (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    (ζ⁻¹ ^ 2 * w r) * ∑ K : {K : S p // ¬ 0 < K.pairs}, f p K.val
  have hA : Summable A := hs.mul_left _
  have hSplit (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (∑' K : S p, A ⟨r, p, K⟩) = W r p + C r p := by
    have h := (nativePositionQuarticTuple_split labels D g j L U p).1
    change (ζ⁻¹ ^ 2 * w r) * (∑ k, f p (e p k)) = W r p + C r p at h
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
    rw [(nativePositionQuarticTuple_split labels D g j L U p).2 hr, mul_zero]
  have hGrouped : ζ⁻¹ ^ 2 * nativePositionUndividedQuarticContacts labels D g j L U =
      ∑' x, A x := by
    unfold nativePositionUndividedQuarticContacts
    rw [← tsum_mul_left]
    let E := Equiv.sigmaCongrRight fun r : ℕ =>
      Equiv.sigmaCongrRight fun p : NativePositionShellTuple I 0 r => e p
    exact E.tsum_eq A
  rw [hGrouped, tsum_partition_by_order A W C hA hC hCpos hSplit]
  congr 1
  simp only [C, w, Nat.zero_add,
    Nat.cast_one, inv_one, mul_one, tsum_mul_left]
  apply congrArg (fun z : ℂ => ζ⁻¹ ^ 2 * z)
  apply tsum_congr
  intro p
  exact nativePosition_noPairs_sum_oneVertex (fun l => labels.even _ (p l))
    (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l)) (f p)

end TiltedIsing.Impl.Reference.Packet7R1
