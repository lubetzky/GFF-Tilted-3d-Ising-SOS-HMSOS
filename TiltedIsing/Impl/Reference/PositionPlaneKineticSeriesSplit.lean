-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneKineticSplit
import all TiltedIsing.Impl.Reference.PositionQuarticSeriesSplit
import TiltedIsing.Impl.Reference.PositionQuarticTupleSplit
import Mathlib.Tactic

/-! # Separate the one-vertex term of the signed plane kinetic series -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem tsum_sigmaAssoc_eq {ι : Type*} {J : ι → Type*}
    {K : ∀ i, J i → Type*} (A : (Σ i, Σ j, K i j) → ℂ) (hs : Summable A) :
    (∑' x, A x) = ∑' y : Σ i, J i, ∑' k : K y.1 y.2, A ⟨y.1, y.2, k⟩ := by
  let E := Equiv.sigmaAssoc K
  let B := A ∘ E
  have hB : Summable B := E.summable_iff.mpr hs
  exact (E.tsum_eq A).symm.trans (hB.tsum_sigma' (fun y => hB.sigma_factor y))

/-- Under absolute summability, the undivided plane slope splits into
one uncontracted incoming word and the genuinely contracted shell rows. -/
theorem nativePositionPlaneKineticSeries_split_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels) :
    let S {r} (p : NativePositionShellTuple I 0 r) :=
      NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))
    let e {r} (p : NativePositionShellTuple I 0 r) :=
      nativePositionRetainedSubsetSlotsEquiv (fun i => labels.even _ (p i))
        (fun i => labels.colors _ (p i))
    let read {r} (p : NativePositionShellTuple I 0 r) (K : S p) :=
      nativePositionUndividedRowKineticContactP labels D g j U p ((e p).symm K)
    let w (r : ℕ) : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      w x.1 * read x.2.1 x.2.2) →
    nativePositionKineticContactSeriesP labels D g j U =
      (∑' r, ∑' p : NativePositionShellTuple I 0 r,
        ∑' K : {K : S p // 0 < K.pairs},
          let dirs := fun i => labels.directions _ (p i)
          nativePositionContactAmplitude (m := 0)
            (K.val.trim dirs (nativePositionSourceDegree_le 0))
            nativePositionTrimGeometryP K.val.colors 1
            (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
              nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) (w r))
            (nativePositionKineticLabel true 1)) +
      ∑' p : NativePositionShellTuple I 0 0,
        read p (nativePositionFullRetainedSubset (fun i => labels.even _ (p i))
          (fun i => labels.positive _ (p i)) (fun i => labels.colors _ (p i))) := by
  classical
  intro S e read w hs
  let A (x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p) :=
    w x.1 * read x.2.1 x.2.2
  let W (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    ∑' K : {K : S p // 0 < K.pairs},
      let dirs := fun i => labels.directions _ (p i)
      nativePositionContactAmplitude (m := 0)
        (K.val.trim dirs (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP K.val.colors 1
        (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) (w r))
        (nativePositionKineticLabel true 1)
  let C (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    w r * ∑ K : {K : S p // ¬ 0 < K.pairs}, read p K.val
  have hGroup (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (∑' K : S p, A ⟨r, p, K⟩) =
        w r * ∑ k, nativePositionUndividedRowKineticContactP labels D g j U p k := by
    simp only [A, tsum_fintype, ← Finset.mul_sum]
    apply congrArg (fun v : ℂ => w r * v)
    simpa only [read, Equiv.symm_apply_apply] using
      (e p).symm.sum_comp (fun k => nativePositionUndividedRowKineticContactP labels D g j U p k)
  have hSplit (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (∑' K : S p, A ⟨r, p, K⟩) = W r p + C r p := by
    rw [hGroup]
    exact (nativePositionPlaneKineticTuple_split labels D g j U p).1
  have hC (r : ℕ) : Summable (C r) := by
    let embed (x : Σ p : NativePositionShellTuple I 0 r, {K : S p // ¬ 0 < K.pairs}) :
        Σ p : NativePositionShellTuple I 0 r, S p := ⟨x.1, x.2.val⟩
    have hEmbed : Function.Injective embed := by
      rintro ⟨p, x⟩ ⟨q, y⟩ eq
      obtain ⟨h, hxy⟩ := Sigma.mk.inj_iff.mp eq
      dsimp only [embed] at h hxy
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext (eq_of_heq hxy))
    refine ((hs.sigma_factor r).comp_injective hEmbed).sigma.congr fun p => ?_
    change (∑' K : {K : S p // ¬ 0 < K.pairs}, A ⟨r, p, K.val⟩) = C r p
    simp only [A, C, tsum_fintype, Finset.mul_sum]
  have hCpos (r : ℕ) (hr : 0 < r) (p : NativePositionShellTuple I 0 r) : C r p = 0 := by
    change w r * (∑ K : {K : S p // ¬ 0 < K.pairs}, read p K.val) = 0
    rw [(nativePositionPlaneKineticTuple_split labels D g j U p).2 hr, mul_zero]
  have hA :
      (∑' x, A x) = nativePositionKineticContactSeriesP labels D g j U := by
    rw [tsum_sigmaAssoc_eq A hs]
    exact tsum_congr (fun y => hGroup y.1 y.2)
  rw [← hA, tsum_partition_by_order A W C hs hC hCpos hSplit]
  congr 1
  apply tsum_congr
  intro p
  simp only [C, w, Nat.zero_add, Nat.cast_one, inv_one, one_mul]
  exact nativePosition_noPairs_sum_oneVertex (fun i => labels.even _ (p i))
    (fun i => labels.positive _ (p i)) (fun i => labels.colors _ (p i)) (read p)

end TiltedIsing.Impl.Reference.Packet7R1
