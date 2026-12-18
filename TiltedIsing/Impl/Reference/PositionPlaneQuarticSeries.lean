-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUndividedQuarticLimit
import TiltedIsing.Impl.Reference.PositionPlaneQuarticCarry
import all TiltedIsing.Impl.Reference.PositionPlaneKineticSeriesSplit
import TiltedIsing.Impl.Reference.PositionQuarticSeriesSplit
import TiltedIsing.Impl.Reference.PositionQuarticTupleSplit
import TiltedIsing.Impl.Reference.PositionQuarticSignReadout

/-! # The undivided signed quartic series and the shell contact -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The raw quartic series, summed over signed plane tuples with outgoing divisor one. -/
@[expose] noncomputable def nativePositionPlaneQuarticContactSeries
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels) : ℂ :=
  ∑' x : Σ r, NativePositionShellTuple I 0 r, ((x.1+1 : ℕ) : ℂ)⁻¹ *
    ∑ k, nativePositionUndividedRowQuarticContactP labels D g j U x.2 k

private theorem quarticContactAmplitudeP_smul
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (β : Fin f → Bool × Bool) (z : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β 1 (z • μ)
      (.inr nativePositionLocalQuarticColors) =
    z * nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β 1 μ
      (.inr nativePositionLocalQuarticColors) := by
  classical
  by_cases hf : f = 4
  · subst f
    simp only [nativePositionContactAmplitude_canonical_quartic, nativePositionTrimFirstContact,
      nativePositionTrimGeometryP, AddMonoidHom.id_apply, smul_apply, smul_eq_mul,
      inv_one, one_pow, one_mul]
    split_ifs <;> ring
  · have hn : f ≠ nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) := hf
    simp only [nativePositionContactAmplitude, dite_eq_right hn, mul_zero]

/-- The undivided quartic tuple sum consists of the signed shell's contracted
rows and the rows with no pair. At positive logarithm order the latter vanish. -/
theorem nativePositionPlaneQuarticTuple_split
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels)
    {r : ℕ} (p : NativePositionShellTuple I 0 r) :
    let β := fun i => labels.colors _ (p i)
    let dirs := fun i => labels.directions _ (p i)
    let hf := fun i => labels.even _ (p i)
    let S := NativePositionRetainedSubset _ β
    let e := nativePositionRetainedSubsetSlotsEquiv hf β
    let w : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    w * (∑ k, nativePositionUndividedRowQuarticContactP labels D g j U p k) =
      (∑' K : {K : S // 0 < K.pairs},
        nativePositionContactAmplitude (m := 0)
          (K.val.trim dirs (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.val.colors 1
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
            nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) w) lab) +
      w * (∑ K : {K : S // ¬ 0 < K.pairs},
        nativePositionUndividedRowQuarticContactP labels D g j U p (e.symm K.val)) ∧
    (0 < r → (∑ K : {K : S // ¬ 0 < K.pairs},
      nativePositionUndividedRowQuarticContactP labels D g j U p (e.symm K.val)) = 0) := by
  classical
  intro β dirs hf S e w lab
  let read (K : S) := nativePositionUndividedRowQuarticContactP labels D g j U p (e.symm K)
  have hRow (K : S) : read K =
      nativePositionContactAmplitude (m := 0)
        (K.trim dirs (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP K.colors 1
        (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) 1) lab := by
    have hKeep : nativePositionTupleSource (m := 0) (r := r) = Fin.elim0 :=
      funext fun x => x.elim0
    unfold read nativePositionUndividedRowQuarticContactP nativePositionUndividedTupleRowP
    change nativePositionContactAmplitude _ _ _ _ _ _ = _
    simp only [hKeep]
    have hK : nativePositionRetainedSubsetOfSlots hf β (e.symm K) = K :=
      e.apply_symm_apply K
    rw [hK]
  constructor
  · rw [show (∑ k, nativePositionUndividedRowQuarticContactP labels D g j U p k) =
        ∑ K, read K from by
          simpa only [read, Equiv.symm_apply_apply] using e.sum_comp read,
      ← Fintype.sum_subtype_add_sum_subtype (fun K : S => 0 < K.pairs) read,
      mul_add, Finset.mul_sum, tsum_fintype]
    congr 1
    apply Finset.sum_congr rfl
    intro K _
    let μ := K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
      nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) 1
    let tr := K.val.trim dirs (nativePositionSourceDegree_le 0)
    have hScaled :
        K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) w = w • μ := by
      simpa only [one_pow, Finset.prod_const_one, mul_one] using
        K.val.coefficient_eq_smul_unit (nativePositionShellGeometryP D g j) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) w
    rw [hRow, hScaled]
    change w * nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP
      K.val.colors 1 μ lab = nativePositionContactAmplitude (m := 0) tr
        nativePositionTrimGeometryP K.val.colors 1 (w • μ) lab
    exact (quarticContactAmplitudeP_smul tr K.val.colors w μ).symm
  · intro hr
    apply Finset.sum_eq_zero
    intro K _
    change read K.val = 0
    rw [hRow, K.val.coefficient_eq_zero_of_pairs_lt
      ((Nat.eq_zero_of_not_pos K.property).trans_lt hr)]
    simpa only [lab, zero_smul, zero_mul] using
      (quarticContactAmplitudeP_smul
        (K.val.trim dirs (nativePositionSourceDegree_le 0)) K.val.colors 0
        (0 : VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ))

/-- Under absolute summability, the undivided plane quartic splits into
one uncontracted incoming word and the genuinely contracted shell rows. -/
theorem nativePositionPlaneQuarticSeries_split_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels) :
    let S {r} (p : NativePositionShellTuple I 0 r) :=
      NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))
    let e {r} (p : NativePositionShellTuple I 0 r) :=
      nativePositionRetainedSubsetSlotsEquiv (fun i => labels.even _ (p i))
        (fun i => labels.colors _ (p i))
    let read {r} (p : NativePositionShellTuple I 0 r) (K : S p) :=
      nativePositionUndividedRowQuarticContactP labels D g j U p ((e p).symm K)
    let w (r : ℕ) : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      w x.1 * read x.2.1 x.2.2) →
    nativePositionPlaneQuarticContactSeries labels D g j U =
      (∑' r, ∑' p : NativePositionShellTuple I 0 r,
        ∑' K : {K : S p // 0 < K.pairs},
          let dirs := fun i => labels.directions _ (p i)
          nativePositionContactAmplitude (m := 0)
            (K.val.trim dirs (nativePositionSourceDegree_le 0))
            nativePositionTrimGeometryP K.val.colors 1
            (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
              nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) (w r))
            (.inr nativePositionLocalQuarticColors)) +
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
        (.inr nativePositionLocalQuarticColors)
  let C (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    w r * ∑ K : {K : S p // ¬ 0 < K.pairs}, read p K.val
  have hGroup (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (∑' K : S p, A ⟨r, p, K⟩) =
        w r * ∑ k, nativePositionUndividedRowQuarticContactP labels D g j U p k := by
    simp only [A, tsum_fintype, ← Finset.mul_sum]
    apply congrArg (fun v : ℂ => w r * v)
    simpa only [read, Equiv.symm_apply_apply] using
      (e p).symm.sum_comp (fun k => nativePositionUndividedRowQuarticContactP labels D g j U p k)
  have hSplit (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (∑' K : S p, A ⟨r, p, K⟩) = W r p + C r p := by
    rw [hGroup]
    exact (nativePositionPlaneQuarticTuple_split labels D g j U p).1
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
    rw [(nativePositionPlaneQuarticTuple_split labels D g j U p).2 hr, mul_zero]
  have hA :
      (∑' x, A x) = nativePositionPlaneQuarticContactSeries labels D g j U := by
    rw [tsum_sigmaAssoc_eq A hs]
    exact tsum_congr (fun y => hGroup y.1 y.2)
  rw [← hA, tsum_partition_by_order A W C hs hC hCpos hSplit]
  congr 1
  apply tsum_congr
  intro p
  simp only [C, w, Nat.zero_add, Nat.cast_one, inv_one, one_mul]
  exact nativePosition_noPairs_sum_oneVertex (fun i => labels.even _ (p i))
    (fun i => labels.positive _ (p i)) (fun i => labels.colors _ (p i)) (read p)

private theorem oneVertex_quartic_with_zero_source_slots
    {f src : Fin 1 → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (hsrc : src = fun _ => 0)
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (he : Even (f 0)) (hpos : 0 < f 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : VectorMeasure ((Fin (f 0) ⊕ Fin 0) → ℝ × ℝ) ℂ) (hu : HEq (U 0) u) :
    nativePositionContactAmplitude (m := 0) (K.trim dirs (by decide)) nativePositionTrimGeometryP
      K.colors 1 (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs Fin.elim0 U
        (fun _ => 1) 1) (.inr nativePositionLocalQuarticColors) =
    nativePositionContactAmplitude (m := 0)
      (nativePositionTrimOfPositive (dirs 0) he hpos (by decide)) nativePositionTrimGeometryP
      (β 0) 1 u (.inr nativePositionLocalQuarticColors) := by
  subst src
  obtain rfl := eq_of_heq hu
  exact K.quartic_plane_oneVertex_of_pairs_eq_zero hK D g j dirs he hpos U

private theorem ordinary_tuple_fullContact_eq
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
    (p : NativePositionShellTuple I 0 0)
    :
    let hf := fun i => labels.even _ (p i)
    let β := fun i => labels.colors _ (p i)
    let K := nativePositionFullRetainedSubset hf (fun i => labels.positive _ (p i)) β
    nativePositionUndividedRowQuarticContactP labels D g j U p
      ((nativePositionRetainedSubsetSlotsEquiv hf β).symm K) =
    nativePositionContactAmplitude (nativePositionCarryTrim labels (p 0))
      nativePositionTrimGeometryP (labels.colors 0 (p 0)) 1 (U 0 (p 0))
      (.inr nativePositionLocalQuarticColors) := by
  intro hf β K
  unfold nativePositionUndividedRowQuarticContactP nativePositionUndividedTupleRowP
  dsimp only
  have hK : nativePositionRetainedSubsetOfSlots hf β
      ((nativePositionRetainedSubsetSlotsEquiv hf β).symm K) = K :=
    (nativePositionRetainedSubsetSlotsEquiv hf β).apply_symm_apply K
  change nativePositionContactAmplitude _ _ _ _ _ _ = _
  rw [hK]
  let src (i : Fin 1) := (nativePositionTupleSector (r := 0) 0 i).val
  have hsrc : src = fun _ => 0 := by
    funext i
    exact congrArg Fin.val (nativePositionTupleSector_zero i)
  exact oneVertex_quartic_with_zero_source_slots hsrc K
    (nativePositionFullRetainedSubset_pairs hf _ β) D g j
    (fun i => labels.directions _ (p i)) (labels.even 0 (p 0)) (labels.positive 0 (p 0))
    (fun i => U _ (p i)) (U 0 (p 0)) HEq.rfl

/-- The absolutely summable undivided plane quartic series agrees with the
signed shell Taylor contact at divisor one. -/
theorem nativePositionPlaneQuarticSeries_eq_shellTaylorContacts_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
    :
    let S {r} (p : NativePositionShellTuple I 0 r) :=
      NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))
    let e {r} (p : NativePositionShellTuple I 0 r) :=
      nativePositionRetainedSubsetSlotsEquiv (fun i => labels.even _ (p i))
        (fun i => labels.colors _ (p i))
    let read {r} (p : NativePositionShellTuple I 0 r) (K : S p) :=
      nativePositionUndividedRowQuarticContactP labels D g j U p ((e p).symm K)
    Summable (fun x : Σ r, Σ p : NativePositionShellTuple I 0 r, S p =>
      ((x.1+1 : ℕ) : ℂ)⁻¹ * read x.2.1 x.2.2) →
    nativePositionPlaneQuarticContactSeries labels D g j U =
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) 1 U 0 (.inr nativePositionLocalQuarticColors) := by
  intro S e read hs
  rw [nativePositionPlaneQuarticSeries_split_of_summable labels D g j U hs]
  unfold nativePositionShellTaylorContacts
  simp only [ite_true, one_pow, one_smul, nativePositionTupleSector_zero]
  rw [add_comm]
  congr 1
  let C (l : I 0) := nativePositionContactAmplitude (nativePositionCarryTrim labels l)
    nativePositionTrimGeometryP (labels.colors 0 l) 1 (U 0 l) (.inr nativePositionLocalQuarticColors)
  have hC :
      (∑' p : NativePositionShellTuple I 0 0, C (p 0)) = ∑' l : I 0, C l := by
    let E := (nativePositionOrdinaryTupleEquiv I 0).trans (Equiv.funUnique (Fin 1) (I 0))
    exact E.tsum_eq C
  refine Eq.trans ?_ hC
  apply tsum_congr
  intro p
  exact ordinary_tuple_fullContact_eq labels D g j U p

end TiltedIsing.Impl.Reference.Packet7R1
