-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryPretrimRows
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- Separate the carry, the one-vertex contractions and the positive
ordinary orders before pricing the pretrim coefficients. -/
theorem wardOrdinaryPretrimLabel_tsum
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (p : WardOrdinaryPretrimLabel labels → ℝ≥0∞) :
    (∑' l, p l) =
      (∑' i : I 0, p (.inl i)) +
      ((∑' h : I 0, ∑' K, p (.inr ⟨0, nativePositionRootedTuple h Fin.elim0, K⟩)) +
        ∑' n : ℕ, ∑' h : I 0, ∑' v : Fin (n+1) → I 0,
          ∑' K, p (.inr ⟨n+1,nativePositionRootedTuple h v,K⟩)) := by
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [ENNReal.tsum_sigma']
  let q (n : ℕ) := ∑' v : NativePositionShellTuple I 0 n, ∑' K, p (.inr ⟨n,v,K⟩)
  change _ + (∑' n, q n) = _
  have hQ (n : ℕ) : q n = ∑' h : I 0, ∑' v : Fin n → I 0,
      ∑' K, p (.inr ⟨n,nativePositionRootedTuple h v,K⟩) := by
    let e := nativePositionRootedTupleEquiv (I := I) 0 n
    let f (v : NativePositionShellTuple I 0 n) := ∑' K, p (.inr ⟨n,v,K⟩)
    exact (e.tsum_eq f).symm.trans (ENNReal.tsum_prod' (f := f ∘ e))
  rw [tsum_eq_zero_add' (f := q) ENNReal.summable]
  simp only [hQ]
  have h0 (h : I 0) :
      (∑' v : Fin 0 → I 0, ∑' K, p (.inr ⟨0,nativePositionRootedTuple h v,K⟩)) =
        ∑' K, p (.inr ⟨0,nativePositionRootedTuple h Fin.elim0,K⟩) := by
    letI : Unique (Fin 0 → I 0) := ⟨⟨Fin.elim0⟩, fun v => funext fun i => Fin.elim0 i⟩
    exact tsum_eq_single Fin.elim0 (fun v hv => (hv (funext fun i => Fin.elim0 i)).elim)
  simp only [h0]

/-- Forgetting the proper-contraction test only increases an
absolute positive-order pretrim sum. -/
theorem wardOrdinaryPretrim_positiveOrderSum_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (P : ∀ {r}, (p : NativePositionShellTuple I 0 r) →
      NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i)) → ℝ≥0∞) :
    (∑' n : ℕ, ∑' h : I 0, ∑' v : Fin (n+1) → I 0,
      ∑' K : {K // 0 < NativePositionRetainedSubset.pairs K},
        P (nativePositionRootedTuple h v) K.val) ≤
      ∑' n : ℕ, ∑' h : I 0, ∑' v : Fin (n+1) → I 0, ∑' K,
        P (nativePositionRootedTuple h v) K :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ =>
    ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _

private theorem ordinarySingleton_terms_eq
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (sector : Fin 1 → Fin 2) (hsector : sector = fun _ => 0)
    (p : ∀ i, I (sector i)) (keep : Fin 0 → Σ i, Fin (sector i).val)
    (C : ∀ (f : ℕ) (dirs : Fin f → List (Fin 2)),
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ → ℝ≥0∞)
    (G H : NativePositionShellGeometry) (U V : NativePositionWords labels) :
    let KType := {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i)) // 0 < K.pairs}
    let oneLabel : I 0 := cast (congrArg (fun s => I (s 0)) hsector) (p 0)
    (∑' K : KType, C K.val.degree (K.val.directions (fun i => labels.directions _ (p i)))
      (K.val.coefficient G 0 (fun i => labels.directions _ (p i)) keep
        (fun i => U _ (p i)) (fun _ => 1) 1)
      (K.val.coefficient H 0 (fun i => labels.directions _ (p i)) keep
        (fun i => V _ (p i)) (fun _ => 1) 1)) =
    ∑' K : NativePositionProperUnarySubset (labels.colors 0 oneLabel),
      C K.val.degree (K.val.directions (fun _ => labels.directions 0 oneLabel))
        (K.val.coefficient G 0 (fun _ => labels.directions 0 oneLabel) (fun v => ⟨0,v⟩)
          (fun _ => U 0 oneLabel) (fun _ => 1) 1)
        (K.val.coefficient H 0 (fun _ => labels.directions 0 oneLabel) (fun v => ⟨0,v⟩)
          (fun _ => V 0 oneLabel) (fun _ => 1) 1) := by
  subst sector
  dsimp only
  have hKeep : keep = (fun v => ⟨0,v⟩) := Subsingleton.elim _ _
  subst keep
  conv_lhs => rw [show p = (fun _ => p 0) from funext fun i => by rw [Fin.eq_zero i]]
  rfl

/-- The proper Wick terms at order zero are precisely the unary
subsets of the sole incoming ordinary word. -/
theorem wardOrdinaryPretrim_unarySum_eq
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (C : ∀ (f : ℕ) (dirs : Fin f → List (Fin 2)),
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ → ℝ≥0∞)
    (G H : NativePositionShellGeometry) (U V : NativePositionWords labels) (l : I 0) :
    let p := nativePositionRootedTuple l (Fin.elim0 : Fin 0 → I 0)
    (∑' K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i)) // 0 < K.pairs},
      C K.val.degree (K.val.directions (fun i => labels.directions _ (p i)))
        (nativePositionOrdinaryTupleRows labels G U p K.val)
        (nativePositionOrdinaryTupleRows labels H V p K.val)) =
    ∑' K : NativePositionProperUnarySubset (labels.colors 0 l),
      C K.val.degree (K.val.directions (fun _ => labels.directions 0 l))
        (K.val.coefficient G 0 (fun _ => labels.directions 0 l) (fun v => ⟨0,v⟩)
          (fun _ => U 0 l) (fun _ => 1) 1)
        (K.val.coefficient H 0 (fun _ => labels.directions 0 l) (fun v => ⟨0,v⟩)
          (fun _ => V 0 l) (fun _ => 1) 1) := by
  intro p
  have hS : nativePositionTupleSector (r := 0) 0 = fun _ => 0 :=
    funext nativePositionTupleSector_zero
  have h := ordinarySingleton_terms_eq labels _ hS p
    (nativePositionTupleSource (m := 0) (r := 0)) C G H U V
  have hp : cast (congrArg (fun s => I (s 0)) hS) (p 0) = l := by
    have hEq : congrArg (fun s => I (s 0)) hS = (rfl : I 0 = I 0) := Subsingleton.elim _ _
    rw [hEq]
    rfl
  let F (l : I 0) := ∑' K : NativePositionProperUnarySubset (labels.colors 0 l),
    C K.val.degree (K.val.directions (fun _ => labels.directions 0 l))
      (K.val.coefficient G 0 (fun _ => labels.directions 0 l) (fun v => ⟨0,v⟩)
        (fun _ => U 0 l) (fun _ => 1) 1)
      (K.val.coefficient H 0 (fun _ => labels.directions 0 l) (fun v => ⟨0,v⟩)
        (fun _ => V 0 l) (fun _ => 1) 1)
  have h' := h.trans (congrArg F hp)
  simpa only [nativePositionOrdinaryTupleRows, Nat.zero_add, Nat.cast_one, inv_one, F] using h'

end TiltedIsing.Impl.RG.Weak51.WardMerger
