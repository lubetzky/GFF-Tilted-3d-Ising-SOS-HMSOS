-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneOneVertex
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import Mathlib.Tactic

/-! # The uncontracted coefficient on the plane -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem oneVertex_sum_historyRows {q t : ℕ} {f : Fin 1 → ℕ}
    (hq : q = 0) (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin 1) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (pin : Fin t ⊕ Fin 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (χ ψ : Fin q → Bool) (z : ℂ) :
    let occurrence (a : Fin t) : Fin (f 0) :=
      Fin.cast (congrArg f (Fin.eq_zero (pick (.inr (.inr a))).1)) (pick (.inr (.inr a))).2
    let output (y : (Fin (f 0) ⊕ Fin 0) → ℝ × ℝ) (k : Fin t ⊕ Fin 0) :=
      k.elim (fun a => y (.inl (occurrence a))) Fin.elim0
    (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H 0 χ ψ dirs
        Fin.elim0 pin U z) =
      (z * A.wickSign) • (U 0).map (referenceUV_reanchor pin ∘ output) := by
  classical
  subst q
  have hχ : χ = Fin.elim0 := funext fun x => x.elim0
  have hψ : ψ = Fin.elim0 := funext fun x => x.elim0
  subst χ
  subst ψ
  intro occurrence output
  simp only [nativePositionPlaneOneVertex_historyRow]
  rw [Finset.sum_const, Finset.card_univ, nativePositionOneVertex_emptyHistory_card, one_nsmul]
  congr 1
  let F := referenceUV_reanchor pin ∘ output
  have hF : Measurable F := by
    apply (referenceUV_reanchor_measurable pin).comp
    refine Measurable.of_eval fun k => ?_
    obtain k | k := k
    · exact measurable_pi_apply _
    · exact k.elim0
  rw [← nativePositionOneVertex_coefficientProduct_map_eval U]
  ext s hs
  rw [VectorMeasure.map_apply _ hF hs,
    VectorMeasure.map_apply _ (measurable_pi_apply (0 : Fin 1)) (hF hs)]
  have houtput (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
      (fun k : Fin t ⊕ Fin 0 => k.elim
        (fun a => let v := pick (.inr (.inr a)); y v.1 (.inl v.2)) Fin.elim0) =
        output (y 0) := by
    funext k
    obtain k | k := k
    · change y (pick (.inr (.inr k))).1 (.inl (pick (.inr (.inr k))).2) =
        y 0 (.inl (occurrence k))
      dsimp only [occurrence]
      generalize pick (.inr (.inr k)) = p
      obtain ⟨i, a⟩ := p
      obtain rfl := Fin.eq_zero i
      rfl
    · exact k.elim0
  have hL : Measurable (fun y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ =>
      F (y 0)) := hF.comp (measurable_pi_apply _)
  have heq :
      (referenceUV_reanchor pin ∘
        (fun y k => k.elim (fun a => let v := pick (.inr (.inr a)); y v.1 (.inl v.2)) Fin.elim0)) =
      (fun y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ => F (y 0)) :=
    funext fun y => congrArg (referenceUV_reanchor pin) (houtput y)
  rw [heq, VectorMeasure.map_apply _ hL hs]
  rfl

/-- The one-vertex uncontracted coefficient is a signed, pinned
reindexing of the single incoming measure. -/
theorem NativePositionRetainedSubset.coefficient_plane_oneVertex_of_pairs_eq_zero
    {f : Fin 1 → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let occurrence (a : Fin K.degree) : Fin (f 0) :=
      Fin.cast (congrArg f (Fin.eq_zero (K.pick (.inr (.inr a))).1)) (K.pick (.inr (.inr a))).2
    let output (y : (Fin (f 0) ⊕ Fin 0) → ℝ × ℝ) (k : Fin K.degree ⊕ Fin 0) :=
      k.elim (fun a => y (.inl (occurrence a))) Fin.elim0
    K.coefficient (nativePositionShellGeometryP D g j) 0 dirs Fin.elim0 U (fun _ => 1) 1 =
      K.occurrences.wickSign •
        (U 0).map (referenceUV_reanchor (.inl ⟨0, K.degree_pos⟩) ∘ output) := by
  intro occurrence output
  unfold NativePositionRetainedSubset.coefficient
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, mul_one, one_pow,
    Finset.prod_const_one] using
    oneVertex_sum_historyRows hK D g j K.occurrences K.pick dirs (.inl ⟨0, K.degree_pos⟩) U _ _ 1

/-- The zero-pair Wick sign is the sign of the exterior order relative
to the sole incoming word. This compares occurrence indices even when
their physical labels or positions coincide. -/
theorem NativePositionRetainedSubset.wickSign_plane_oneVertex_of_pairs_eq_zero
    {f : Fin 1 → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset (r := 0) f β) (hK : K.pairs = 0)
    (hd : K.degree = f 0) :
    ∃ π : Equiv.Perm (Fin K.degree), K.occurrences.wickSign = (π.sign : ℂ) ∧
      ∀ a, Fin.cast (congrArg f (Fin.eq_zero (K.pick (.inr (.inr a))).1))
        (K.pick (.inr (.inr a))).2 = Fin.cast hd (π a) := by
  classical
  let htotal : K.pairs + K.pairs + K.degree = K.degree := by simp [hK]
  let toWick := finCongr htotal.symm
  let oneVertex : Fin K.degree ≃ (Σ i, Fin (f i)) :=
    { toFun := fun a => ⟨0, Fin.cast hd a⟩
      invFun := fun x => Fin.cast (hd.trans (congrArg f (Fin.eq_zero x.1)).symm).symm x.2
      left_inv := fun a => by simp
      right_inv := by
        rintro ⟨i, a⟩
        obtain rfl := Fin.eq_zero i
        simp }
  let e : Fin (K.pairs + K.pairs + K.degree) ≃
      Fin (Fintype.card (JetKernelOneStepInputSlots f)) :=
    firstTreeBalancedRoleEnum K.role K.balanced
  let input := jetKernelOneStepInputEnum f
  let π := (((toWick.trans e).trans input.symm).trans oneVertex.symm)
  refine ⟨π, ?_, ?_⟩
  · let A := K.occurrences
    let W := gaussianOccurrencePermutation _ A.partition
    have hw : List.ofFn W = List.ofFn (fun a : Fin (f 0) => e.symm (input ⟨0, a⟩)) := by
      rw [gaussianOccurrencePermutation_ofFn,
        show (Finset.univ : Finset (Fin 1)).sort (· ≤ ·) = [0] by rw [Fin.sort_univ]; rfl]
      simp only [A, NativePositionRetainedSubset.occurrences, firstTreeOccurrenceRelabel,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.map_ofFn] <;> rfl
    have heqFun : (W : Fin _ → Fin _) = (toWick.permCongr π.symm : Fin _ → Fin _) := by
      apply List.ofFn_injective
      rw [hw, List.ofFn_congr (htotal.trans hd).symm
        (fun a : Fin (f 0) => e.symm (input ⟨0, a⟩))]
      apply congrArg List.ofFn
      funext a
      change e.symm (input ⟨0, Fin.cast (htotal.trans hd) a⟩) =
        toWick (toWick.symm (e.symm (input ⟨0, Fin.cast hd (toWick.symm a)⟩)))
      have ha : Fin.cast (htotal.trans hd) a = Fin.cast hd (toWick.symm a) :=
        Fin.ext rfl
      exact (congrArg (fun x => e.symm (input ⟨0, x⟩)) ha).trans
        (toWick.apply_symm_apply (e.symm (input ⟨0, Fin.cast hd (toWick.symm a)⟩))).symm
    have heq : W = toWick.permCongr π.symm := Equiv.ext (congrFun heqFun)
    change (W.sign : ℂ) * TiltedIsing.Impl.Grassmann.pairNormalization K.pairs = _
    rw [heq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm, hK]
    simp [TiltedIsing.Impl.Grassmann.pairNormalization]
  · intro a
    have hslot : K.pick (.inr (.inr a)) = oneVertex (π a) := by
      rw [show oneVertex (π a) = input.symm (e (toWick a)) by
        change oneVertex (oneVertex.symm (input.symm (e (toWick a)))) = _
        exact oneVertex.apply_symm_apply _]
      unfold NativePositionRetainedSubset.pick centeredProjectedWickSlot
      change input.symm (e (Fin.natAdd (K.pairs + K.pairs) a)) = _
      apply congrArg (fun l => input.symm (e l))
      apply Fin.ext
      change (K.pairs + K.pairs) + a.val = a.val
      simp [hK]
    rw [hslot]
    simp [oneVertex]

end TiltedIsing.Impl.Reference.Packet7R1
