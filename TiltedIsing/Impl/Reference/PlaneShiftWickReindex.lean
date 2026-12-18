-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
public import TiltedIsing.Impl.Reference.PlaneMarkedTaylorContact
import Mathlib.Tactic

/-! # Signed reindexing of a marked plane Wick order at the shift boundary -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem markedPlaneContact_zero {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (β : Fin f → Bool × Bool)
    (lab : NativePositionLocalLabel 1) :
    nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 0 lab = 0 := by
  cases trim with
  | keep _ => simp [nativePositionContactAmplitude, NativePositionTrim.contactAmplitudes]
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic _ hm _ => omega
  | marked _ _ _ =>
    simp [nativePositionContactAmplitude, NativePositionTrim.contactAmplitudes,
      nativePositionTrimFirstContact, nativePositionTrimGeometryP]

/-- The signed marked Wick sum at one rooted order. It uses the same
subset and field factors as the plane Taylor contact. -/
@[expose] noncomputable def nativePositionPlaneMarkedWickOrder
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (V : NativePositionWords labels)
    (lab : NativePositionLocalLabel 1) (r : ℕ) (p : NativePositionShellTuple I 1 r) : ℂ :=
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k)) // 0 < K.pairs},
    let dirs := fun k => labels.directions _ (p k)
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1
      (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource
        (fun k => V _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1) lab

private theorem all_left_of_no_right {r : ℕ} {X Y : Fin (r+1) → Type*} (p : ∀ v, X v ⊕ Y v)
    (h : ¬ ∃ v y, p v = .inr y) :
    ∃ q : ∀ v, X v, (fun v => Sum.inl (q v)) = p := by
  have hLeft (v : Fin (r+1)) : ∃ x : X v, p v = .inl x := by
    cases hv : p v with
    | inl x => exact ⟨x, rfl⟩
    | inr y => exact (h ⟨v, y, hv⟩).elim
  choose q hq using hLeft
  exact ⟨q, funext fun v => (hq v).symm⟩

/-- The left zero extension keeps the signed sum of each marked Wick
order. Mixed tuples and tuples supported on the right have zero rows. -/
theorem nativePositionPlaneMarkedWickOrder_tsum_sumWords_left
    {I J : Fin 2 → Type*} (A : NativePositionWordLabels I) (B : NativePositionWordLabels J)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords A)
    (lab : NativePositionLocalLabel 1) (r : ℕ) :
    (∑' p : NativePositionShellTuple (fun m => I m ⊕ J m) 1 r,
      nativePositionPlaneMarkedWickOrder (nativePositionSumWordLabels A B) D g j
        (nativePositionSumWords U (0 : NativePositionWords B)) lab r p) =
    ∑' p : NativePositionShellTuple I 1 r, nativePositionPlaneMarkedWickOrder A D g j U lab r p := by
  classical
  let IX := NativePositionShellTuple I 1 r
  let JX := NativePositionShellTuple (fun m => I m ⊕ J m) 1 r
  let f (p : IX) : JX := fun v => .inl (p v)
  have hf : Function.Injective f := by
    intro p q hp
    exact funext fun v => Sum.inl_injective (congrFun hp v)
  let F := nativePositionPlaneMarkedWickOrder (nativePositionSumWordLabels A B) D g j
    (nativePositionSumWords U (0 : NativePositionWords B)) lab r
  have heq (p : IX) : F (f p) = nativePositionPlaneMarkedWickOrder A D g j U lab r p := rfl
  have hSupport : Function.support F ⊆ Set.range f := by
    intro p hp
    by_contra h
    have hRight : ∃ v y, p v = .inr y := by
      by_contra hn
      exact h (all_left_of_no_right p hn)
    obtain ⟨v, y, hy⟩ := hRight
    apply hp
    unfold F nativePositionPlaneMarkedWickOrder
    refine (tsum_congr fun K => ?_).trans tsum_zero
    have hZero := (nativePositionBoundaryExtensions_coefficients_zero U (0 : NativePositionWords B)
      D g j p v K (fun k => if nativePositionTupleSector 1 k = 0 then 1
        else (nativeDivisor D g j)⁻¹) 1).1 ⟨y, hy⟩
    dsimp only
    rw [hZero]
    apply markedPlaneContact_zero
  change (∑' p, F p) = _
  rw [← tsum_subtype_eq_of_support_subset hSupport,
    ← (Equiv.ofInjective f hf).tsum_eq (fun p : Set.range f => F p.val)]
  exact tsum_congr heq

private theorem all_right_of_no_left {r : ℕ} {X Y : Fin (r+1) → Type*}
    (p : ∀ v, X v ⊕ Y v) (h : ¬ ∃ v x, p v = .inl x) :
    ∃ q : ∀ v, Y v, (fun v => Sum.inr (q v)) = p := by
  have hRight (v : Fin (r+1)) : ∃ y : Y v, p v = .inr y := by
    cases hv : p v with
    | inl x => exact (h ⟨v, x, hv⟩).elim
    | inr y => exact ⟨y, rfl⟩
  choose q hq using hRight
  exact ⟨q, funext fun v => (hq v).symm⟩

/-- The right zero extension keeps the signed sum of each marked Wick
order. Mixed tuples and tuples supported on the left have zero rows. -/
theorem nativePositionPlaneMarkedWickOrder_tsum_sumWords_right
    {I J : Fin 2 → Type*} (A : NativePositionWordLabels I) (B : NativePositionWordLabels J)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (V : NativePositionWords B)
    (lab : NativePositionLocalLabel 1) (r : ℕ) :
    (∑' p : NativePositionShellTuple (fun m => I m ⊕ J m) 1 r,
      nativePositionPlaneMarkedWickOrder (nativePositionSumWordLabels A B) D g j
        (nativePositionSumWords (0 : NativePositionWords A) V) lab r p) =
    ∑' p : NativePositionShellTuple J 1 r, nativePositionPlaneMarkedWickOrder B D g j V lab r p := by
  classical
  let IX := NativePositionShellTuple J 1 r
  let JX := NativePositionShellTuple (fun m => I m ⊕ J m) 1 r
  let f (p : IX) : JX := fun v => .inr (p v)
  have hf : Function.Injective f := by
    intro p q hp
    exact funext fun v => Sum.inr_injective (congrFun hp v)
  let F := nativePositionPlaneMarkedWickOrder (nativePositionSumWordLabels A B) D g j
    (nativePositionSumWords (0 : NativePositionWords A) V) lab r
  have heq (p : IX) : F (f p) = nativePositionPlaneMarkedWickOrder B D g j V lab r p := rfl
  have hSupport : Function.support F ⊆ Set.range f := by
    intro p hp
    by_contra h
    have hLeft : ∃ v y, p v = .inl y := by
      by_contra hn
      exact h (all_right_of_no_left p hn)
    obtain ⟨v, y, hy⟩ := hLeft
    apply hp
    unfold F nativePositionPlaneMarkedWickOrder
    refine (tsum_congr fun K => ?_).trans tsum_zero
    have hZero := (nativePositionBoundaryExtensions_coefficients_zero (0 : NativePositionWords A) V
      D g j p v K (fun k => if nativePositionTupleSector 1 k = 0 then 1
        else (nativeDivisor D g j)⁻¹) 1).2 ⟨y, hy⟩
    dsimp only
    rw [hZero]
    apply markedPlaneContact_zero
  change (∑' p, F p) = _
  rw [← tsum_subtype_eq_of_support_subset hSupport,
    ← (Equiv.ofInjective f hf).tsum_eq (fun p : Set.range f => F p.val)]
  exact tsum_congr heq

end TiltedIsing.Impl.Reference.Packet7R1
