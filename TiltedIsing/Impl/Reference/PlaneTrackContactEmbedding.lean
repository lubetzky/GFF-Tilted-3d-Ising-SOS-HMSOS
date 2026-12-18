-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrackEmbedding
public import TiltedIsing.Impl.Reference.PlaneShiftWickReindex
import all TiltedIsing.Impl.Reference.PlaneShiftWickReindex
import Mathlib.Tactic

/-! # Signed marked contact of a zero-extended plane track -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem tsum_of_supported_label_map {I J : Type*} (e : I → J)
    (he : Function.Injective e) (f : J → ℂ)
    (hf : ∀ j, j ∉ Set.range e → f j = 0) :
    (∑' j, f j) = ∑' i, f (e i) := by
  have hs : Function.support f ⊆ Set.range e := fun j hj => by
    by_contra hn
    exact hj (hf j hn)
  rw [← tsum_subtype_eq_of_support_subset hs,
    ← (Equiv.ofInjective e he).tsum_eq (fun j : Set.range e => f j.val)]
  rfl

/-- A graded zero extension preserves the signed terminal contact at
the same shell and divisor, including the unary and ordered Wick sums. -/
theorem NativePositionWordExtension.markedTaylorContact_eq
    {I J : Fin 2 → Type*}
    {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    {U : NativePositionWords A} {V : NativePositionWords B}
    (ext : NativePositionWordExtension U V)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (lab : NativePositionLocalLabel 1) :
    nativePositionPlaneMarkedTaylorContact B D g j V lab =
      nativePositionPlaneMarkedTaylorContact A D g j U lab := by
  classical
  obtain ⟨e, he, hData, hU, hV⟩ := ext
  subst A
  have hu := eq_of_heq hU
  subst U
  let d := (nativeDivisor D g j)⁻¹
  let carry (i : J 1) := nativePositionContactAmplitude (nativePositionCarryTrim B i)
    nativePositionTrimGeometryP (B.colors 1 i) 1 (d ^ (B.degree 1 i/2) • V 1 i) lab
  let unary (i : J 1) := ∑' K : NativePositionProperUnarySubset (B.colors 1 i),
    let dirs : Fin 1 → Fin (B.degree 1 i) → List (Fin 2) := fun _ => B.directions 1 i
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1
      (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
        (fun _ => V 1 i) (fun _ => d) 1) lab
  unfold nativePositionPlaneMarkedTaylorContact
  dsimp only
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · simp only [show (1 : Fin 2) ≠ 0 by decide]
      change (∑' i, carry i) = ∑' i, carry (e 1 i)
      refine tsum_of_supported_label_map (e 1) (he 1) carry fun i hi => ?_
      dsimp only [carry]
      rw [hV 1 i hi, smul_zero]
      exact markedPlaneContact_zero _ _ _
    · simp only [show (1 : Fin 2) ≠ 0 by decide]
      change (∑' i, unary i) = ∑' i, unary (e 1 i)
      refine tsum_of_supported_label_map (e 1) (he 1) unary fun i hi => ?_
      unfold unary
      refine (tsum_congr fun K => ?_).trans tsum_zero
      dsimp only
      rw [K.val.coefficient_eq_zero_of_exists_zero D g j _ _ _ _ _ _ 0 (hV 1 i hi)]
      exact markedPlaneContact_zero _ _ _
  · apply tsum_congr
    intro r
    let f (p : NativePositionShellTuple I 1 (r+1)) : NativePositionShellTuple J 1 (r+1) :=
      fun k => e _ (p k)
    let F := nativePositionPlaneMarkedWickOrder B D g j V lab (r+1)
    change (∑' p, F p) = ∑' p, F (f p)
    have hf : Function.Injective f := fun _ _ hp => funext fun k => he _ (congrFun hp k)
    refine tsum_of_supported_label_map f hf F fun p hp => ?_
    have hslot : ∃ v, p v ∉ Set.range (e (nativePositionTupleSector 1 v)) := by
      by_contra! h
      choose q hq using h
      exact hp ⟨q, funext hq⟩
    obtain ⟨v, hv⟩ := hslot
    unfold F nativePositionPlaneMarkedWickOrder
    refine (tsum_congr fun K => ?_).trans tsum_zero
    dsimp only
    rw [K.val.coefficient_eq_zero_of_exists_zero D g j _ _ _ _ _ _ v (hV _ _ hv)]
    exact markedPlaneContact_zero _ _ _

end TiltedIsing.Impl.Reference.Packet7R1
