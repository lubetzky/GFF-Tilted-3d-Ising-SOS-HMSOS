-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedTaylorContact
public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
import all TiltedIsing.Impl.Reference.PlaneUntrimmedContactSum

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem shortLag_unaryContact_tsum {I : Fin 2 → Type*}
    (L : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (U : NativePositionWords L) (l : NativePositionLocalLabel 1)
    (sector : Fin 1 → Fin 2) (hsector : sector = fun _ => 1)
    (keep : Fin 1 → Σ v, Fin (sector v).val) :
    (∑' p : ∀ v, I (sector v),
      ∑' K : {K : NativePositionRetainedSubset (fun v => L.degree _ (p v))
        (fun v => L.colors _ (p v)) // 0 < K.pairs},
        let dirs := fun v => L.directions _ (p v)
        nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
          nativePositionTrimGeometryP K.val.colors 1
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep
            (fun v => U _ (p v)) (fun _ => (nativeDivisor D g j)⁻¹) 1) l) =
      ∑' i : I 1, ∑' K : NativePositionProperUnarySubset (L.colors 1 i),
        let dirs : Fin 1 → Fin (L.degree 1 i) → List (Fin 2) := fun _ => L.directions 1 i
        nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
          nativePositionTrimGeometryP K.val.colors 1
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
            (fun _ => U 1 i) (fun _ => (nativeDivisor D g j)⁻¹) 1) l := by
  classical
  subst sector
  have hKeep : keep = fun k => ⟨0,k⟩ := by
    funext k
    obtain ⟨v,s⟩ := keep k
    obtain rfl : v = 0 := Fin.eq_zero v
    rw [Fin.eq_zero s, Fin.eq_zero k]
  subst keep
  let E : I 1 ≃ (Fin 1 → I 1) :=
    { toFun := fun i _ => i
      invFun := fun p => p 0
      left_inv := fun _ => rfl
      right_inv := fun p => funext fun v => congrArg p (Fin.eq_zero v).symm }
  exact (E.tsum_eq _).symm

/-- A convergent sum of untrimmed marked contact labels gives the
native Taylor contact, with the unary and positive orders separated
exactly as in the volume-limit read. -/
theorem shortLag_markedTaylorContact_eq_of_untrimmedHasSum
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (U : NativePositionWords L) (l : NativePositionLocalLabel 1) (v : ℂ) :
    let read (x : I 1 ⊕ NativePositionMarkedWickIndex L) :=
      nativePositionContactAmplitude (nativePositionMarkedUntrimmedTrim L x)
        nativePositionTrimGeometryP (nativePositionMarkedUntrimmedColors L x) 1
        (nativePositionMarkedUntrimmedRows L D g j U x) l
    HasSum read v → nativePositionPlaneMarkedTaylorContact L D g j U l = v := by
  intro read h
  let order (r : ℕ) := ∑' p : NativePositionShellTuple I 1 r,
    ∑' K : {K : NativePositionRetainedSubset (fun k => L.degree _ (p k))
      (fun k => L.colors _ (p k)) // 0 < K.pairs}, read (.inr ⟨⟨r,p⟩,K⟩)
  have hW : Summable (read ∘ Sum.inr) := h.summable.comp_injective Sum.inr_injective
  have hOrder : Summable order := hW.sigma.sigma
  have hExpand : (∑' x, read x) = (∑' l, read (.inl l)) + ∑' r, order r :=
    tsum_carry_add_wick read h.summable
  have hSplit : (∑' r, order r) = order 0 + ∑' r, order (r+1) :=
    tsum_eq_zero_add' (hOrder.comp_injective Nat.succ_injective)
  have hs : nativePositionTupleSector (r := 0) 1 = fun _ => 1 := by
    funext v
    rw [Fin.eq_zero v]
    rfl
  have hZero :
      order 0 = ∑' q : I 1, ∑' K : NativePositionProperUnarySubset (L.colors 1 q),
        let dirs : Fin 1 → Fin (L.degree 1 q) → List (Fin 2) := fun _ => L.directions 1 q
        nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
          nativePositionTrimGeometryP K.val.colors 1
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
            (fun _ => U 1 q) (fun _ => (nativeDivisor D g j)⁻¹) 1) l := by
    dsimp only [order, read, nativePositionMarkedUntrimmedTrim, nativePositionMarkedUntrimmedRows,
      nativePositionMarkedUntrimmedColors]
    convert shortLag_unaryContact_tsum L D g j U l _ hs
      (nativePositionTupleSource (m := (1 : Fin 2)) (r := 0)) using 1
    apply tsum_congr
    intro p
    apply tsum_congr
    intro K
    have hm (v : Fin 1) : nativePositionTupleSector (r := 0) 1 v ≠ 0 := by
      rw [hs]
      exact (by decide : (1 : Fin 2) ≠ 0)
    simp only [ite_eq_right (hm _)]
    rfl
  calc
    nativePositionPlaneMarkedTaylorContact L D g j U l =
        (∑' q, read (.inl q)) + (order 0 + ∑' r, order (r+1)) :=
      (congrArg (fun u : ℂ => (∑' q, read (.inl q)) + u +
        ∑' r, order (r+1)) hZero.symm).trans (add_assoc _ _ _)
    _ = (∑' q, read (.inl q)) + ∑' r, order r := congrArg (_ + ·) hSplit.symm
    _ = (∑' x, read x) := hExpand.symm
    _ = v := h.tsum_eq

end TiltedIsing.Impl.Reference.Packet7R1
