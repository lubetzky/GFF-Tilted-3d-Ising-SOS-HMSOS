-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalContactDilation
public import TiltedIsing.Impl.Reference.PlaneCommonBirthTelescope
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import Mathlib.Tactic

/-! # Index the complete signed plane contact by its terminal rows -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The terminal index distinguishes carry, proper unary subsets, and
positive-order retained subsets. It is independent of the incoming
ratio and the word coefficients. -/
abbrev NativePositionPlaneMarkedContactIndex
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) :=
  (I 1 ⊕ (Σ i : I 1, NativePositionProperUnarySubset (labels.colors 1 i))) ⊕
    (Σ n : ℕ, Σ p : NativePositionShellTuple I 1 (n+1),
      {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k)) // 0 < K.pairs})

/-- Each indexed term carries its signed contact amplitude in the
stored incoming field units. -/
@[expose] noncomputable def nativePositionPlaneMarkedContactRow
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (incoming : ℂ)
    (U : NativePositionWords labels) (l : NativePositionLocalLabel 1) :
    NativePositionPlaneMarkedContactIndex labels → ℂ
  | .inl (.inl i) => nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      nativePositionTrimGeometryP (labels.colors 1 i) 1 (incoming⁻¹^(labels.degree 1 i/2) • U 1 i) l
  | .inl (.inr ⟨i,K⟩) =>
    let dirs : Fin 1 → Fin (labels.degree 1 i) → List (Fin 2) := fun _ => labels.directions 1 i
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1
      (K.val.coefficient G 0 dirs (fun k => ⟨0,k⟩) (fun _ => U 1 i) (fun _ => incoming⁻¹) 1) l
  | .inr ⟨n,p,K⟩ =>
    let dirs := fun k => labels.directions _ (p k)
    let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1
      (K.val.coefficient G 0 dirs nativePositionTupleSource
        (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1) l

private theorem tsum_markedContactIndex {I : Type*} {J : I → Type*} {P : ℕ → Type*}
    {Q : (Σ n, P n) → Type*} (row : (I ⊕ (Σ i, J i)) ⊕ (Σ p, Q p) → ℂ)
    (h : Summable row) :
    (∑' k, row k) = (∑' i, row (.inl (.inl i))) +
      (∑' i, ∑' k : J i, row (.inl (.inr ⟨i,k⟩))) +
      ∑' n, ∑' p : P n, ∑' k : Q ⟨n,p⟩, row (.inr ⟨⟨n,p⟩,k⟩) := by
  have hCU : Summable (row ∘ Sum.inl) := h.comp_injective Sum.inl_injective
  have hW : Summable (row ∘ Sum.inr) := h.comp_injective Sum.inr_injective
  have hCarry : Summable (fun i => row (.inl (.inl i))) :=
    hCU.comp_injective Sum.inl_injective
  have hUnary : Summable (fun ik => row (.inl (.inr ik))) :=
    hCU.comp_injective Sum.inr_injective
  calc
    _ = (∑' k, row (.inl k)) + ∑' k, row (.inr k) := Summable.tsum_sum hCU hW
    _ = ((∑' i, row (.inl (.inl i))) + ∑' ik, row (.inl (.inr ik))) +
          ∑' k, row (.inr k) :=
      congrArg (· + _) (Summable.tsum_sum hCarry hUnary)
    _ = _ := by
      rw [hUnary.tsum_sigma]
      exact congrArg (_ + ·) (hW.tsum_sigma.trans hW.sigma.tsum_sigma)

/-- A summable family of signed terminal rows sums to the actual
carry, unary and Wick readout on the prescribed shell. -/
theorem nativePositionPlaneMarkedContactRow_hasSum_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (incoming : ℂ)
    (U : NativePositionWords labels) (l : NativePositionLocalLabel 1)
    (h : Summable (nativePositionPlaneMarkedContactRow labels G incoming U l)) :
    HasSum (nativePositionPlaneMarkedContactRow labels G incoming U l)
      (nativePositionPlaneMarkedTaylorContactWith labels G incoming U l) := by
  let row := nativePositionPlaneMarkedContactRow labels G incoming U l
  let P (n : ℕ) := NativePositionShellTuple I 1 (n+1)
  let Q (x : Σ n, P n) :=
    {K : NativePositionRetainedSubset (fun k => labels.degree _ (x.2 k))
      (fun k => labels.colors _ (x.2 k)) // 0 < K.pairs}
  have hJoin : (∑' k, row k) = nativePositionPlaneMarkedTaylorContactWith labels G incoming U l := by
    let packed : (I 1 ⊕ (Σ i, NativePositionProperUnarySubset (labels.colors 1 i))) ⊕ (Σ x, Q x) → ℂ :=
      fun x => row (x.map id fun y => ⟨y.1.1,y.1.2,y.2⟩)
    let e : (Σ x, Q x) ≃ (Σ n, Σ p : P n, Q ⟨n,p⟩) := Equiv.sigmaAssoc (fun n p => Q ⟨n,p⟩)
    let E := Equiv.sumCongr (Equiv.refl (I 1 ⊕ (Σ i, NativePositionProperUnarySubset (labels.colors 1 i)))) e
    have hp : Summable packed := h.comp_injective E.injective
    exact (E.tsum_eq row).symm.trans (tsum_markedContactIndex packed hp)
  exact hJoin ▸ h.hasSum

/-- Replace the cut words first, then replace the recursively supplied
ordinary entries in chronological order. The birth amplitude is charged
at its own shell and the terminal observation includes the outgoing
normalization. The identity holds on each signed terminal label. -/
theorem nativePositionPlaneBirthContactRow_sub_eq_telescope
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t n : ℕ)
    (seed seed' : NativePositionWords base.2)
    (entry entry' : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ))
    (a a' terminal terminal' : ℂ) (l : NativePositionLocalLabel 1) :
    let L := nativePositionTrackLabels base
    let B := (nativePositionPlaneBirthLabelsOn L χ t n).2
    let j := t+n
    ∀ τ : NativePositionPlaneMarkedContactIndex B,
    let read (U : NativePositionWords base.2) (E : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ))
        (birth out : ℂ) :=
      let z (k : ℕ) := (E k).1
      let Y := nativePositionPlaneBirthTrackOn L D χ t
        (nativePositionPlanePrescribedTrack base D 0 U E) z birth n
      nativePositionPlaneMarkedContactRow B (nativePositionShellGeometryPAtRatio D j (z j))
        (1+z j) Y l τ / out
    let mixed (h : ℕ) := read seed' (fun k => if k < h then entry' k else entry k)
      (if t < h then a' else a) (if j < h then terminal' else terminal)
    read seed' entry' a' terminal' - read seed entry a terminal =
      (mixed 0 - read seed entry a terminal) +
        ∑ h ∈ Finset.range (j+1), (mixed (h+1) - mixed h) := by
  intro L B j τ read mixed
  have hEnd : mixed (j+1) = read seed' entry' a' terminal' := by
    have hT : t < j+1 := by dsimp [j]; omega
    dsimp only [mixed, read]
    rw [ite_eq_left hT, ite_eq_left (Nat.lt_succ_self j), ite_eq_left (Nat.lt_succ_self j)]
    congr 2
    apply nativePositionPlaneBirthTrackOn_congr_prefix
    · intro k hk
      exact congrArg (fun U : NativePositionWords (L (t+k)).2 => U 0)
        (nativePositionPlanePrescribedTrack_congr_prefix base D 0 seed' _ _ (t+k)
          (fun q hq => ite_eq_left (show q < j+1 by dsimp [j]; omega)))
    · intro k hk
      exact congrArg Prod.fst (ite_eq_left (show t+k < j+1 by dsimp [j]; omega))
  rw [Finset.sum_range_sub mixed, hEnd]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
