-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSubsets
public import TiltedIsing.Impl.Reference.LatticeMixedSubsets

/-! # Signed readout of the raw shared torus subset -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.Grassmann

/-- The native signed subset pairing enumerates the same ordered
retained slots and the same Wick histories as the position shell. -/
theorem nativePositionTorusSubsetPair_eq_historySum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → List (Fin 2)) →
      ((Fin n ⊕ Fin m) → ℝ × ℝ) → ℂ) :
    let T := packet7InitialRadius D / 2 * L
    let A := K.occurrences
    let n := K.degree
    let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let F := test K.degree K.colors (K.directions dirs)
    let word (H : Hist) := nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val
      K.pick χ ψ dirs keep anchor F
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    nativeMixedLabelledTorusSubsetPair D g j L root β dirs keep U K.slots test =
      ∑ H : Hist, ((T : ℂ)^2)⁻¹ * ∫ᵛ y, word H y ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
  classical
  dsimp only
  unfold nativeMixedLabelledTorusSubsetPair
  rw [dite_eq_left K.positive, dite_eq_left K.balanced]
  rfl

/-- The subset row carries the factorial and field conversions as a
common scalar multiplying its signed position history sum. -/
theorem nativePositionSubsetCoefficient_eq_scaledHistorySum
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (geometry : NativePositionShellGeometry)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    let A := K.occurrences
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let factor : ℂ := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
    K.coefficient geometry root dirs keep U inputScale orderFactor =
      ∑ H : Hist, factor • nativePositionPlacedHistoryRow geometry A K.pick H root χ ψ dirs keep anchor U 1 := by
  classical
  intro A anchor χ ψ Hist factor
  unfold NativePositionRetainedSubset.coefficient
  exact Finset.sum_congr rfl (fun H _ => nativePositionPlacedHistoryRow_factor _ _ _ _ _ _ _ _ _ _ _ _)

end TiltedIsing.Impl.Reference.Packet7R1
