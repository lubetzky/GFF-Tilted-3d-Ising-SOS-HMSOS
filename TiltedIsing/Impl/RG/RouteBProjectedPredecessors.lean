-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPreparedRecursion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceLocalTranslation
import TiltedIsing.Impl.RG.JetKernelQuadraticReversal
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation

/-! # Common predecessor bounds and covariance after the local projection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Deleting mixed local entries retains the same admissibility prices,
since the only affected bound is pointwise in the two flavours. -/
theorem Item5PrescribedExpansion.withoutLocalMass_admissible_of_admissible
    {D : KernelChart} {X : Item5PrescribedExpansion D}
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (h : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J) :
    X.withoutLocalMass.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J := by
  obtain ⟨h₀, hOrd, hLaw, hSym, hCov, hMass, hAt⟩ := h
  refine ⟨h₀, hOrd, hLaw, hSym, hCov, hMass, fun j hj => ?_⟩
  obtain ⟨hK, hz, hOut, hContact, hPair⟩ := hAt j hj
  refine ⟨hK, hz, hOut, fun e v u => ?_, hPair⟩
  by_cases he : v = u
  · subst u
    rw [Item5PrescribedExpansion.withoutLocalMass_source_diag]
    exact hContact e v v
  · rw [Item5PrescribedExpansion.withoutLocalMass_source_of_ne X j e he, norm_zero]
    exact (norm_nonneg _).trans (hContact e v u)

private theorem preparedCovariant_of_contact {D : KernelChart}
    (X : Item5PrimitivePrefix D)
    (hBase : PhysicalT2SourceCovariant D.p (X.sourcePrepared 0))
    (hLocal : ∀ j t e v u, X.source (j + 1) (physicalT2ShiftEdge t e) v u =
      X.source (j + 1) e v u * renormalizedLatticeCharacter (D.p v - D.p u) t)
    (j : ℕ) : PhysicalT2SourceCovariant D.p (X.sourcePrepared j) := by
  induction j with
  | zero => exact hBase
  | succ j ih =>
    intro t l
    cases l with
    | nil =>
      intro n a x
      exact (D.input (X.state (j + 1)).1 (X.state (j + 1)).2).translate n a x t
    | cons e es =>
      have hW := ih.orderedField (X.paired j) t (e :: es)
      have hR : SourceRGRawTranslates D.p t
          (X.sourcePrefix (j + 1) (physicalT2ShiftEdge t e, es.map (physicalT2ShiftEdge t)))
          (X.sourcePrefix (j + 1) (e, es)) := by
        cases es with
        | nil => exact physicalT2_sourceR_translate D (j + 1) (e := e) hW
        | cons f fs => exact hW
      intro n a x
      exact D.sourceInput_positive_translate_of_remainder (X.state (j + 1)) (X.state (j + 1)) rfl
        (X.sourcePrefix (j + 1)) (X.sourcePrefix (j + 1)) (X.source (j + 1)) (X.source (j + 1))
        (e, es) (physicalT2ShiftEdge t e, es.map (physicalT2ShiftEdge t)) t
        (physicalT2_anchor_shift t e) List.map_eq_nil_iff (hLocal j t e) n a x (hR n a x)

/-- Covariance of the prepared inputs persists on both runs. Dropping the
mixed local table commutes with its character at each positive shell. -/
theorem routeBProjected_preparedCovariant_of_contact {D : KernelChart} (X : Item5PrescribedExpansion D)
    (hBase : PhysicalT2SourceCovariant D.p (X.toPrimitive.sourcePrepared 0))
    (hLocal : ∀ j t e v u, X.source (j + 1) (physicalT2ShiftEdge t e) v u =
      X.source (j + 1) e v u * renormalizedLatticeCharacter (D.p v - D.p u) t)
    (j : ℕ) :
    PhysicalT2SourceCovariant D.p (X.toPrimitive.sourcePrepared j) ∧
    PhysicalT2SourceCovariant D.p (X.withoutLocalMass.toPrimitive.sourcePrepared j) := by
  refine ⟨preparedCovariant_of_contact X.toPrimitive hBase hLocal j,
    preparedCovariant_of_contact X.withoutLocalMass.toPrimitive ?_ ?_ j⟩
  · have hEq : X.withoutLocalMass.toPrimitive.sourcePrepared 0 = X.toPrimitive.sourcePrepared 0 := by
      funext l
      cases l with
      | nil => exact (X.withoutLocalMass_ordinaryInputs 0).2
      | cons e es =>
        simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
          ne_eq, not_true_eq_false, false_and, ite_false]
        rfl
    exact hEq.symm ▸ hBase
  · intro k t e v u
    change X.withoutLocalMass.source (k + 1) (physicalT2ShiftEdge t e) v u =
      X.withoutLocalMass.source (k + 1) e v u * renormalizedLatticeCharacter (D.p v - D.p u) t
    by_cases he : v = u
    · subst u
      simpa only [Item5PrescribedExpansion.withoutLocalMass_source_diag] using hLocal k t e v v
    · simp only [Item5PrescribedExpansion.withoutLocalMass_source_of_ne X _ _ he, zero_mul]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Joint translation acts by the ordered Fermi character on every
prepared child of the physical run and its local-mass projection. -/
theorem packet8RouteBProjected_physicalPreparedCovariant
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ) :
    let Y := packet8NativeRunYPhysical T
    PhysicalT2SourceCovariant T.outer.shell.p (Y.toPrimitive.sourcePrepared j) ∧
      PhysicalT2SourceCovariant T.outer.shell.p (Y.withoutLocalMass.toPrimitive.sourcePrepared j) := by
  intro Y
  apply routeBProjected_preparedCovariant_of_contact Y _ _ j
  · intro z l n a x
    cases l with
    | nil =>
      simp only [List.map_nil, Y, packet8NativeRunYPhysical_prepared_zero T hT]
      exact T.compensated.translate n a x z
    | cons e es =>
      simp only [List.map_cons, Y, packet8NativeRunYPhysical_prepared_zero T hT]
      exact packet8NativeCorrectedSource_translate_intrinsic T (e :: es) n a x z
  · intro k t e v u
    rcases e with ⟨z,c⟩
    let p := T.native.shell.p
    change (packet8NativeRunY T).source (k + 1) (z + selectedPatchFourierCoord t, c) v u =
      (packet8NativeRunY T).source (k + 1) (z, c) v u * renormalizedLatticeCharacter (p v - p u) t
    rw [packet8NativeRunY_source_succ T, packet8NativeRunY_source_succ T,
      packet8NativeRunYContact_eq_origin_mul_character T (k + 1) (z + selectedPatchFourierCoord t) c v u,
      packet8NativeRunYContact_eq_origin_mul_character T (k + 1) z c v u,
      jetWordMomentum_quadratic]
    have hShift : selectedPatchFourierCoord (z + selectedPatchFourierCoord t) =
        selectedPatchFourierCoord z + t := by
      ext <;> simp [selectedPatchFourierCoord, add_comm]
    rw [hShift, jetLatticeCharacter_add, mul_assoc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
