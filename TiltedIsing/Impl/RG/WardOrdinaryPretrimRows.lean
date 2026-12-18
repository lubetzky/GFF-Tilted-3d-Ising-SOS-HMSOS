-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTrimmedOrdinaryWinding
public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A carried ordinary word or a properly contracted ordered tuple.
The label precedes Taylor trimming and occurs once in the contact sum. -/
abbrev WardOrdinaryPretrimLabel {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) :=
  I 0 ⊕ (Σ r, Σ p : NativePositionShellTuple I 0 r,
    {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i)) // 0 < K.pairs})

/-- The retained degree of an ordinary row before its Taylor branches. -/
@[expose] noncomputable def wardOrdinaryPretrimDegree {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) :
    WardOrdinaryPretrimLabel labels → ℕ
  | .inl l => labels.degree 0 l
  | .inr ⟨_, _, K⟩ => K.val.degree

/-- The inherited ordered field colours. -/
@[expose] noncomputable def wardOrdinaryPretrimColors {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) :
    (l : WardOrdinaryPretrimLabel labels) → Fin (wardOrdinaryPretrimDegree labels l) → Bool × Bool
  | .inl l => labels.colors 0 l
  | .inr ⟨_, _, K⟩ => K.val.colors

/-- The inherited derivative lists, before adding Taylor derivatives. -/
@[expose] noncomputable def wardOrdinaryPretrimDirs {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) :
    (l : WardOrdinaryPretrimLabel labels) → Fin (wardOrdinaryPretrimDegree labels l) → List (Fin 2)
  | .inl l => labels.directions 0 l
  | .inr ⟨_, p, K⟩ => K.val.directions (fun i => labels.directions _ (p i))

/-- The Taylor trim shared by the torus and plane tracks. -/
@[expose] noncomputable def wardOrdinaryPretrimTrim {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) :
    (l : WardOrdinaryPretrimLabel labels) →
      NativePositionTrim (wardOrdinaryPretrimDegree labels l) 0 (wardOrdinaryPretrimDirs labels l)
  | .inl l => nativePositionCarryTrim labels l
  | .inr ⟨_, p, K⟩ => K.val.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le 0)

/-- The signed input or contracted measure, without its outgoing divisor. -/
@[expose] noncomputable def wardOrdinaryPretrimRow {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry) (U : NativePositionWords labels) :
    (l : WardOrdinaryPretrimLabel labels) →
      VectorMeasure ((Fin (wardOrdinaryPretrimDegree labels l) ⊕ Fin 0) → ℝ × ℝ) ℂ
  | .inl l => U 0 l
  | .inr ⟨_, p, K⟩ => nativePositionOrdinaryTupleRows labels geometry U p K.val

/-- These are positive, even retained field degrees. -/
theorem wardOrdinaryPretrimDegree_pos_even
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (l : WardOrdinaryPretrimLabel labels) :
    0 < wardOrdinaryPretrimDegree labels l ∧ Even (wardOrdinaryPretrimDegree labels l) := by
  rcases l with l | ⟨_, _, K⟩
  · exact ⟨labels.positive 0 l, labels.even 0 l⟩
  · exact ⟨K.val.degree_pos, K.val.degree_even⟩

/-- The actual Taylor contact equals the sum of its raw amplitudes once
the absolute pretrim estimates give summability. -/
theorem wardOrdinaryShellTaylorContact_eq_pretrimSum
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry) (G : NativePositionTrimGeometry)
    (incoming ζ : ℂ) (U : NativePositionWords labels) (l : NativePositionLocalLabel 0) :
    let A (p : WardOrdinaryPretrimLabel labels) :=
      nativePositionContactAmplitude (m := 0) (wardOrdinaryPretrimTrim labels p)
        G (wardOrdinaryPretrimColors labels p) ζ (wardOrdinaryPretrimRow labels geometry U p) l
    Summable A →
    nativePositionShellTaylorContacts labels geometry G incoming ζ U 0 l = ∑' p, A p := by
  intro A hA
  have hleft := hA.comp_injective Sum.inl_injective
  have hright := hA.comp_injective Sum.inr_injective
  have he := hright.tsum_sigma.trans (tsum_congr fun r => (hright.sigma_factor r).tsum_sigma)
  simp only [Function.comp_apply] at he
  rw [Summable.tsum_sum hleft hright, he]
  simp only [A, nativePositionShellTaylorContacts, nativePositionTupleSector_zero, ite_true, one_pow, one_smul,
    wardOrdinaryPretrimTrim, wardOrdinaryPretrimColors, wardOrdinaryPretrimRow, nativePositionOrdinaryTupleRows]
  rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
