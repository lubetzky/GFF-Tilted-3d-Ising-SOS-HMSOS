-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWindow

import Mathlib.Tactic

/-! # Complete BBF channel of an inherited ordinary child mark -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- At a complete label the centered axis is determined by the jet labels,
so it remains fixed throughout the parent displacement sum. -/
theorem item5_centeredChild_orientation_of_labels_eq {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1))
    (z z' : Fin (q + q + n) → JetLeg × Pt) (hz : Prod.fst ∘ z = Prod.fst ∘ z') :
    (item5CenteredChild a mask U i z).1 = (item5CenteredChild a mask U i z').1 := by
  rcases U with ⟨K, _ | ⟨⟨w, d⟩, c⟩⟩
  · rfl
  · simp only [item5CenteredChild, hz]
    split <;> rfl

namespace Item5CenteredAddress

/-- With the empty allocation and a selected inherited child, the
actual Wick factor is the ordinary signed BBF channel with its field
and sibling factorials. The line entries remain functions of their
center coordinates, including on the sine chart. -/
theorem wickFactor_ordinary_inherited_eq_channel {D : KernelChart}
    {r q n j : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredAddress a []) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (hi : addr.2.2.2.2 = .inl i) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let L k := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ []
      (addr.2.2.2.1 k (Finset.mem_univ k))) k z).1
    let h := addr.2.1
    addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x =
      ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a *
        renormalizedVertexBBFChannel a (item5CenteredCovariance g L z) h.1.val h.2.val := by
  intro z L h
  have hw (k : Fin (r + 1)) : subword ([] : SourceWord) addr.1 k = [] := by simp [subword]
  unfold wickFactor
  simp only [hw, hi, List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Finset.prod_const_one, mul_one, item5WickMarkCovarianceFactor]
  rw [integral_const_mul, ← jetKernelOneStep_history_covariance_prod]
  simp only [renormalizedVertexBBFChannel, h, L, z, mul_assoc]

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
