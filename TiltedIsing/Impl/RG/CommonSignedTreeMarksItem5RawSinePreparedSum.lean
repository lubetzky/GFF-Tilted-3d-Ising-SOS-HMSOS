-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineAbsoluteRow

/-! # Signed prepared-input sum at a complete branching label -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- A term of the original contraction at fixed complete labels and
retained positions. The raw input can be the prepared coefficient or
one of its selected components on an ordered allocation. -/
noncomputable def item5RawWickLabelRow
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt)
    (z : Fin (q + q + n) → JetLeg × Pt) : ℂ :=
  if (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j then
    jetKernelOneStepInputProduct d (sourceRGRawMaskedInput d mask K) z *
      renormalizedVertexBBFChannel d
        (fun i j => g (z (Fin.castAdd n (Fin.castAdd q i))) (z (Fin.castAdd n (Fin.natAdd q j))))
        h.1.val h.2.val
  else 0

/-- The centered form of one component on the same label, retaining
the complete grouped sine covariance and the common translation. -/
noncomputable def item5CenteredWickLabelSum
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Fin (r + 1) → Item5InputComponent.Value)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt) : ℂ :=
  let L i := (U i).sineLeaf (d := d) i α
  let k := wickSinePivot L pivot
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
  let Y := (i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt //
    (y (k i)).2 = 0} // wickSineRelativeCenter (L i) y.val}
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  ∑' t : Pt, ∑' v : Y × X,
    let y := (e.symm ((fun i => (v.1 i).val), v.2)).val
    let z := fun k => ((y k).1, (y k).2 + t)
    if (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j then
      item5CenteredRow d h mask g U z
    else 0

/-- Exchange the finite expansion in the actual prepared components
with the placement sum at one allocation and one signed history.
Every component reaches its own complete centered fibre. -/
theorem Item5CenteredState.rawPreparedLabel_eq_sum_centered_of_summable [Nontrivial (Fin (r + 1))]
    {D : KernelChart} {j : ℕ} (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt) :
    let S := Finset.univ.pi (fun i => selection D j (subword e owner i))
    let U (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) (i : Fin (r + 1)) :=
      V.component H Γ (subword e owner i) (c i (Finset.mem_univ i))
    (∀ c ∈ S, Summable (item5RawWickLabelRow h mask (fun i => (U c i).displacedRaw D.p) g α u)) →
    (∑' z, item5RawWickLabelRow h mask (fun i => V.prepared H Γ (subword e owner i)) g α u z) =
      ∑ c ∈ S, item5CenteredWickLabelSum h mask (U c) g root pivot α u := by
  intro S U hs
  let row c := item5RawWickLabelRow h mask (fun i => (U c i).displacedRaw D.p) g α u
  have hrow (z : Fin (q + q + n) → JetLeg × Pt) :
      item5RawWickLabelRow h mask (fun i => V.prepared H Γ (subword e owner i)) g α u z =
        ∑ c ∈ S, row c z := by
    let test := (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j
    by_cases hz : test
    · have hz' : (fun k => (z k).1) = α ∧
          ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j := hz
      simp only [row, item5RawWickLabelRow, ite_eq_left hz']
      rw [← Finset.sum_mul, V.preparedProduct_eq_sum_displacedRaw H Γ e d mask owner z]
    · have hz' : ¬ ((fun k => (z k).1) = α ∧
          ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j) := hz
      simp only [row, item5RawWickLabelRow, hz', ite_false, Finset.sum_const_zero]
  simp_rw [hrow]
  rw [Summable.tsum_finsetSum (fun c hc => hs c hc)]
  apply Finset.sum_congr rfl
  intro c hc
  exact wickHistory_preparedAbsoluteComponent_eq_centered_of_summable h mask (U c) D.p g
    root pivot α u (hs c hc)

end TiltedIsing.Impl.RG.Packet3
