-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredAddress

import Mathlib.Tactic

/-! # Actual finite root addresses for centered coefficients

The self, branching and vacuum rows retain their original color datum.
A root cutoff consists of these rows and their complete centered Wick
addresses. The exterior average is applied to the field root separately.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The canonical choices at one field root, before choosing a Wick
history, allocation or center. -/
abbrev Item5FieldColor (n : ℕ) :=
  {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = n} ⊕
    (Σ s : ℕ, {d : JetKernelOneStepColorDatum (s + 2) // d.external = n})

namespace Item5FieldColor

/-- The number of children minus one in the selected canonical row. -/
def siblings {n : ℕ} : Item5FieldColor n → ℕ
  | .inl _ => 0
  | .inr d => d.1 + 1

/-- The color datum on the actual occurrence word of the selected row. -/
noncomputable def datum {n : ℕ} (d : Item5FieldColor n) : JetKernelOneStepColorDatum (d.siblings + 1) :=
  match d with
  | .inl d => d.val.datum
  | .inr d => d.2.val

/-- Both row types have the prescribed output field degree. -/
theorem external_eq {n : ℕ} (d : Item5FieldColor n) : d.datum.external = n := by
  rcases d with d | d
  · exact d.property
  · exact d.2.property

end Item5FieldColor

/-- A selected field row and its full marked address. -/
abbrev Item5FieldRootAddress (n : ℕ) (e : SourceWord) :=
  Σ d : Item5FieldColor n, Item5CenteredAddress d.datum.family e

namespace Item5FieldRootAddress

variable {D : KernelChart} {j n : ℕ} {e : SourceWord}

/-- Joint row and center cutoff on the actual field addresses. -/
noncomputable def window (D : KernelChart) (j : ℕ) (F : LatticeWindow)
    (x : Fin n → Pt) : Finset (Item5FieldRootAddress n e) :=
  ((F.self n).disjSum (F.branch n)).sigma fun (d : Item5FieldColor n) =>
    Item5CenteredAddress.window
      (F.internalAt (fun i : Fin d.datum.external => x (Fin.cast d.external_eq i)) d.datum.pairs)
      (Item5CenteredState.selection D j)

/-- The signed atom at the actual field address, before the exterior
average. Both sides use the same degree transport. -/
noncomputable def coefficient (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : JetKernelOneStepPairingData D.p) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (v : Item5FieldRootAddress n e) : ℂ :=
  v.2.coefficient v.1.datum.mask g.value g'.value
    (fun f _ => V.component H Γ f) (fun f _ => W.component H' Γ' f)
    (fun i => l (Fin.cast v.1.external_eq i)) (fun i => x (Fin.cast v.1.external_eq i))

/-- Every field contraction on the common cutoff is the sum over its
actual marked addresses, including unary and branching rows. -/
theorem sum_window (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑ v ∈ window (e := e) D j F x, coefficient V W H H' Γ Γ' g g' l x v) =
      V.unalternatedChange W H H' Γ Γ' F g g' e n l x := by
  classical
  simp only [window, Finset.sum_sigma, Finset.sum_disjSum, Item5CenteredState.unalternatedChange]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    let c := d.val.datum
    let y := fun i : Fin c.external => x (Fin.cast d.property i)
    let a := fun i : Fin c.external => l (Fin.cast d.property i)
    exact Item5CenteredAddress.sum_window (a := c.family) (e := e) c.mask
      (F.internalAt y c.pairs) (Item5CenteredState.selection D j) g.value g'.value
      (fun f _ => V.component H Γ f) (fun f _ => W.component H' Γ' f) a y
  · apply Finset.sum_congr rfl
    intro d _
    let c := d.2.val
    let y := fun i : Fin c.external => x (Fin.cast d.2.property i)
    let a := fun i : Fin c.external => l (Fin.cast d.2.property i)
    exact Item5CenteredAddress.sum_window (a := c.family) (e := e) c.mask
      (F.internalAt y c.pairs) (Item5CenteredState.selection D j) g.value g'.value
      (fun f _ => V.component H Γ f) (fun f _ => W.component H' Γ' f) a y

end Item5FieldRootAddress

/-- A canonical vacuum row and its full marked address. -/
abbrev Item5VacuumRootAddress (e : SourceWord) :=
  Σ d : (Σ s : ℕ, SourceRGVacuumColorDatum (s + 1)), Item5CenteredAddress d.2.family e

namespace Item5VacuumRootAddress

variable {D : KernelChart} {j : ℕ}

/-- Joint row and center cutoff on the actual vacuum addresses. -/
noncomputable def window (D : KernelChart) (j : ℕ) (F : LatticeWindow) (e : SourceWord) :
    Finset (Item5VacuumRootAddress e) :=
  F.vacuum.sigma fun d => Item5CenteredAddress.window (F.internal (vacuumPairs d.2))
    (Item5CenteredState.selection D j)

/-- The signed atom at a canonical vacuum address. -/
noncomputable def coefficient (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : JetKernelOneStepPairingData D.p) {e : SourceWord}
    (v : Item5VacuumRootAddress e) : ℂ :=
  v.2.coefficient v.1.2.mask g.value g'.value
    (fun f _ => V.component H Γ f) (fun f _ => W.component H' Γ' f)
    (fun i => (Fin.cast v.1.2.vacuum i).elim0) (fun i => (Fin.cast v.1.2.vacuum i).elim0)

/-- The signed connected scalar difference has no direct carry. Its
whole contribution is the actual finite vacuum mark family. -/
theorem sum_window (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : PosWord) :
    (∑ v ∈ window D j F (e.1 :: e.2), coefficient V W H H' Γ Γ' g g' v) =
      W.scalar H' Γ' F g' e - V.scalar H Γ F g e := by
  rw [V.scalar_sub_eq_centeredChange W H H' Γ Γ' F g g' e]
  simp only [window, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  exact Item5CenteredAddress.sum_window (a := d.2.family) (e := e.1 :: e.2) d.2.mask
    (F.internal (vacuumPairs d.2)) (Item5CenteredState.selection D j) g.value g'.value
    (fun f _ => V.component H Γ f) (fun f _ => W.component H' Γ' f)
    (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0)

end Item5VacuumRootAddress

end TiltedIsing.Impl.RG.Packet3
