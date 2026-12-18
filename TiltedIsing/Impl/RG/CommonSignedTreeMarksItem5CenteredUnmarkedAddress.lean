-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRootAddress

import Mathlib.Tactic

/-! # Complete unmarked Wick addresses for siblings and ratio marks

Unchanged children are expanded on their own signed rows. An outgoing
ratio mark acts on the old contracted read with these same addresses.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A complete allocation, Wick history, center and child-component tuple.
The signed displacement choices are already evaluated within this label. -/
abbrev Item5CenteredUnmarkedAddress {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (e : SourceWord) :=
  (_ : Fin e.length → Fin (r + 1)) ×
    ((_h : ChannelIx d) ×
      ((Fin (q + q) → JetLeg × Pt) ×
        ((i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)))

namespace Item5CenteredUnmarkedAddress

variable {r q n : ℕ}
variable {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- The same color and center selection as on a marked row, without a
distinguished mark slot. -/
noncomputable def window (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent) :
    Finset (Item5CenteredUnmarkedAddress d e) :=
  Finset.univ.sigma fun owner => Finset.univ.sigma fun _ =>
    Z.product (Finset.univ.pi (fun i => S (subword e owner i)))

/-- Preserve the Taylor allocation and occurrence factorials on the
unchanged part of the signed product. -/
noncomputable def coefficient
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Item5CenteredUnmarkedAddress d e) : ℂ :=
  (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization d *
    (∏ k, ((subword e i.1 k).length.factorial : ℂ)) *
    item5CenteredRow d i.2.1 mask g
      (fun k => U (subword e i.1 k) k (i.2.2.2 k (Finset.mem_univ k)))
      (jetKernelOneStepOccurrences i.2.2.1 l x)

/-- The signed row expansion of the unchanged contraction, in the
original order and on the same centered cutoff. -/
theorem sum_window
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (S : SourceWord → Finset Item5InputComponent)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑ i ∈ window (d := d) (e := e) Z S, coefficient mask g U l x i) =
      item5CenteredContraction d mask Z e g S U l x := by
  simp only [window, coefficient, Finset.sum_sigma,
    item5CenteredContraction, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.sum_congr rfl
  intro h _
  exact Finset.sum_product Z _ _

end Item5CenteredUnmarkedAddress

/-- An actual unmarked field contraction address. -/
abbrev Item5UnmarkedFieldAddress (n : ℕ) (e : SourceWord) :=
  Σ d : Item5FieldColor n, Item5CenteredUnmarkedAddress d.datum.family e

namespace Item5UnmarkedFieldAddress

variable {D : KernelChart} {j n : ℕ} {e : SourceWord}

/-- Select the exact old field rows and their complete components for
an unchanged child or a carry-subtracted ratio mark. -/
noncomputable def window (D : KernelChart) (j : ℕ) (F : LatticeWindow)
    (x : Fin n → Pt) : Finset (Item5UnmarkedFieldAddress n e) :=
  ((F.self n).disjSum (F.branch n)).sigma fun (d : Item5FieldColor n) =>
    Item5CenteredUnmarkedAddress.window
      (F.internalAt (fun i : Fin d.datum.external => x (Fin.cast d.external_eq i)) d.datum.pairs)
      (Item5CenteredState.selection D j)

/-- The unmarked coefficient transports the retained degree by the
canonical field color equality. -/
noncomputable def coefficient (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (i : Item5UnmarkedFieldAddress n e) : ℂ :=
  i.2.coefficient i.1.datum.mask g.value (fun f _ => V.component H Γ f)
    (fun l => a (Fin.cast i.1.external_eq l)) (fun l => x (Fin.cast i.1.external_eq l))

/-- The module's ordinary and positive words use the same unmarked
field-address expansion. -/
theorem sum_window (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (g : JetKernelOneStepPairingData D.p)
    (F : LatticeWindow) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑ i ∈ window (e := e) D j F x, coefficient V H Γ g a x i) =
      V.unalternated H Γ F g e n a x := by
  classical
  simp only [window, Finset.sum_sigma, Finset.sum_disjSum, Item5CenteredState.unalternated]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    let d := i.val.datum
    let u := fun l : Fin d.external => a (Fin.cast i.property l)
    let z := fun l : Fin d.external => x (Fin.cast i.property l)
    exact Item5CenteredUnmarkedAddress.sum_window (d := d.family) (e := e) d.mask
      (F.internalAt z d.pairs) (Item5CenteredState.selection D j) g.value
      (fun f _ => V.component H Γ f) u z
  · apply Finset.sum_congr rfl
    intro i _
    let d := i.2.val
    let u := fun l : Fin d.external => a (Fin.cast i.2.property l)
    let z := fun l : Fin d.external => x (Fin.cast i.2.property l)
    exact Item5CenteredUnmarkedAddress.sum_window (d := d.family) (e := e) d.mask
      (F.internalAt z d.pairs) (Item5CenteredState.selection D j) g.value
      (fun f _ => V.component H Γ f) u z

end Item5UnmarkedFieldAddress

end TiltedIsing.Impl.RG.Packet3
