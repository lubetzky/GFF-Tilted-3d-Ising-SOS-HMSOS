-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedRow

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteShell
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import all TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # Selected child contexts for the finite chronological telescope -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Full input coefficient read by an allocated occurrence. In particular,
an empty word refers to the simultaneous ordinary prefix. -/
structure Item5Coefficient where
  word : SourceWord
  degree : ℕ
  label : Fin degree → JetLeg
  sites : Fin degree → Pt

/-- Read the coefficient with the original ordered slots. -/
def Item5Coefficient.read (i : Item5Coefficient) (U : SourceWord → Raw) : ℂ :=
  U i.word i.degree i.label i.sites

/-- The child address at a complete occurrence label and allocation. -/
def item5AllocatedCoefficient {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (e : SourceWord) (owner : Fin e.length → Fin r) (z : Fin (q + q + n) → JetLeg × Pt)
    (i : Fin r) : Item5Coefficient :=
  ⟨subword e owner i, (a.words i).length,
    fun l => (z ((a.words i).get l)).1, fun l => (z ((a.words i).get l)).2⟩

/-- The unchanged children are chosen by their slot order. The selected
slot is replaced by the next recursive coefficient. The Wick factor
already includes the two signs and integration over the same cube. -/
noncomputable def item5InheritedChannel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (ix : ChannelIx a) (C : Matrix (Fin q) (Fin q) ℂ)
    (K K' H : Fin (r + 1) → ℂ) (i : Fin (r + 1)) : ℂ :=
  ((∏ l ∈ Finset.univ.erase i, if l < i then K' l else K l) *
    decoratedChannel a ix.1.val ix.2.val (fun _ _ => C) (fun _ _ _ => 1) .none) * H i

/-- A fixed covariance changes only the child occurrences. The
coefficient in the selected slot can be replaced by its next
recursive signed sum. -/
theorem item5_decoratedChannel_sub_eq_inherited {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (ix : ChannelIx a) (C : Matrix (Fin q) (Fin q) ℂ)
    (K K' : Fin (r + 1) → ℂ) :
    decoratedChannel a ix.1.val ix.2.val (fun _ _ => C) (fun _ _ => K') .none -
      decoratedChannel a ix.1.val ix.2.val (fun _ _ => C) (fun _ _ => K) .none =
    ∑ i, item5InheritedChannel a ix C K K' (fun i => K' i - K i) i := by
  simp only [item5InheritedChannel, item5_channel_none_eq_bbf, Finset.prod_const_one, one_mul,
    ← sub_mul, item5_product_sub_eq K K', Finset.sum_mul, item5ProductMark]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Signed transport on a finite complete datum, with a slot for the
inherited coefficient. The prepared values retain their original
ordered subwords and field occurrences. -/
noncomputable def item5FiniteInheritedRows {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' H : SourceWord → (i : Fin (r + 1)) →
      (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  ∑ ix : ChannelIx a,
    item5FiniteSourceRow a Z e (fun owner z β y =>
      let pos := jetKernelOneStepOccurrences z β y
      let read (V : SourceWord → (i : Fin (r + 1)) →
          (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) → ℂ)
          (i : Fin (r + 1)) :=
        V (subword e owner i) i (fun k => (pos ((a.words i).get k)).1)
          (fun k => (pos ((a.words i).get k)).2)
      ∑ i, item5InheritedChannel a ix (jetKernelOneStepCovariance g z)
        (read U) (read U') (read H) i) α x

/-- The common-covariance difference of the complete finite datum
descends into the selected coefficient in each signed Wick row. -/
theorem item5_finiteSourceContraction_sub_eq_inherited {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (he : ∀ i, Even (a.words i).length)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → (i : Fin (r + 1)) →
      (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    item5FiniteSourceContraction a Z e g U' α x - item5FiniteSourceContraction a Z e g U α x =
      item5FiniteInheritedRows a Z e g U U' (fun w i l y => U' w i l y - U w i l y) α x := by
  rw [item5_finiteSourceContraction_eq_sum_rows _ he,
    item5_finiteSourceContraction_eq_sum_rows _ he, ← Finset.sum_sub_distrib]
  unfold item5FiniteInheritedRows
  apply Finset.sum_congr rfl
  intro ix _
  rw [item5_finiteSourceRow_sub]
  congr 1
  funext owner z β y
  exact item5_decoratedChannel_sub_eq_inherited _ _ _ _ _

private theorem item5_finiteSourceContraction_sub_eq_inherited_masked {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (he : ∀ i, Even (a.words i).length)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U U' : SourceWord → Raw) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let masked (V : SourceWord → Raw) (w : SourceWord) :=
      sourceRGRawMaskedInput a mask (fun _ => V w)
    item5FiniteSourceContraction a Z e g (masked U') α x -
        item5FiniteSourceContraction a Z e g (masked U) α x =
      item5FiniteInheritedRows a Z e g (masked U) (masked U') (masked (item5Difference U' U)) α x := by
  intro masked
  rw [item5_finiteSourceContraction_sub_eq_inherited a he]
  congr 1
  funext w i l y
  simp only [masked, sourceRGRawMaskedInput, item5Difference]
  split <;> simp

/-- Inherited complete colour rows at the same lattice window. The
original mask is applied on each child's complete field label. -/
noncomputable def item5FiniteInheritedColor {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (F : LatticeWindow) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' H : SourceWord → Raw) (e : SourceWord)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) : ℂ :=
  let masked (V : SourceWord → Raw) (w : SourceWord) :=
    sourceRGRawMaskedInput d.family d.mask (fun _ => V w)
  item5FiniteInheritedRows d.family (F.internalAt x d.pairs) e g (masked U) (masked U')
    (masked H) α x

/-- On the same canonical colour rows, the actual inherited Wick terms
are the finite transport applied to the difference of the prepared
coefficients at their selected recursive addresses. -/
theorem item5_finiteColor_sub_eq_inherited {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1))
    (F : LatticeWindow) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Raw) (e : SourceWord)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    item5FiniteColor d F g U' e α x - item5FiniteColor d F g U e α x =
      item5FiniteInheritedColor d F g U U' (item5Difference U' U) e α x := by
  unfold item5FiniteColor item5FiniteInheritedColor
  apply item5_finiteSourceContraction_sub_eq_inherited_masked
  intro i
  rw [d.length]
  exact d.even i

/-- One inherited shell of the simultaneous ordinary and sourced
recursion, including the pairless carry. -/
noncomputable def item5FiniteInheritedField (F : LatticeWindow)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' H : SourceWord → Raw) (e : SourceWord) : Raw :=
  fun n a x => H e n a x +
    (∑ d ∈ F.self n, item5FiniteInheritedColor d.val.datum F g U U' H e
      (fun i => a (Fin.cast d.property i)) (fun i => x (Fin.cast d.property i))) +
    ∑ d ∈ F.branch n, item5FiniteInheritedColor d.2.val F g U U' H e
      (fun i => a (Fin.cast d.2.property i)) (fun i => x (Fin.cast d.2.property i))

/-- The finite field change has exactly its carry, unary and branching
contexts at an inherited shell. -/
theorem item5_finiteOrderedField_sub_eq_inherited (F : LatticeWindow)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Raw) (e : SourceWord) :
    sourceRGRawSub (item5FiniteOrderedField F g U' e) (item5FiniteOrderedField F g U e) =
      item5FiniteInheritedField F g U U' (item5Difference U' U) e := by
  funext n a x
  simp only [sourceRGRawSub, item5FiniteOrderedField, item5FiniteInheritedField,
    ← item5_finiteColor_sub_eq_inherited, Finset.sum_sub_distrib, item5Difference]
  abel

end TiltedIsing.Impl.RG.Packet3
