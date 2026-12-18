-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeStepLattice

/-! # Finite signed source shells with the production colour masks -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The finite contribution of a fixed complete datum and compatible
history. The inputs already include their colour masks. -/
@[expose] noncomputable def item5FiniteSourceChannel {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (ix : ChannelIx a)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  item5FiniteSourceRow a Z e (fun f z β y =>
    let pos := jetKernelOneStepOccurrences z β y
    decoratedChannel a ix.1.val ix.2.val (fun _ _ => jetKernelOneStepCovariance g z)
      (fun _ _ i => K (subword e f i) i (fun k => (pos ((a.words i).get k)).1)
        (fun k => (pos ((a.words i).get k)).2)) .none) α x

/-- The signed finite difference at the same datum, Wick history and
allocation. Every physical source word slot belongs to its original
allocated child on both sides. -/
noncomputable def item5FiniteSourceChannelChange {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (ix : ChannelIx a)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K K' : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  item5FiniteSourceRow a Z e (fun f z β y =>
    let pos := jetKernelOneStepOccurrences z β y
    let child (L : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
        (Fin (a.words i).length → Pt) → ℂ) (i : Fin (s + 1)) :=
      L (subword e f i) i (fun k => (pos ((a.words i).get k)).1)
        (fun k => (pos ((a.words i).get k)).2)
    (a.wickSign * (contractionHistorySign ix.2.val : ℂ)) *
      (∫ u in Set.Icc (fun _ : ix.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickDifference a ix u (jetKernelOneStepCovariance g z)
          (jetKernelOneStepCovariance g' z) (child K) (child K')) *
      (monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))) α x

/-- The finite complete contraction telescopes over the very histories
that reassemble its unmarked cumulative value. -/
theorem item5_finiteSourceContraction_sub {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K K' : SourceWord → (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    item5FiniteSourceContraction a Z e g' K' α x -
        item5FiniteSourceContraction a Z e g K α x =
      ∑ ix : ChannelIx a, item5FiniteSourceChannelChange a ix Z e g g' K K' α x := by
  rw [item5_finiteSourceContraction_eq_sum_rows a heven,
    item5_finiteSourceContraction_eq_sum_rows a heven, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ix _
  exact item5_finiteSourceRow_sub_eq_telescope a ix Z e g g' K K' α x

/-- The masked field-bearing datum on the exact placements of a finite
lattice window. Its source slots use the original subword assignments. -/
noncomputable def item5FiniteColor {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1))
    (F : LatticeWindow) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : SourceWord → Raw) (e : SourceWord) (α : Fin d.external → JetLeg)
    (x : Fin d.external → Pt) : ℂ :=
  item5FiniteSourceContraction d.family (F.internalAt x d.pairs) e g
    (fun w => sourceRGRawMaskedInput d.family d.mask (fun _ => U w)) α x

/-- The field-free analogue, with the same empty-word pin as
`markedVacuum` and `connectedScalar`. -/
noncomputable def item5FiniteVacuum {s : ℕ} (d : SourceRGVacuumColorDatum (s + 1))
    (F : LatticeWindow) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : SourceWord → Raw) (e : SourceWord) : ℂ :=
  item5FiniteSourceContraction d.family (F.internal (vacuumPairs d)) e g
    (fun w => sourceRGRawMaskedInput d.family d.mask
      (fun i => if e = [] ∧ i.val = 0 then pin (U w) else U w))
    (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)

/-- The field-bearing difference uses the same complete label and the
same finite placement window on both sides. -/
theorem item5_finiteColor_sub {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1))
    (F : LatticeWindow) (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Raw) (e : SourceWord) (α : Fin d.external → JetLeg)
    (x : Fin d.external → Pt) :
    item5FiniteColor d F g' U' e α x - item5FiniteColor d F g U e α x =
      ∑ ix : ChannelIx d.family, item5FiniteSourceChannelChange d.family ix
        (F.internalAt x d.pairs) e g g'
        (fun w => sourceRGRawMaskedInput d.family d.mask (fun _ => U w))
        (fun w => sourceRGRawMaskedInput d.family d.mask (fun _ => U' w)) α x := by
  apply item5_finiteSourceContraction_sub
  intro i
  rw [d.length]
  exact d.even i

/-- The same signed telescope reassembles the canonical field-free
datum, including the pin on an empty source word. -/
theorem item5_finiteVacuum_sub {s : ℕ} (d : SourceRGVacuumColorDatum (s + 1))
    (F : LatticeWindow) (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Raw) (e : SourceWord) :
    let masked (V : SourceWord → Raw) (w : SourceWord) :=
      sourceRGRawMaskedInput d.family d.mask
        (fun i => if e = [] ∧ i.val = 0 then pin (V w) else V w)
    item5FiniteVacuum d F g' U' e - item5FiniteVacuum d F g U e =
      ∑ ix : ChannelIx d.family, item5FiniteSourceChannelChange d.family ix
        (F.internal (vacuumPairs d)) e g g' (masked U) (masked U')
        (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0) := by
  intro masked
  apply item5_finiteSourceContraction_sub
  intro i
  rw [d.length]
  exact d.even i

/-- The finite source step uses the same separate no-contraction,
self-contraction and branching addresses as `orderedField`. -/
noncomputable def item5FiniteOrderedField (F : LatticeWindow)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Raw) (e : SourceWord) : Raw :=
  fun n a x => U e n a x +
    (∑ d ∈ F.self n, item5FiniteColor d.val.datum F g U e
      (fun i => a (Fin.cast d.property i)) (fun i => x (Fin.cast d.property i))) +
    ∑ d ∈ F.branch n, item5FiniteColor d.2.val F g U e
      (fun i => a (Fin.cast d.2.property i)) (fun i => x (Fin.cast d.2.property i))

/-- Vacuum rows are summed separately on the same lattice window. -/
noncomputable def item5FiniteConnectedScalar (F : LatticeWindow)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Raw) (e : SourceWord) : ℂ :=
  ∑ d ∈ F.vacuum, item5FiniteVacuum d.2 F g U e

end TiltedIsing.Impl.RG.Packet3
