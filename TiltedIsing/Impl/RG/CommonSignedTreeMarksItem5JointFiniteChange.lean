-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointFinitePrefix

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteShell
import Mathlib.Tactic

/-! # Signed changes on the recursive simultaneous cutoff -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Signed contribution of one selected complete colour and history,
with the allocations read on the original ordered subwords. -/
noncomputable def item5FiniteColorChange {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1))
    (F : LatticeWindow) (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Raw) (e : SourceWord) (a : Fin d.external → JetLeg)
    (x : Fin d.external → Pt) : ℂ :=
  ∑ ix : ChannelIx d.family, item5FiniteSourceChannelChange d.family ix
    (F.internalAt x d.pairs) e g g'
    (fun w => sourceRGRawMaskedInput d.family d.mask (fun _ => U w))
    (fun w => sourceRGRawMaskedInput d.family d.mask (fun _ => U' w)) a x

/-- This difference uses one carry, the self indices and the branching
indices of the actual finite field evaluator. All contractions in the
last two sums are replaced by the signed per-history change. -/
noncomputable def item5FiniteFieldChange (F : LatticeWindow)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Raw) (e : SourceWord) : Raw :=
  fun n a x => U' e n a x - U e n a x +
    (∑ d ∈ F.self n, item5FiniteColorChange d.val.datum F g g' U U' e
      (fun i => a (Fin.cast d.property i)) (fun i => x (Fin.cast d.property i))) +
    ∑ d ∈ F.branch n, item5FiniteColorChange d.2.val F g g' U U' e
      (fun i => a (Fin.cast d.2.property i)) (fun i => x (Fin.cast d.2.property i))

/-- The change on the canonical finite shell is exact before applying
either fixed projection. This also applies to the ordinary word. -/
theorem item5_finiteOrderedField_sub_eq_change (F : LatticeWindow)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U U' : SourceWord → Raw)
    (e : SourceWord) :
    sourceRGRawSub (item5FiniteOrderedField F g' U' e) (item5FiniteOrderedField F g U e) =
      item5FiniteFieldChange F g g' U U' e := by
  funext n a x
  simp only [sourceRGRawSub, item5FiniteOrderedField, item5FiniteFieldChange,
    item5FiniteColorChange, ← item5_finiteColor_sub, Finset.sum_sub_distrib]
  abel

/-- The field-free change shares the degree and placement window and
does not introduce an ordinary vacuum term in the sourced recursion. -/
theorem item5_finiteConnectedScalar_sub_eq_rows (F : LatticeWindow)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U U' : SourceWord → Raw)
    (e : SourceWord) :
    item5FiniteConnectedScalar F g' U' e - item5FiniteConnectedScalar F g U e =
      ∑ d ∈ F.vacuum, ∑ ix : ChannelIx d.2.family,
        item5FiniteSourceChannelChange d.2.family ix (F.internal (vacuumPairs d.2)) e g g'
          (fun w => sourceRGRawMaskedInput d.2.family d.2.mask
            (fun i => if e = [] ∧ i.val = 0 then pin (U w) else U w))
          (fun w => sourceRGRawMaskedInput d.2.family d.2.mask
            (fun i => if e = [] ∧ i.val = 0 then pin (U' w) else U' w))
          (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0) := by
  simp only [item5FiniteConnectedScalar, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  exact item5_finiteVacuum_sub d.2 F g g' U U' e

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The selected finite shell change evaluated on the recursively
prepared inputs. The singleton is sent through the fixed source trim. -/
noncomputable def jointFiniteChange (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (p : PosWord) : Raw :=
  let C := item5FiniteFieldChange (F.lattice j) (X.paired j).value (Y.paired j).value
    (X.jointFiniteInput F j) (Y.jointFiniteInput F j) (p.1 :: p.2)
  if p.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) p.1 C else C

/-- At every depth the signed recursive difference is the Wick
telescope on the same canonical shell and fixed trim. -/
theorem jointFiniteSource_succ_sub_eq_change (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (p : PosWord) :
    sourceRGRawSub (Y.jointFiniteSource F (j + 1) p) (X.jointFiniteSource F (j + 1) p) =
      X.jointFiniteChange Y F j p := by
  by_cases hp : p.2 = []
  · simp only [jointFiniteSource, jointFiniteInput, jointFiniteChange, hp, ite_true]
    rw [← D.item5_finiteSourceTrim_sub, item5_finiteOrderedField_sub_eq_change]
  · simp only [jointFiniteSource, jointFiniteInput, jointFiniteChange, hp, ite_false,
      item5_finiteOrderedField_sub_eq_change]

/-- Chronological source changes are sums of the signed Wick changes at
the terminal shell, with each earlier change entering through the
recursively allocated children. -/
theorem jointFiniteSource_sub_eq_sum_changes (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (p : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Y.jointFiniteSource F (j + 1) p n a x - X.jointFiniteSource F (j + 1) p n a x =
      X.jointFiniteChange (X.replaceBefore Y 0) F j p n a x +
      ∑ t ∈ Finset.range (j + 1),
        (X.replaceBefore Y t).jointFiniteChange (X.replaceBefore Y (t + 1)) F j p n a x := by
  have h (A B : Item5PrimitivePrefix D) :
      B.jointFiniteSource F (j + 1) p n a x - A.jointFiniteSource F (j + 1) p n a x =
        A.jointFiniteChange B F j p n a x :=
    congrFun (congrFun (congrFun (A.jointFiniteSource_succ_sub_eq_change B F j p) n) a) x
  rw [X.jointFiniteSource_sub_eq_telescope Y F j p n a x, h X]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => h _ _)

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
