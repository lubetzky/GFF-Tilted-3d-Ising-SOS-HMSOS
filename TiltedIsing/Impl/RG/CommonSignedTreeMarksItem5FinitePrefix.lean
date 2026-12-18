-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteShell
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PrefixEndpoint

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import Mathlib.Tactic

/-! # Finite source prefixes with the fixed source-relative trim -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Finite choices of input position, Taylor leg, Taylor component and
output displacement in the actual bilinear sampler. -/
abbrev Item5SamplingWindow := Finset ((Fin 2 → Pt) × Fin 2 × Fin 2 × Pt)

/-- Restrict the production sampler to a finite set of Taylor rows.
The carried derivative coefficients retain their original positions. -/
noncomputable def item5FiniteBilinearTrim [JetSamplingKernel] (D : InfraredShellData)
    (k : ℕ) (Z : Item5SamplingWindow) (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) : ℂ := by
  classical
  exact carried K (m, x) +
    ∑ i ∈ Z, if taylorOutput i = (m, x) then taylorCoefficient D k K i else 0

/-- The same finite sampling rows are used on the two sides of the
difference. Linearity holds in every coefficient without any limit. -/
theorem item5_finiteBilinearTrim_sub [JetSamplingKernel] (D : InfraredShellData)
    (k : ℕ) (Z : Item5SamplingWindow)
    (K L : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
    item5FiniteBilinearTrim D k Z (fun a y => L a y - K a y) m x =
      item5FiniteBilinearTrim D k Z L m x - item5FiniteBilinearTrim D k Z K m x := by
  classical
  have hcarry : carried (fun a y => L a y - K a y) (m, x) =
      carried L (m, x) - carried K (m, x) := by
    by_cases hz : m = zeroWord <;> simp [carried, hz]
  have hrow (i : TaylorRow) :
      (if taylorOutput i = (m, x) then taylorCoefficient D k (fun a y => L a y - K a y) i
        else 0) =
      (if taylorOutput i = (m, x) then taylorCoefficient D k L i else 0) -
        (if taylorOutput i = (m, x) then taylorCoefficient D k K i else 0) := by
    by_cases hi : taylorOutput i = (m, x) <;> simp [hi, taylorCoefficient, sub_mul]
  simp only [item5FiniteBilinearTrim, hcarry, hrow, Finset.sum_sub_distrib]
  abel

/-- The finite trim changes only the source-relative bilinear
sector. Its exterior projection is the production projection. -/
@[expose] noncomputable def KernelChart.item5FiniteSourceTrim (D : KernelChart)
    (k : ℕ) (Z : Item5SamplingWindow) (e : CoefficientRgEdge) (K : Raw) : Raw :=
  let R := sourceBilinearAlternating (fun a =>
    @item5FiniteBilinearTrim D.sampler D.shell k Z (bilinear e K a))
  sourceRGRawAdd K (sourceRGRawSub (liftBilinear e R) (liftBilinear e (bilinear e K)))

/-- Source-only truncation of the prescribed prefix. The ordinary
coordinate is the production ordinary kernel at each visited shell.
The windows truncate the canonical positive-source Wick rows and
the Taylor rows of the fixed source trim. -/
noncomputable def Item5PrimitivePrefix.finiteSourcePrefix {D : KernelChart}
    (B : Item5PrimitivePrefix D) (F : ℕ → LatticeWindow)
    (Z : ℕ → Item5SamplingWindow) : ℕ → PosWord → Raw
  | 0 => B.initial
  | j + 1 => fun p =>
    let U := D.sourceInput (B.state j) (finiteSourcePrefix B F Z j) (B.source j)
    let K := item5FiniteOrderedField (F j) (B.paired j).value U (p.1 :: p.2)
    if p.2 = [] then D.item5FiniteSourceTrim (j + 1) (Z j) p.1 K else K

/-- When the cursor has visited every shell of the finite source prefix,
the switched evaluation is exactly the new finite source prefix. -/
theorem Item5PrimitivePrefix.replaceBefore_finiteSourcePrefix {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : ℕ → LatticeWindow) (Z : ℕ → Item5SamplingWindow)
    {t j : ℕ} (hj : j ≤ t) :
    (X.replaceBefore Y t).finiteSourcePrefix F Z j = Y.finiteSourcePrefix F Z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < t := Nat.lt_of_succ_le hj
    have hstate : (X.replaceBefore Y t).state j = Y.state j := by
      simp only [Item5PrimitivePrefix.state, X.replaceBefore_ordinaryPrefix Y h]
      congr 1
      funext i
      exact ite_eq_left (by have hi := i.isLt; omega)
    have hpair : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left h
    have hsource : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left h
    simp only [Item5PrimitivePrefix.finiteSourcePrefix, hstate, ih h.le, hpair, hsource]

/-- The chronological telescope holds on the finite source prefix for
every choice of the two window sequences. -/
theorem Item5PrimitivePrefix.finiteSourcePrefix_sub_eq_telescope {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : ℕ → LatticeWindow) (Z : ℕ → Item5SamplingWindow)
    (j : ℕ) (word : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Y.finiteSourcePrefix F Z (j + 1) word n a x - X.finiteSourcePrefix F Z (j + 1) word n a x =
      ((X.replaceBefore Y 0).finiteSourcePrefix F Z (j + 1) word n a x -
        X.finiteSourcePrefix F Z (j + 1) word n a x) +
      ∑ t ∈ Finset.range (j + 1),
        ((X.replaceBefore Y (t + 1)).finiteSourcePrefix F Z (j + 1) word n a x -
          (X.replaceBefore Y t).finiteSourcePrefix F Z (j + 1) word n a x) := by
  have h := X.replaceBefore_telescope Y j (fun B => B.finiteSourcePrefix F Z (j + 1) word n a x)
  simpa only [X.replaceBefore_finiteSourcePrefix Y F Z le_rfl] using h

end TiltedIsing.Impl.RG.Packet3
