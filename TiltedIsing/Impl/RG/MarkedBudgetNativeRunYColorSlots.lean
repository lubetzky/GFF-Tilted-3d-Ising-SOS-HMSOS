-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorAllocation
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore

/-! # Field and vacuum consumers of the colour pairing -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The colour pairing and disc masses identify every signed vacuum
allocation, with the complete contraction on the original occurrences. -/
theorem p8YSlotReplacementAt_of_colorInvariant (j : ℕ)
    {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j)) :
    P8YSlotReplacementAt (T := T) j := by
  classical
  unfold P8YSlotReplacementAt
  dsimp only
  intro m e r c o
  let ok (i : Fin (r+1)) (t : Fin (c.family.words i).length) (l : Fin 4) :=
    l.val % 2 = 0 ↔ c.color i (Fin.cast (c.length i) t) = true
  have hlen (i : Fin (r+1)) : 2 ≤ (c.family.words i).length := by rw [c.length]; omega
  have heven (i : Fin (r+1)) : Even (c.family.words i).length := (c.length i).symm ▸ c.even i
  refine p8YColorAllocation_read_eq_of_occurrences T j H hs hρ hI hK hV
    e c.family o hlen heven c.mask ok (fun _ _ => Iff.rfl)
    (sourceRGVacuumContraction (sourceRGPairing T.native T.shells j) (r+1) c) ?_
  intro i pin M U V hPair hMass
  unfold sourceRGVacuumContraction
  exact sourceRGRawVacuumOccurrence_eq_of_adapted_tests T.native T.shells j H c.vacuum
    c.family c.arity_pos heven i pin c.mask M U V hPair hMass

/-- The identical signed allocation also agrees on adapted external fields
at the next scale. Only the colour mask of each child is used. -/
theorem p8YFieldAllocation_tested_eq_of_colorInvariant (j : ℕ)
    {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m r : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (c : JetKernelOneStepColorDatum (r+1)) (o : Fin (List.ofFn e).length → Fin (r+1))
    (φ : JetLowFamily Real.pi c.external)
    (hφ : ∀ t b, ∀ᵐ p ∂(φ t b).spectralMeasure, p ∈ jetAdaptedLowRegion T.native (j+1)) :
    let g := sourceRGPairing T.native T.shells j
    let B := (packet8NativeRunYPhysical T).toPrimitive
    (∑ α : Fin c.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g (r+1) c
          (fun i => B.sourcePrepared j (subword (List.ofFn e) o i)) c.external α x *
        ∏ t, φ.jetValue t (α t) (x t)) =
    ∑ α : Fin c.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g (r+1) c
          (fun i n b y => T.signedLatticeReadout j n b y (subword (List.ofFn e) o i).get)
          c.external α x * ∏ t, φ.jetValue t (α t) (x t) := by
  classical
  intro g B
  let ok (i : Fin (r+1)) (t : Fin (c.family.words i).length) (l : Fin 4) :=
    l.val % 2 = 0 ↔ c.color i (Fin.cast (c.length i) t) = true
  have hlen (i : Fin (r+1)) : 2 ≤ (c.family.words i).length := by rw [c.length]; omega
  have heven (i : Fin (r+1)) : Even (c.family.words i).length := (c.length i).symm ▸ c.even i
  let read (K : Fin (r+1) → SourceRGRawKernel) :=
    ∑ α : Fin c.external → JetLeg, ∑' x,
      jetKernelOneStepAlternatingContraction c.family g.value
        (sourceRGRawMaskedInput c.family c.mask K) α x * ∏ t, φ.jetValue t (α t) (x t)
  have hread (K : Fin (r+1) → SourceRGRawKernel)
      (α : Fin c.external → JetLeg) (x : Fin c.external → ℤ × ℤ) :
      sourceRGRawColorContraction g (r+1) c K c.external α x =
        jetKernelOneStepAlternatingContraction c.family g.value
          (sourceRGRawMaskedInput c.family c.mask K) α x := by
    change sourceRGRawSector
      (jetKernelOneStepAlternatingContraction (q := c.pairs) (n := c.external)
        c.family g.value (sourceRGRawMaskedInput c.family c.mask K)) c.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    rfl
  simp_rw [hread]
  refine p8YColorAllocation_read_eq_of_occurrences T j H hs hρ hI hK hV
    e c.family o hlen heven c.mask ok (fun _ _ => Iff.rfl) read ?_
  intro i pin M U V hPair hMass
  exact sourceRGRawFieldOccurrence_tested_eq_of_adapted_tests T.native T.shells j H
    c.nonconstant c.family c.arity_pos heven i pin c.mask M U V φ hφ hPair hMass

end TiltedIsing.Impl.RG
