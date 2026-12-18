-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionEnvelopeAssembly

import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Summability at each actual ordinary production color -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- At a positive sine shell, the ordinary remainder norm and primitive
shell estimates give absolute summability of every selected displaced
component row. One retained field pins the complete color, for any
arity and every choice of ordered labels. -/
theorem summable_ordinaryRawWickLabel_sine_of_joinedNorm
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ) (hj : j ≠ 0) (hD : D.loc = .sine)
    {n : ℕ} (d : Item5FieldColor (n + 1))
    {κ b c₁ cΓ R : ℝ}
    (S : SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤) :
    let c := d.datum
    let H : Hist j := fun k => B.history k.val
    let V := B.centeredProductionState j
    ∀ (h : ChannelIx c.family) (α : Fin (c.pairs + c.pairs + c.external) → JetLeg)
      (x : Fin c.external → Pt)
      (a : (i : Fin (d.siblings + 1)) → i ∈ Finset.univ → Item5InputComponent),
      Summable (item5RawWickLabelRow h c.mask
        (fun i => (V.component H (B.source j) [] (a i (Finset.mem_univ i))).displacedRaw D.p)
        (B.paired j).value α x) := by
  intro c H V h α x a
  let pin : Fin c.external := Fin.cast d.external_eq.symm 0
  obtain ⟨root, pivot, hpin⟩ := c.retained_pivot_exists pin
  let K (i : Fin (d.siblings + 1)) :=
    (V.component H (B.source j) [] (a i (Finset.mem_univ i))).displacedRaw D.p
  have hslice (i : Fin (d.siblings + 1)) : Item5FieldSliceMajorized (K i) (c.family.words i).length
      (pivot i) := by
    have hdegree : 2 ≤ (c.family.words i).length := by rw [c.length]; omega
    exact V.sineEmptyFieldSlice_of_joinedNorm H (B.source j) hD hj _ hdegree (pivot i) hκ hb hO
  choose A hAs hA hK using hslice
  exact item5_rawWickLabel_summable_of_uniformChildren S hκ c.family h c.mask K α x
    pin root pivot hpin A hA hAs hK

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
