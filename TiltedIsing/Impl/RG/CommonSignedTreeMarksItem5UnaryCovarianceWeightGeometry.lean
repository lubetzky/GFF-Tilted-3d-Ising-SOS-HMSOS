-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceGeometry

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryForward
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction

/-! # Restore the weight of an actual unary cofactor column -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UnaryCofactorProbeLabel

open Item5CenteredAddress

variable {D : KernelChart} {m : ℕ}

private theorem slotLegs_comp_cast {p q : Item5RemainderSlot} (h : p = q)
    {n : ℕ} (hn : n = p.degree) :
    p.legs ∘ Fin.cast hn = q.legs ∘ Fin.cast (hn.trans (congrArg Item5RemainderSlot.degree h)) := by
  subst q
  rfl

private theorem slotPositions_comp_cast {p q : Item5RemainderSlot} (h : p = q)
    {n : ℕ} (hn : n = p.degree) :
    p.positions ∘ Fin.cast hn =
      q.positions ∘ Fin.cast (hn.trans (congrArg Item5RemainderSlot.degree h)) := by
  subst q
  rfl

/-- At the restored anchor the outgoing probe and its normalized
predecessor have exactly the joined weights of the actual cofactor row.
The reciprocal exterior factorial remains outside these weights. -/
theorem weight_eq_restored (k : Item5UnaryCofactorProbeLabel D m)
    (κ b s t : ℝ) (u : Pt) :
    let r := k.1
    let π := k.2.1
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    let d := k.2.2.color
    let n := d.datum.external
    let N := d.1 + 2
    let l := p.legs ∘ Fin.cast k.2.2.degree_eq
    let x := p.positions ∘ Fin.cast k.2.2.degree_eq
    let x' := fun i => x i + u
    let a := (translateWord u) k.2.2.address.2
    let e := p.word.map (item5TranslateSource u)
    let R := a.childSlot l x' 0
    let q := k.exterior.1.predecessor
    r.weight κ b s t u =
      ENNReal.ofReal ((b ^ n * t ^ (-engineeringDimension n e.length) / n.factorial) *
        (t ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x' (anchor ∘ e.get)))))) ∧
    q.weight κ b s s u =
      ENNReal.ofReal ((b ^ N * s ^ (-engineeringDimension N e.length) / N.factorial) *
        (s ^ jetWordOrder R.legs *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s
            (Fin.append R.positions (anchor ∘ R.word.get)))))) := by
  intro r π p d n N l x x' a e R q
  let hd : d.datum.external = r.1 + 2 := k.exterior.1.degree_eq
  let π₀ : Equiv.Perm (Fin (r.1 + 2)) := k.exterior.1.parentPermutation
  have hπ : π₀ = π := k.exterior_parentPermutation
  let hslot := r.exteriorProbe_atAnchor_zero_slot D π
  have hlegs : l = (r.2.2 ∘ π) ∘ Fin.cast hd := slotLegs_comp_cast hslot k.2.2.degree_eq
  have hpos : x = (r.2.1.1 ∘ π) ∘ Fin.cast hd := slotPositions_comp_cast hslot k.2.2.degree_eq
  have hR₀ := k.exterior_predecessor
  have hR₁ := k.2.2.address.2.childSlot_translateWord u l x 0
  have hR : q.atAnchor u = R :=
    ((q.atAnchor_eq_translate_zero u).trans (congrArg (fun q : Item5RemainderSlot => q.translateSources u) hR₀)).trans hR₁.symm
  have hword : (q.atAnchor u).word = e :=
    (congrArg Item5RemainderSlot.word hR).trans (subword_fin_one _ _ _)
  constructor
  · let child := q.atAnchor u
    let ret := item5PositiveUnaryRetained d child.legs child.positions
    have hret := (r.unaryInput_recovers_label d hd π₀ u k.2.2.channel k.2.2.centers).2
    have hret' : ret = fun i => (l i, x' i) := by
      refine hret.trans ?_
      funext i
      apply Prod.ext
      · change r.2.2 (π₀ (Fin.cast hd i)) = l i
        have hi := congrArg (fun σ : Equiv.Perm (Fin (r.1 + 2)) => σ (Fin.cast hd i)) hπ
        exact (congrArg r.2.2 hi).trans (congrFun hlegs i).symm
      · change r.2.1.1 (π₀ (Fin.cast hd i)) + (u - 0) = x i + u
        rw [sub_zero]
        have hi := congrArg (fun σ : Equiv.Perm (Fin (r.1 + 2)) => σ (Fin.cast hd i)) hπ
        exact congrArg (· + u) ((congrArg r.2.1.1 hi).trans (congrFun hpos i).symm)
    have hW := r.weight_eq_unaryExterior d hd π₀ k.2.2.centers κ b s t u
    change _ = ENNReal.ofReal ((b ^ n * t ^ (-engineeringDimension n child.word.length) / n.factorial) *
      (t ^ jetWordOrder (Prod.fst ∘ ret) *
        Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append (Prod.snd ∘ ret) (anchor ∘ child.word.get)))))) at hW
    rw [hret', hword] at hW
    exact hW
  · let mass (c : Item5RemainderSlot) :=
      ENNReal.ofReal ((b ^ N * s ^ (-engineeringDimension N e.length) / N.factorial) *
        (s ^ jetWordOrder c.legs *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s
            (Fin.append c.positions (anchor ∘ c.word.get))))))
    have hw := Item5PositiveUnaryColumnIndex.weight_atAnchor_eq q κ b s u
    change _ = ENNReal.ofReal ((b ^ N * s ^ (-engineeringDimension N (q.atAnchor u).word.length) /
      N.factorial) * (s ^ jetWordOrder (q.atAnchor u).legs *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s
          (Fin.append (q.atAnchor u).positions (anchor ∘ (q.atAnchor u).word.get)))))) at hw
    have hw' : q.weight κ b s s u = mass (q.atAnchor u) := by
      unfold mass
      rw [← congrArg List.length hword]
      exact hw
    exact hw'.trans (congrArg mass hR)

end TiltedIsing.Impl.RG.Packet3.Item5UnaryCofactorProbeLabel
