-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceWeightGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceWeights

/-! # Normalize the scalar of an original unary cofactor row -/

public section

open scoped ENNReal
open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5UnaryCofactorProbeLabel

open Item5CenteredAddress

variable {D : KernelChart} {m : ℕ}

private theorem legs_eq_cast {p q : Item5RemainderSlot} (h : p = q) :
    p.legs = q.legs ∘ Fin.cast (congrArg Item5RemainderSlot.degree h) := by
  subst q
  rfl

/-- The actual unary cofactor scalar and normalization of the unique
recursive request cost the normalized exterior column price. This
comparison includes the mask on the original recursive request. -/
theorem weightedScalar_le_of_budget (k : Item5UnaryCofactorProbeLabel D m)
    (X Y : Item5PrescribedExpansion D) (j : ℕ) (u : Pt)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity) :
    let r := k.1
    let π := k.2.1
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    let c := k.2.2.color
    let s := infraredScale D.shell j
    let ζ := 1 + (Y.history j).2
    let l := p.legs ∘ Fin.cast k.2.2.degree_eq
    let x := p.positions ∘ Fin.cast k.2.2.degree_eq
    let x' := fun i => x i + u
    let v := k.2.2.address.2
    let a := (translateWord u) v
    let R := v.childSlot l x 0
    let norm := if c.datum.mask 0 R.legs then ζ⁻¹ ^ (R.degree / 2) else 0
    let q := k.exterior.1.predecessor
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let factor := a.wickFactor (D := D) H K (X.source j) (Y.source j)
      c.datum.mask (X.toPrimitive.paired j).value (Y.toPrimitive.paired j).value l x'
    r.weight κ b s (s / 2) u * (‖factor‖ₑ * ‖norm‖ₑ) ≤
      (if c.datum.mask 0 (q.2.2 ∘ Fin.cast (c.datum.length 0)) then
        ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c (m + 1) ζ b (U * cΓ / ‖ζ‖)
       else 0) * q.weight κ b s s u := by
  intro r π p c s ζ l x x' v a R norm q H K factor
  have hR : q.atAnchor 0 = R := k.exterior_predecessor
  have hlegs : R.legs = q.2.2 ∘ Fin.cast (c.datum.length 0) := legs_eq_cast hR.symm
  have hmask :
      c.datum.mask 0 R.legs = c.datum.mask 0 (q.2.2 ∘ Fin.cast (c.datum.length 0)) :=
    congrArg (c.datum.mask 0) hlegs
  by_cases hm : c.datum.mask 0 R.legs
  · have hm' : c.datum.mask 0 (q.2.2 ∘ Fin.cast (c.datum.length 0)) := hmask ▸ hm
    have hnorm : norm = ζ⁻¹ ^ (R.degree / 2) := ite_eq_left hm
    have hreg : a.2.2.2.1 0 (Finset.mem_univ 0) = .regular := rfl
    have hmark : a.2.2.2.2 = .inr (.inr k.2.2.cofactor) := rfl
    have hmW := a.weighted_wickFactor_unaryCovariance_le_of_budget X Y j hκ hb hX hY hXY
      hζX hζY hd hM hΓ hU hUX hUY hact c l x' hreg k.2.2.cofactor.1 k.2.2.cofactor.2 hmark
    let e := p.word.map (item5TranslateSource u)
    have hlen : e.length = m + 1 := by
      have hpWord := congrArg Item5RemainderSlot.word (r.exteriorProbe_atAnchor_zero_slot D π)
      change p.word = (r.atAnchor 0).word at hpWord
      have hlen₀ : (r.atAnchor 0).word.length = m + 1 := List.length_ofFn
      have hmap : e.length = p.word.length := List.length_map (item5TranslateSource u)
      exact hmap.trans ((congrArg List.length hpWord).trans hlen₀)
    let W := r.weight κ b s (s / 2) u
    let V := q.weight κ b s s u
    let C (m : ℕ) := ENNReal.ofReal activity *
      item5PositiveUnaryColumnWeight c m ζ b (U * cΓ / ‖ζ‖)
    have hW := (k.weight_eq_restored κ b s (s / 2) u).1
    have hV := (k.weight_eq_restored κ b s (s / 2) u).2
    have merge {W V A B f z : ENNReal} {L : ℕ → ENNReal} {n m : ℕ}
        (hW : W = A) (hV : V = B) (h : A * (f * z) ≤ L n * B) (hn : n = m) :
        W * (f * z) ≤ L m * V := by
      rw [hW, hV, ← hn]
      exact h
    rw [ite_eq_left hm', hnorm]
    have hf : W * (‖factor‖ₑ * ‖ζ⁻¹ ^ (R.degree / 2)‖ₑ) ≤ C (m + 1) * V := by
      exact merge (L := C) hW hV hmW hlen
    exact hf
  · have hm' : ¬ c.datum.mask 0 (q.2.2 ∘ Fin.cast (c.datum.length 0)) :=
      fun h => hm (hmask.symm ▸ h)
    have hnorm : norm = 0 := ite_eq_right hm
    rw [ite_eq_right hm', hnorm, enorm_zero, mul_zero, mul_zero, zero_mul]

end TiltedIsing.Impl.RG.Packet3.Item5UnaryCofactorProbeLabel
