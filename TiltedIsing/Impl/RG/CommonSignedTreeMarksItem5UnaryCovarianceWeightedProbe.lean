-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceNormalized

/-! # A normalized bound for each original weighted cofactor occurrence -/

public section

open scoped ENNReal
open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem trimOccurrenceMass_mul_le {A : Item5AddressFamily} {F : Item5Cutoff}
    {w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal}
    {v : A.Ix} {u u' a b c : ENNReal} (h : u * (a * b) ≤ c * u') :
    a * (b * trimOccurrenceMass A F w u v) ≤ c * trimOccurrenceMass A F w u' v := by
  by_cases hv : v ∈ A.select F
  · simp only [trimOccurrenceMass, ite_eq_left hv]
    let f := ‖A.coefficient v‖ₑ * w (A.ordinaryEndpoints v) (A.wickLinks v) (A.endpointLinks v)
    change a * (b * (u * f)) ≤ c * (u' * f)
    calc
      _ = (u * (a * b)) * f := by ac_rfl
      _ ≤ (c * u') * f := mul_le_mul_left h f
      _ = _ := mul_assoc _ _ _
  · simp only [trimOccurrenceMass, ite_eq_right hv, mul_zero, le_rfl]

private theorem relativeOccurrenceRow_cast {m : ℕ} {R : Item5RemainderSlot → Item5AddressFamily}
    (T : Item5RelativeOccurrenceTransport R) {q q' : Item5RelativeSourceSlot m} (h : q = q')
    (u : Pt) (i : (R (q.atAnchor 0)).Ix) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s : ℝ) :
    let e := Equiv.cast (congrArg (fun r : Item5RelativeSourceSlot m => (R (r.atAnchor 0)).Ix) h)
    trimOccurrenceMass (R (q'.atAnchor u)) F w (q'.weight κ b s s u) (T m u q' (e i)) =
      item5RelativeOccurrenceRow R (T m) F w κ b s s u ⟨q, i⟩ := by
  subst q'
  rfl

private theorem weightedSum_le {I J : Type} {A : Item5AddressFamily} {F : Item5Cutoff}
    {w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal}
    (e : I ≃ J) (v : J → A.Ix) (pred : I → ENNReal) (i : Unit ⊕ I)
    {a b W V V' c f mass : ENNReal}
    (hraw : mass ≤ f * (((Equiv.refl Unit).sumCongr e i).elim (fun _ => 0)
      (fun j => a * (b * trimOccurrenceMass A F w W (v j)))))
    (hscalar : W * (a * b) ≤ c * V) (hV : V = V')
    (hpred : ∀ i, trimOccurrenceMass A F w V' (v (e i)) = pred i) :
    mass ≤ f * (i.elim (fun _ => 0) (fun i => c * pred i)) := by
  cases i with
  | inl i =>
    change mass ≤ f * 0 at hraw ⊢
    exact hraw
  | inr i =>
    change mass ≤ f * (a * (b * trimOccurrenceMass A F w W (v (e i)))) at hraw
    change mass ≤ f * (c * pred i)
    have h := trimOccurrenceMass_mul_le (v := v (e i)) (F := F) (w := w)
      (hscalar.trans_eq (congrArg (c * ·) hV))
    exact hraw.trans (mul_le_mul_right (h.trans_eq (congrArg (c * ·) (hpred i))) f)

/-- Dominate each original complete cofactor occurrence by the
normalized child row at the same relative index, with the same gate
and segment restriction. -/
theorem exists_unaryCofactor_cutoffColumn_le_of_budget
    (X Y : Item5PrescribedExpansion D) (j m : ℕ)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (k : Item5UnaryCofactorProbeLabel D m) :
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let r := k.1
    let π := k.2.1
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    let c := k.2.2.color
    let q := k.exterior.1.predecessor
    let A := P.sourceWickAddresses Q j true
    let R := Q.addressRemainder j
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let ζ := 1 + (Y.history j).2
    ∃ E : Unit ⊕ (R (q.atAnchor 0)).Ix ≃
        P.fieldMarksChildIx Q j (P.addressRemainder j) R (P.addressRemainderChange Q j) p k.2.2.address,
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (i : Unit ⊕ (R (q.atAnchor 0)).Ix),
        item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2) u
            ⟨r, ⟨π, ⟨k.2.2.address, E i⟩⟩⟩ ≤
          (c.datum.external.factorial : ENNReal)⁻¹ *
            (i.elim (fun _ => 0) (fun i =>
              (if c.datum.mask 0 (q.2.2 ∘ Fin.cast (c.datum.length 0)) then
                ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c (m + 1) ζ b (U * cΓ / ‖ζ‖)
               else 0) * item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s u ⟨q, i⟩)) := by
  intro P Q r π p c q A R T s ζ
  let h := k.2.2.degree_eq.trans
    (congrArg Item5RemainderSlot.degree (r.exteriorProbe_atAnchor_zero_slot D π))
  let q' := r.unaryInput c h π k.2.2.centers
  have hq : q = q' := congrArg (fun π => r.unaryInput c h π k.2.2.centers)
    k.exterior_parentPermutation
  let e := Equiv.cast (congrArg (fun q : Item5RelativeSourceSlot m => (R (q.atAnchor 0)).Ix) hq)
  obtain ⟨E₀, hE₀⟩ := P.exists_unaryCofactor_relative_le Q j m r π k.2.2
  let E := (Equiv.sumCongr (Equiv.refl Unit) e).trans E₀
  refine ⟨E, ?_⟩
  intro u F w i
  have hm := hE₀ u F w κ b s (s / 2) ((Equiv.sumCongr (Equiv.refl Unit) e) i)
  have hc := k.weightedScalar_le_of_budget X Y j u hκ hb hX hY hXY
    hζX hζY hd hM hΓ hU hUX hUY hact
  have hweight : q.weight κ b s s u = q'.weight κ b s s u :=
    congrArg (fun q => q.weight κ b s s u) hq
  let pred (i : (R (q.atAnchor 0)).Ix) :=
    item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s u ⟨q, i⟩
  let v := T.remainder Q j m u q'
  have hp (i : (R (q.atAnchor 0)).Ix) :
      trimOccurrenceMass (R (q'.atAnchor u)) F w (q'.weight κ b s s u) (v (e i)) = pred i :=
    relativeOccurrenceRow_cast (T.remainder Q j) hq u i F w κ b s
  let slot := R (q'.atAnchor u)
  let W := r.weight κ b s (s / 2) u
  let V := q.weight κ b s s u
  let V' := q'.weight κ b s s u
  let price := if c.datum.mask 0 (q.2.2 ∘ Fin.cast (c.datum.length 0)) then
    ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c (m + 1) ζ b (U * cΓ / ‖ζ‖) else 0
  let l := p.legs ∘ Fin.cast k.2.2.degree_eq
  let x := p.positions ∘ Fin.cast k.2.2.degree_eq
  let a := k.2.2.address.2
  let A₀ := a.childSlot l x 0
  let ν := if c.datum.mask 0 A₀.legs then (1 + (Q.history j).2)⁻¹ ^ (A₀.degree / 2) else 0
  let g := ((Item5CenteredAddress.translateWord u) a).wickFactor (D := D) (j := j)
    (fun k => P.history k.val) (fun k => Q.history k.val) (P.source j) (Q.source j)
    c.datum.mask (P.paired j).value (Q.paired j).value l (fun t => x t + u)
  let mass := item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2) u
    ⟨r, ⟨π, ⟨k.2.2.address, E i⟩⟩⟩
  have hscalar : W * (‖g‖ₑ * ‖ν‖ₑ) ≤ price * V := hc
  let fac : ENNReal := (c.datum.external.factorial : ENNReal)⁻¹
  have hraw : mass ≤ fac * (((Equiv.refl Unit).sumCongr e i).elim (fun _ => 0)
      (fun j => ‖g‖ₑ * (‖ν‖ₑ * trimOccurrenceMass slot F w W (v j)))) := hm
  with_reducible exact (@weightedSum_le _ _ slot F w e v pred i
    (‖g‖ₑ) (‖ν‖ₑ) W V V' price fac mass hraw hscalar hweight hp)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
