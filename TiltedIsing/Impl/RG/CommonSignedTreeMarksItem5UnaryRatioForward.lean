-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioDegreeReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceProbe
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import Mathlib.Tactic

/-! # Dominate the actual unary ratio fibres by counted exterior columns -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5CenteredAddress Item5RemainderSlot

private theorem childWickFactor_eq_old {D : KernelChart} {j q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredAddress a e) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hv : v.2.2.2.2 = .inl 0) :
    v.wickFactor (D := D) H K Γ Γ' mask g g' l x =
      v.wickFactor (D := D) H H Γ Γ mask g g l x := by
  simp only [wickFactor, hv, item5WickMarkCovarianceFactor]

/-- Compare the scalar of a canonical restored ratio request with the
existing forward unary row on its old predecessor. -/
theorem Item5PositiveUnaryLabel.ratioRaw_le_forward
    {D : KernelChart} (P Q : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (hx : (95 / 96 : ℝ) ≤ ‖1 + (P.history j).2‖)
    (hy : (95 / 96 : ℝ) ≤ ‖1 + (Q.history j).2‖)
    (hX : ‖1 + (P.history j).2‖ ≤ 97 / 96)
    (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s : ℝ) :
    let r := k.parent
    let d := k.color
    let q := k.predecessor
    let π := k.parentPermutation
    let v := sourceUnaryAt h (r.atAnchor 0).word k.centers
    let l := r.2.2 ∘ π ∘ Fin.cast k.degree_eq
    let x := r.2.1.1 ∘ π ∘ Fin.cast k.degree_eq
    let H : Hist j := fun t => P.history t.val
    let K : Hist j := fun t => Q.history t.val
    let old := P.addressRemainder j
    let s₀ := v.childSlot l x 0
    let v' := (translateWord u) v
    let x' := fun t => x t + u
    let s' := v'.childSlot l x' 0
    let z (G : Hist j) := if d.datum.mask 0 s'.legs then (1 + KernelChart.z G)⁻¹ ^ (s'.degree / 2) else 0
    let ho := P.translateRemainder u j
    let T := D.item5PositiveAddressTransport.remainder P j m
    let W := r.weight κ b s (s / 2) u
    let C := ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖ * (17 / 16 : ℝ) ^ (d.1 + 2))
    ∀ i : (old (q.atAnchor 0)).Ix,
      let hs := r.unaryInput_atAnchor_zero d k.degree_eq π h k.centers
      let i₀ := Equiv.cast (congrArg (fun t => (old t).Ix) hs) i
      ‖v'.wickFactor (D := D) H K (P.source j) (Q.source j) d.datum.mask
        (P.paired j).value (Q.paired j).value l x'‖ₑ *
        (‖z K - z H‖ₑ * trimOccurrenceMass (old (s₀.translateSources u)) F w W (ho s₀ i₀)) ≤
      C * Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j)
        T F w κ b s u (k.column i).1 := by
  intro r d q π v l x H K old s₀ v' x' s' z ho T W C i hs i₀
  let child := q.atAnchor u
  let ret := item5PositiveUnaryRetained d child.legs child.positions
  let A (ch : ChannelIx d.datum.family) := item5PositiveUnaryAddress d ch child.word child.legs child.positions
  let α := item5TranslateCenters _ u k.centers
  have he₁ : child = s' := r.unaryInput_atAnchor d k.degree_eq π u h k.centers
  have he₂ : s' = s₀.translateSources u := v.childSlot_translateWord u l x 0
  have hword : child.word = (r.atAnchor 0).word.map (item5TranslateSource u) :=
    congrArg Item5RemainderSlot.word (q.atAnchor_eq_translate_zero u)
  have hret : item5PositiveUnaryComplete d child.legs child.positions =
      Fin.append α (fun i => (l i, x' i)) :=
    r.unaryInput_complete_atAnchor d k.degree_eq π u k.centers
  have hlabel : A h = sourceUnaryAt h child.word α := by
    change sourceUnaryAt h child.word
      (item5PositiveUnaryComplete d child.legs child.positions ∘ Fin.castAdd d.datum.external) = _
    refine congrArg (sourceUnaryAt h child.word) ?_
    funext i
    change item5PositiveUnaryComplete d child.legs child.positions (Fin.castAdd _ i) = _
    exact (congrFun hret (Fin.castAdd _ i)).trans (Fin.append_left α (fun i => (l i, x' i)) i)
  have hlx : ret = fun i => (l i, x' i) := by
    funext i
    change item5PositiveUnaryComplete d child.legs child.positions (Fin.natAdd _ i) = _
    exact (congrFun hret (Fin.natAdd _ i)).trans (Fin.append_right α (fun i => (l i, x' i)) i)
  let fac (ch : ChannelIx d.datum.family) :=
    ‖(A ch).wickFactor (D := D) H H (P.source j) (P.source j) d.datum.mask
      (P.paired j).value (P.paired j).value (Prod.fst ∘ ret) (Prod.snd ∘ ret)‖ₑ
  have hfactor : ‖v'.wickFactor (D := D) H K (P.source j) (Q.source j) d.datum.mask
      (P.paired j).value (Q.paired j).value l x'‖ₑ = fac h := by
    rw [childWickFactor_eq_old v' H K (P.source j) (Q.source j) d.datum.mask
      (P.paired j).value (Q.paired j).value l x' rfl]
    dsimp only [fac]
    rw [hlabel, hlx]
    change ‖(sourceUnaryAt h ((r.atAnchor 0).word.map (item5TranslateSource u)) α).wickFactor
      (D := D) H H (P.source j) (P.source j) d.datum.mask (P.paired j).value
      (P.paired j).value l x'‖ₑ = _
    rw [hword]
    rfl
  let W' := ENNReal.ofReal (b ^ d.datum.external *
    (s / 2) ^ (-engineeringDimension d.datum.external child.word.length) / d.datum.external.factorial *
      ((s / 2) ^ jetWordOrder (Prod.fst ∘ ret) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s
          (Fin.append (Prod.snd ∘ ret) (anchor ∘ child.word.get))))))
  have hW : W = W' := r.weight_eq_unaryExterior d k.degree_eq π k.centers κ b s (s / 2) u
  have hchannel : Nonempty (ChannelIx d.datum.family) := ⟨h⟩
  have hChannelEq : Classical.choice hchannel = h := (unaryChannel_subsingleton _).allEq _ _
  let ok := d.datum.mask 0 (child.legs ∘ Fin.cast (d.datum.length 0))
  have hlegs : s'.legs = child.legs ∘ Fin.cast (d.datum.length 0) := by
    have go {a b : Item5RemainderSlot} (h : a = b) :
        a.legs = b.legs ∘ Fin.cast (congrArg Item5RemainderSlot.degree h) := by
      subst b
      rfl
    exact go he₁.symm
  have hdeg : s'.degree = child.degree := d.datum.length 0
  have hdeg' : child.degree = d.1 + 2 := rfl
  let xζ : ℂ := 1 + KernelChart.z H
  let yζ : ℂ := 1 + KernelChart.z K
  have hz (G : Hist j) : z G =
      (if ok then (1 + KernelChart.z G)⁻¹ ^ (child.degree / 2) else 0) := by
    dsimp only [z, ok]
    rw [hlegs, hdeg]
  have hi := r.unaryInput_transport d k.degree_eq π u h k.centers old ho i₀
  let i' := Equiv.cast (congrArg (fun p => (old p).Ix) he₂.symm) (ho s₀ i₀)
  let i'' := Equiv.cast (congrArg (fun p => (old p).Ix) he₁.symm) i'
  have hi'' : i'' = T u q i := by
    have hc := (Equiv.cast (congrArg (fun p => (old p).Ix) hs)).symm_apply_apply i
    change i'' = Equiv.cast (congrArg (fun p => (old p).Ix) (q.atAnchor_eq_translate_zero u).symm)
        (ho (q.atAnchor 0) ((Equiv.cast (congrArg (fun p => (old p).Ix) hs)).symm i₀)) at hi
    rw [show (Equiv.cast (congrArg (fun p => (old p).Ix) hs)).symm i₀ = i from hc] at hi
    exact hi
  have h₁ : HEq (ho s₀ i₀) i' :=
    (cast_heq (congrArg (fun p => (old p).Ix) he₂.symm) (ho s₀ i₀)).symm
  have h₂ : HEq i' i'' := (cast_heq (congrArg (fun p => (old p).Ix) he₁.symm) i').symm
  have hmass := trimOccurrenceMass_eq_of_heq (congrArg old (he₂.symm.trans he₁.symm))
    F w W ((h₁.trans h₂).trans (heq_of_eq hi''))
  let vC : Item5PositiveUnaryColumnIndex m old := ⟨d, q.2.1, q.2.2, i⟩
  let S := trimOccurrenceMass (old child) F w W (T u q i)
  have hfw : Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j)
      T F w κ b s u vC =
      if ok then fac h * ‖xζ⁻¹ ^ (child.degree / 2)‖ₑ * S else 0 := by
    unfold Item5PositiveUnaryColumnIndex.row
    change (if ok then if nonempty : Nonempty (ChannelIx d.datum.family) then
        fac (Classical.choice nonempty) * ‖xζ⁻¹ ^ (child.degree / 2)‖ₑ *
          trimOccurrenceMass (old child) F w W' (T u q i) else 0 else 0) = _
    rw [dite_eq_left hchannel, hChannelEq, ← hW]
  change _ ≤ C * Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j) T F w κ b s u vC
  rw [hfactor, hmass, hz K, hz H, hfw]
  by_cases ho : ok
  · simp only [ite_eq_left ho]
    have hratio := item5_unaryRatio_power_le (x := xζ) (y := yζ) hx hy hX (child.degree / 2)
    have he : yζ - xζ = (Q.history j).2 - (P.history j).2 := by
      change (1 + (Q.history j).2) - (1 + (P.history j).2) = _
      ring
    rw [he] at hratio
    have hp : child.degree / 2 + child.degree / 2 ≤ d.1 + 2 := by omega
    have hcmp : ‖yζ⁻¹ ^ (child.degree / 2) - xζ⁻¹ ^ (child.degree / 2)‖ₑ ≤
        C * ‖xζ⁻¹ ^ (child.degree / 2)‖ₑ := by
      dsimp only [C]
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact hratio.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 17 / 16) hp) (by positivity))
        (norm_nonneg _))
    calc
      _ ≤ fac h * ((C * ‖xζ⁻¹ ^ (child.degree / 2)‖ₑ) * S) :=
        mul_le_mul_right (mul_le_mul_left hcmp _) _
      _ = _ := by ac_rfl
  · simp only [ite_eq_right ho, sub_self, enorm_zero, zero_mul, mul_zero, le_refl]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- Price the actual probe of a restored exterior ratio column. The
recursive transport uses the original old remainder cutoff and weights. -/
theorem unaryRatioProbe_le_forward
    (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s : ℝ) :
    let P := X.replaceBefore Y j
    let Q := X.replaceBefore Y (j + 1)
    let p := ratioLabelSlot k
    let a := ratioLabelAddress k h
    let W := k.parent.weight κ b s (s / 2) u
    let H : Hist j := fun t => P.history t.val
    let T := D.item5PositiveAddressTransport.remainder P j m
    let C := ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖ * (17 / 16 : ℝ) ^ (k.color.1 + 2))
    (95 / 96 : ℝ) ≤ ‖1 + (P.history j).2‖ →
    (95 / 96 : ℝ) ≤ ‖1 + (Q.history j).2‖ →
    ‖1 + (P.history j).2‖ ≤ 97 / 96 →
    ∀ i : (P.addressRemainder j (k.predecessor.atAnchor 0)).Ix,
      P.sourceWickProbeMass Q F j true (p.translateSources u)
          (translateFieldMarksFiber P Q j u p (P.translateRemainder u j)
            (Q.translateRemainder u j) (P.translateRemainderChange Q u j)
            ⟨a, P.unaryRatioChild Q j k h i⟩) w W ≤
      C * Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j) T F w κ b s u (k.column i).1 := by
  intro P Q p a W H T C hx hy hX i
  let bv := P.unaryRatioChild Q j k h i
  let r := k.parent
  let d := k.color
  let π := k.parentPermutation
  let l := r.2.2 ∘ π ∘ Fin.cast k.degree_eq
  let x := r.2.1.1 ∘ π ∘ Fin.cast k.degree_eq
  let v := sourceUnaryAt h (r.atAnchor 0).word k.centers
  let K : Hist j := fun t => Q.history t.val
  let Γ := P.source j
  let Γ' := Q.source j
  let g := (P.paired j).value
  let g' := (Q.paired j).value
  let old := P.addressRemainder j
  let new := Q.addressRemainder j
  let marked := P.addressRemainderChange Q j
  let ho := P.translateRemainder u j
  let hn := Q.translateRemainder u j
  let hm := P.translateRemainderChange Q u j
  let v' := (translateWord u) v
  let x' := fun t => x t + u
  let s₀ := v.childSlot l x 0
  let s' := v'.childSlot l x' 0
  have hs : k.predecessor.atAnchor 0 = s₀ := r.unaryInput_atAnchor_zero d k.degree_eq π h k.centers
  have hs' : s' = s₀.translateSources u := v.childSlot_translateWord u l x 0
  have he : (r.atAnchor 0).word ≠ [] := by rw [r.atAnchor_zero]; exact List.cons_ne_nil _ _
  have he' : ((r.atAnchor 0).word.map (item5TranslateSource u)) ≠ [] :=
    fun h => he (List.map_eq_nil_iff.mp h)
  have hr := v.childRequests_selectedPositiveUnary_eq (D := D) he d H K Γ Γ' l x rfl rfl
  have hr' := v'.childRequests_selectedPositiveUnary_eq (D := D) he' d H K Γ Γ' l x' rfl rfl
  dsimp only at hr hr'
  let z (G : Hist j) := if d.datum.mask 0 s₀.legs then (1 + KernelChart.z G)⁻¹ ^ (s₀.degree / 2) else 0
  let z' (G : Hist j) := if d.datum.mask 0 s'.legs then (1 + KernelChart.z G)⁻¹ ^ (s'.degree / 2) else 0
  have ha : v.childRequests (D := D) H K Γ Γ' d.datum.mask l x 0 =
      unarySelectedRequests s₀ 0 (z K - z H) (z K) := hr
  have htmp : v'.childRequests (D := D) H K Γ Γ' d.datum.mask l x' 0 =
      unarySelectedRequests s' 0 (z' K - z' H) (z' K) := hr'
  have hc : v'.childRequests (D := D) H K Γ Γ' d.datum.mask l x' 0 =
      unarySelectedRequests (s₀.translateSources u) 0 (z' K - z' H) (z' K) :=
    htmp.trans (congrArg (fun t => unarySelectedRequests t 0 (z' K - z' H) (z' K)) hs')
  let E := v.unarySelectedChildEquiv (D := D) H K Γ Γ' d.datum.mask g g' l x old new marked rfl ha
  let move := v.translateChildAddresses (D := D) u H K Γ Γ' d.datum.mask g g' l x ho hn hm
  have hgate₀ := P.sourceWickProbeMass_translate_le_childMass Q F j true u p a bv w W
  let b' := a.2.translateChildAddresses (D := D) (j := j) u (fun k => P.history k.val)
    (fun k => Q.history k.val) (P.source j) (Q.source j) a.1.datum.mask
    (P.paired j).value (Q.paired j).value (fun k => p.legs (Fin.cast a.1.external_eq k))
    (fun k => p.positions (Fin.cast a.1.external_eq k)) ho hn hm bv
  have hindex : HEq b' (move bv) := HEq.rfl
  have hfamily := fieldMarksChildren_translate P Q j p a u
  have hmass := trimOccurrenceMass_eq_of_heq hfamily F w W hindex
  have join {p q r : ENNReal} (h : p ≤ q) (he : q = r) : p ≤ r := h.trans_eq he
  have hgate := join hgate₀ hmass
  have hmoved := v'.unaryBirthChildMass_cases (D := D) H K Γ Γ' d.datum.mask g g' l x' old new marked rfl hc
    (X.coefficient_addressRemainderChange_eq_zero_at_birth Y j (s₀.translateSources u)) F w W (move bv)
  let i₀ := Equiv.cast (congrArg (fun t => (old t).Ix) hs) i
  have hI := P.unaryRatioChild_eq_of_requests Q j k h i ha
  have hTr := v.unarySelectedChildEquiv_translate_ratio (D := D) u H K Γ Γ' d.datum.mask g g' l x
    ho hn hm rfl ha hc i₀
  have hforward := k.ratioRaw_le_forward P Q j h hx hy hX u F w κ b s i
  change ‖v'.wickFactor (D := D) H K Γ Γ' d.datum.mask g g' l x'‖ₑ *
      (‖z' K - z' H‖ₑ * trimOccurrenceMass (old (s₀.translateSources u)) F w W (ho s₀ i₀)) ≤
    C * Item5PositiveUnaryColumnIndex.row H Γ (P.paired j) T F w κ b s u (k.column i).1 at hforward
  change _ ≤ trimOccurrenceMass
    (v'.addressChildren (D := D) H K Γ Γ' d.datum.mask g g' l x' old new marked) F w W (move bv) at hgate
  rcases hmoved with hzero | ⟨i', hi', hmass⟩
  · exact hgate.trans (hzero.trans_le zero_le)
  · have hTr' : _ = (⟨1, ho s₀ i₀⟩ :
        (Item5ChildRequest.addressList old new marked none
          (unarySelectedRequests (s₀.translateSources u) 0 (z' K - z' H) (z' K))).Ix) := hTr
    have hI' : bv = E.symm ⟨1, i₀⟩ := hI
    let E' := v'.unarySelectedChildEquiv (D := D) H K Γ Γ' d.datum.mask g g' l x' old new marked rfl hc
    have hmove := congrArg (fun b => E' (move b)) hI'
    have hEq := hi'.symm.trans (hmove.trans hTr')
    have hEq' : i' = ho s₀ i₀ := eq_of_heq (Sigma.mk.inj hEq).2
    rw [hEq'] at hmass
    have join {p q r s : ENNReal} (h₁ : p ≤ q) (h₂ : q = r) (h₃ : r ≤ s) :
        p ≤ s := (h₁.trans_eq h₂).trans h₃
    with_reducible exact join hgate hmass hforward

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
