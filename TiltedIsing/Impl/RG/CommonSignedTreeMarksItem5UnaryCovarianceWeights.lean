-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceWick
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumn

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnary
import Mathlib.Tactic

/-! # Normalize the complete unary cofactor on both charts -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

/-- The actual unary covariance coefficient, with the outgoing cover
and degree weight, is paid by one normalized occurrence of the new
child and the relative covariance price. -/
theorem weighted_wickFactor_unaryCovariance_le_of_budget
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (c : JetKernelOneStepCanonicalSelfIndex) {e : SourceWord}
    (v : Item5CenteredAddress c.datum.family e)
    (l : Fin c.datum.external → JetLeg) (x : Fin c.datum.external → Pt)
    (hc : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (i k : Fin (c.datum.pairs - v.2.1.1.val.toList.length))
    (hm : v.2.2.2.2 = .inr (.inr (i, k))) :
    let H : Hist j := fun u => X.history u.val
    let K : Hist j := fun u => Y.history u.val
    let s := infraredScale D.shell j
    let ζ := 1 + (Y.history j).2
    let n := c.datum.external
    let N := c.1 + 2
    let p := v.childSlot l x 0
    let O := b ^ n * (s / 2) ^ (-engineeringDimension n e.length) / n.factorial *
      ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))
    let I := b ^ N * s ^ (-engineeringDimension N e.length) / N.factorial *
      (s ^ jetWordOrder p.legs *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.positions (anchor ∘ p.word.get)))))
    ENNReal.ofReal O *
        (‖v.wickFactor (D := D) H K (X.source j) (Y.source j) c.datum.mask
          (X.toPrimitive.paired j).value (Y.toPrimitive.paired j).value l x‖ₑ *
          ‖ζ⁻¹ ^ (p.degree / 2)‖ₑ) ≤
      ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c e.length ζ b (U * cΓ / ‖ζ‖) *
        ENNReal.ofReal I := by
  intro H K s ζ n N p O I
  let q := c.datum.pairs
  let a : GaussianOccurrenceFamily (Fin 1) (q + q + n) := c.datum.family
  let z : Fin (q + q + n) → JetLeg × Pt := jetKernelOneStepOccurrences v.2.2.1 l x
  let h := v.2.1
  let B (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
  let W (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
  let J := (∏ i, s ^ (B (contractionResidualBlack h.2.val i)).1.2.order) *
    ∏ i, s ^ (W (contractionResidualWhite h.2.val i)).1.2.order
  let wₒ := Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))
  let wᵢ := Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.positions (anchor ∘ p.word.get))))
  let o := b ^ n * (s / 2) ^ (-engineeringDimension n e.length) / n.factorial
  let bᵢ := b ^ N * s ^ (-engineeringDimension N e.length) / N.factorial
  let V := ‖ζ⁻¹ ^ (p.degree / 2)‖
  let A := ‖v.wickFactor (D := D) H K (X.source j) (Y.source j) c.datum.mask
    (X.toPrimitive.paired j).value (Y.toPrimitive.paired j).value l x‖
  let P := ‖jetKernelOneStepDatumNormalization a‖ * (U * cΓ * s) ^ q
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hact₀ : 0 ≤ activity :=
    (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hp : p.word = e := subword_unary e v.1
  have hsites : wickSpatialSites s (Fin.append x (anchor ∘ e.get)) ⊆
      wickSpatialSites s (Fin.append p.positions (anchor ∘ p.word.get)) := by
    have hpos (i : Fin n) : (z (Fin.natAdd (q + q) i)).2 = x i :=
      congrArg Prod.snd (Fin.append_right _ _ i)
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    cases i using Fin.addCases with
    | left i =>
      let t : Fin p.degree := (item5UnarySlots a).symm (Fin.natAdd (q + q) i)
      refine Finset.mem_image.mpr ⟨Fin.castAdd p.word.length t, Finset.mem_univ _, ?_⟩
      refine congrArg (fun u => s • rgIntegerDisplacement u) ?_
      have hfield : p.positions t = x i :=
        (congrArg (fun j => (z j).2) ((item5UnarySlots a).apply_symm_apply _)).trans (hpos i)
      exact ((Fin.append_left p.positions (anchor ∘ p.word.get) t).trans hfield).trans
        (Fin.append_left x (anchor ∘ e.get) i).symm
    | right i =>
      rw [Fin.append_right]
      refine Finset.mem_image.mpr ⟨Fin.natAdd p.degree (Fin.cast (congrArg List.length hp.symm) i),
        Finset.mem_univ _, ?_⟩
      rw [Fin.append_right]
      have hget (p e : SourceWord) (h : p = e) (i : Fin e.length) :
          p.get (Fin.cast (congrArg List.length h.symm) i) = e.get i := by subst e; rfl
      exact congrArg (fun f => s • rgIntegerDisplacement (anchor f)) (hget _ _ hp i)
  have hcover : wₒ ≤ wᵢ := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (wickSpatialLength_mono hsites) hκ)
  have hJ : s ^ jetWordOrder l * J = s ^ jetWordOrder p.legs := by
    have hf (t : Fin n) : (z (Fin.natAdd (q + q) t)).1 = l t :=
      congrArg Prod.fst (Fin.append_right _ _ t)
    have hsum := unary_jetOrder a h z
    change (∑ i, (B (contractionResidualBlack h.2.val i)).1.2.order) +
      (∑ i, (W (contractionResidualWhite h.2.val i)).1.2.order) +
      (∑ i : Fin n, (z (Fin.natAdd (q + q) i)).1.2.order) = ∑ i, (z i).1.2.order at hsum
    simp only [hf] at hsum
    simp only [J, B, W, Finset.prod_pow_eq_pow_sum, ← pow_add, jetWordOrder]
    congr 1
    rw [add_comm, hsum]
    exact ((item5UnarySlots a).sum_comp (fun i => (z i).1.2.order)).symm
  have hJ' : (s / 2) ^ jetWordOrder l * J ≤ s ^ jetWordOrder p.legs := by
    rw [← hJ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (half_le_self hs.le) _)
      (by unfold J; positivity)
  have hA : A ≤ P * activity * J := by
    have hbound := v.norm_wickFactor_unaryCovariance_le_of_budget X Y j hX hY hXY
      hζX hζY hd hM hΓ.le hU hUX hUY hact c.datum.mask l x hc i k hm
    change A ≤ ‖jetKernelOneStepDatumNormalization a‖ * (activity * (U * cΓ * s) ^ q * J)
      at hbound
    exact hbound.trans_eq (by unfold P; ring)
  let C := U * cΓ / ‖ζ‖
  have hζ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζY
  have hC : 0 < C := div_pos (mul_pos (zero_lt_one.trans_le hU) hΓ) hζ
  have hcancel : ‖ζ‖ * C * s = U * cΓ * s := by
    unfold C
    field_simp [hζ.ne']
  let f := (2 : ℝ)⁻¹ ^ e.length * 4 * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (c.1 - c.2.1.val) *
    (Real.sqrt C / b) ^ (c.2.1.val + 2)
  have hcalc : o * (P * V) = f * bᵢ := by
    have hn : p.degree = N := c.datum.length 0
    have he := item5_sourceUnary_datum_engineering c ζ hζY hb hs hC e.length
    dsimp only at he
    change o * (‖jetKernelOneStepDatumNormalization a‖ * (‖ζ‖ * C * s) ^ q *
      ‖ζ⁻¹ ^ (N / 2)‖) = f * bᵢ at he
    rw [hcancel] at he
    simpa only [P, V, hn] using he
  rw [← ofReal_norm, ← ofReal_norm]
  change ENNReal.ofReal O * (ENNReal.ofReal A * ENNReal.ofReal V) ≤
    ENNReal.ofReal activity * ENNReal.ofReal f * ENNReal.ofReal I
  have hf : 0 ≤ f := by unfold f; positivity
  rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by unfold O; positivity),
    ← ENNReal.ofReal_mul hact₀, ← ENNReal.ofReal_mul (mul_nonneg hact₀ hf)]
  apply ENNReal.ofReal_le_ofReal
  have hO : 0 ≤ O := by unfold O; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  calc
    O * (A * V) ≤ O * ((P * activity * J) * V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hO
    _ = (activity * (o * (P * V))) * (((s / 2) ^ jetWordOrder l * J) * wₒ) := by
      change (o * ((s / 2) ^ jetWordOrder l * wₒ)) * (P * activity * J * V) = _
      ring
    _ ≤ (activity * (o * (P * V))) * (s ^ jetWordOrder p.legs * wᵢ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hJ' hcover (by unfold wₒ; positivity) (pow_nonneg hs.le _))
        (by unfold o V; positivity)
    _ = (activity * f) * I := by
      rw [hcalc]
      change (activity * (f * bᵢ)) * (s ^ jetWordOrder p.legs * wᵢ) = _
      change _ = (activity * f) * (bᵢ * (s ^ jetWordOrder p.legs * wᵢ))
      ring

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
