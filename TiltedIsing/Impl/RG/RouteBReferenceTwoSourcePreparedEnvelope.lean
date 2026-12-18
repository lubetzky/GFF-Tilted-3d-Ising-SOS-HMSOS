-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceProductionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # Prepared two-source mass at the reference endpoint and receivers -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem routeB_weight_mul_inverseFieldPower_le
    (r : Item5RelativeSourceSlot 1) (κ b s : ℝ) (u : Pt)
    (hb : 0 ≤ b) (hs : 0 < s) {ζ : ℂ} (hζ : ‖ζ⁻¹‖ ≤ 2) :
    r.weight κ b s s u * ‖ζ⁻¹ ^ ((r.1+2)/2)‖ₑ ≤ r.weight κ (2*b) s s u := by
  let n := r.1 + 2
  let p := item5TranslateSourcePlacement n 1 0 u r.2.1
  let w := s ^ (-engineeringDimension n 2) * (s ^ jetWordOrder r.2.2 *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val)))))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hp : ‖ζ⁻¹ ^ (n/2)‖ ≤ (2 : ℝ)^n := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hζ _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hb' : 0 ≤ b^n / (n.factorial : ℝ) * w := by positivity
  simp only [Item5RelativeSourceSlot.weight, mul_assoc]
  change ENNReal.ofReal (b^n / (n.factorial : ℝ) * w) * ‖ζ⁻¹ ^ (n/2)‖ₑ ≤
    ENNReal.ofReal ((2*b)^n / (n.factorial : ℝ) * w)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hb']
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ b^n / (n.factorial : ℝ) * w * 2^n := mul_le_mul_of_nonneg_left hp hb'
    _ = _ := by rw [mul_pow]; ring

/-- A two-source prepared row only has the normalized remainder input.
A factor two in its degree price pays the inverse-field normalization. -/
theorem Item5PrimitivePrefix.twoSourcePrepared_env_of_prefix
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ)
    {κ b : ℝ} (hb : 0 ≤ b) (hInv : ‖(1 + (B.history j).2)⁻¹‖ ≤ 2) {C : ℝ≥0∞} :
    let s := infraredScale D.shell j
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let p := r.atAnchor u
      r.weight κ (2*b) s s u *
        ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ) C →
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let p := r.atAnchor u
      r.weight κ b s s u * ‖B.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C := by
  intro s hEnv
  refine hEnv.of_le ?_ le_rfl
  intro u r
  let p := r.atAnchor u
  change r.weight κ b s s u * ‖B.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ ≤
    r.weight κ (2*b) s s u *
      ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ
  have hLength : p.word.length = 2 := by simp [p, Item5RelativeSourceSlot.atAnchor]
  have hPower := routeB_weight_mul_inverseFieldPower_le r κ b s u hb
    (show 0 < s from div_pos D.shell.dStar.property (by positivity)) hInv
  cases hw : p.word with
  | nil => simp [hw] at hLength
  | cons e es =>
    cases ht : es with
    | nil => simp [hw, ht] at hLength
    | cons f fs =>
      simp only [sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize,
        List.cons_ne_nil, and_false, ite_false, add_zero, Item5Expansion.positiveWords, enorm_mul]
      change r.weight κ b s s u * (‖(1 + (B.history j).2)⁻¹ ^ (p.degree/2)‖ₑ * _) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul' hPower le_rfl

/-- The initial endpoint pays the absolute two-source envelope directly
at shell zero, where the incoming ratio is zero. -/
theorem Item5PrimitivePrefix.twoSourcePrepared_zero_env_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hB : SourceTranslation D.p B.initial)
    (hZero : (B.history 0).2 = 0) {κ b ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ)
    {C : ℝ≥0∞}
    (hC : item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
      (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let p := r.atAnchor u
      r.weight κ b s s u * ‖B.sourcePrepared 0 p.word p.degree p.legs p.positions‖ₑ)
      (C / ENNReal.ofReal (ρ^2)) := by
  intro s
  refine (B.sourcePrefix_zero_env_of_endpointMass hB hκ hb hρ 1 hC).of_le ?_ le_rfl
  intro u r
  let p := r.atAnchor u
  change r.weight κ b s s u * ‖B.sourcePrepared 0 p.word p.degree p.legs p.positions‖ₑ ≤
    r.weight κ b s s u *
      ‖Item5Expansion.positiveWords (B.sourcePrefix 0) p.word p.degree p.legs p.positions‖ₑ
  have hLength : p.word.length = 2 := by simp [p, Item5RelativeSourceSlot.atAnchor]
  rw [B.sourcePrepared_zero_eq_endpoint hZero]
  cases hw : p.word with
  | nil => simp [hw] at hLength
  | cons e es =>
    change _ ≤ r.weight κ b s s u * ‖B.initial (e, es) p.degree p.legs p.positions‖ₑ
    rfl

end TiltedIsing.Impl.RG.Packet3
