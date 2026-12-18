-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarArityDecomposition
public import TiltedIsing.Impl.RG.ReferencePlanarCanonicalDefect
import TiltedIsing.Impl.RG.ReferencePlanarCommonForcing
import TiltedIsing.Impl.RG.ReferencePlanarScaleReserves
import Mathlib.Tactic

/-! # Summing the source-free finite-size shell increment -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Given the fixed-cutoff block comparison, the full source-free
shell increment obeys the common degree norm. The one-block part
costs a contracted-pair reserve, and the other blocks cost one
marked incoming mass or a finite-size error. -/
theorem referencePlanar_p115_sourceFree_shellNorm_le_of_blockBounds
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ c > 0, ∀ (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (G J ε : ℝ) (γ : ℝ≥0∞)
    (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hε : 0 < ε) (hsmall : Real.sqrt (G/(4/5)) * ε ≤ 1/64)
    (hσ : 0 ≤ σw) (hσs : σw ≤ (2 : ℝ)^h)
    (hΓ : 1 ≤ (G * (2 : ℝ)^h)/(4/5)),
    let P (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referencePlanar_widthCoefficient (r := r) w χ β h N j
    let W r q f χ β j := referenceUV_wrappedCoefficientReanchor L j (P r q f χ β j)
    let T (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referenceUV_torusCoefficient (r := r) L hL v χ β M h N j
    let torusMass (q f : ℕ) (K : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ (fun l => σw • x l) ∂K.variation
    let planar r q f χ β j := ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun l => σw • x l) ∂(P r q f χ β j).variation
    let both r q f χ β j := torusMass q f (T r q f χ β j) + torusMass q f (W r q f χ β j)
    let diff r q f χ β j := torusMass q f (T r q f χ β j - W r q f χ β j)
    let A := referenceUV_fermionFugacity ε h
    let a := referenceUV_fermionFugacity ε (h-1)
    let χ : Fin 0 → Bool := Fin.elim0
    let U := referencePlanar_p115_canonicalExteriors
    let S (r : ℕ) := referenceUV_incomingFamilies (r := r) (q := 0)
    let δmass X := referenceUV_uvJointMass γ 0 (referencePlanar_p115_inputMass A X)
    let η := ENNReal.ofReal ((J * (2 : ℝ)^(-h))/((G * (2 : ℝ)^h)/(4/5)))
    let e := ENNReal.ofReal (Real.exp (-c * √(σw * L)))
    let lower (r f : ℕ) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :=
      referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+N) j -
      referenceUV_wrappedCoefficientReanchor L j
        (referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+N) j)
    let input (r f : ℕ) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :=
      T r 0 f χ α j - W r 0 f χ α j
    let budget {r : ℕ} [Nonempty (Fin (r+0))]
        (F : S r) (u : U r) (α : Fin u.val.card → Bool × Bool) :=
      referencePlanar_p115_assembledBlockBudget (r := r) (q := 0)
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v F.val
        (referenceUV_incomingBlockEnumeration (r := r) (q := 0) F.val (referenceUV_incomingFamily_full F))
        (referencePlanar_p115_fullIncomingFamily_nonempty (referenceUV_incomingFamily_full F)) χ u.val α
    η * δmass both ≤ 1 → η * δmass planar ≤ 1 →
    (∀ r : ℕ, ∀ [Nonempty (Fin (r+0))], ∀ (u : U r) (α : Fin u.val.card → Bool × Bool),
      let j := referencePlanar_p115_canonicalPin r u
      torusMass 0 u.val.card (lower r u.val.card α j - input r u.val.card α j) ≤ ∑ F, budget F u α) →
    (∑' r, γ^r * ∑ u : U r, ENNReal.ofReal (a^u.val.card) * ∑ α : Fin u.val.card → Bool × Bool,
      let j := referencePlanar_p115_canonicalPin r u
      torusMass 0 u.val.card (lower r u.val.card α j - input r u.val.card α j)) ≤
      (1/32 : ℝ≥0∞) * (δmass diff + ENNReal.ofReal K₂ * e * δmass planar) +
        η * δmass both * δmass diff + (2+ENNReal.ofReal K₂) * e * δmass planar * (η * δmass planar) := by
  classical
  obtain ⟨c, hc, hn⟩ := referencePlanar_p115_nonlinearBudget_summedNorm_le_of_small
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix hc₁ hc₂ hc₃
  obtain ⟨c', hc', he'⟩ := referencePlanar_p115_commonFiniteSizeForcing c₁ c₂ c₃ hc₁ hc₂ hc₃
  refine ⟨min c c', lt_min hc hc', ?_⟩
  intro w L instL hL M h σw instS N δ v G J ε γ
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hε hsmall hσ hσs hΓ
    P W T torusMass planar both diff A a χ U S δmass η e lower input budget hsmallBoth hsmallP hShell
  obtain ⟨hA, hreserve, _, _⟩ := referencePlanar_p115_scaleReserves_of_small G ε hG hε h hsmall
  have ha : 0 ≤ a := by dsimp [a, referenceUV_fermionFugacity]; positivity
  have ha' : a = A / Real.sqrt 2 := referenceUV_fermionFugacity_pred ε h
  let eₙ := ENNReal.ofReal (Real.exp (-c * √(σw*L)))
  let eₗ := ENNReal.ofReal (Real.exp (-c' * √(σw*L)))
  have heₙ : eₙ ≤ e := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    simpa only [neg_mul] using neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left c c') (Real.sqrt_nonneg (σw*L)))))
  have heₗ : eₗ ≤ e := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    simpa only [neg_mul] using neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right c c') (Real.sqrt_nonneg (σw*L)))))
  obtain ⟨hD₁, hD₂, hD₃⟩ := he' L ((2 : ℝ)^h) σw hL.le hσ hσs
  let K (r : ℕ) := 2*(r+0)
  let Z (r : ℕ) (F : Finset (ReferenceUVIncomingBlock (Fin (r+0)) (K r)))
      (hF : referenceUV_fullIncomingFamily F) (hnF : F.Nonempty) :=
    ∑ u ∈ U r, ENNReal.ofReal (a^u.card) * ∑ α : Fin u.card → Bool × Bool,
      referencePlanar_p115_assembledBlockBudget (r := r) (q := 0)
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v F
        (referenceUV_incomingBlockEnumeration (r := r) (q := 0) F hF) hnF χ u α
  let single (r : ℕ) :=
    ∑ F : {F : S r // F.val.card = 1}, Z r F.val.val (referenceUV_incomingFamily_full F.val)
      (Finset.card_pos.mp (F.property.symm ▸ Nat.one_pos))
  let branched (b r : ℕ) := if hp : 0 < r+0 then
    letI : Nonempty (Fin (r+0)) := ⟨⟨0,hp⟩⟩
    letI : DecidablePred (fun F : Finset (ReferenceUVIncomingBlock (Fin (r+0)) (K r)) =>
      referenceUV_fullIncomingFamily F) := Classical.decPred _
    let V := {F : Finset (ReferenceUVIncomingBlock (Fin (r+0)) (K r)) // referenceUV_fullIncomingFamily F}
    ∑ F : V, if F.val.card = b+2 then
      Z r F.val F.property (referencePlanar_p115_fullIncomingFamily_nonempty F.property) else 0
    else 0
  have collapse (X : ℕ → ℕ → ℕ → ℝ≥0∞) :
      referenceUV_uvJointMass γ 0 X = ∑' r, γ^r * ∑' f, X r 0 f := by
    unfold referenceUV_uvJointMass
    apply tsum_congr
    intro r
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one, ENNReal.tsum_mul_left]
    · intro q hq
      simp [zero_pow hq]
  have hsingle (r : ℕ) : single r ≤ (1/32 : ℝ≥0∞) *
      ((∑' f, referencePlanar_p115_inputMass A diff r 0 f) +
        ENNReal.ofReal K₂ * e * ∑' f, referencePlanar_p115_inputMass A planar r 0 f) :=
    (referencePlanar_p115_sourceFree_singleArity_weightedBudget_le
      C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix r w L hL M h σw N δ v G J ε eₗ
      hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ hε hsmall).trans
      (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl heₗ) le_rfl)))
  have hsource : (∑' r, γ^r * single r) ≤
      (1/32 : ℝ≥0∞) * (δmass diff + ENNReal.ofReal K₂ * e * δmass planar) := by
    refine (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsingle r)).trans_eq ?_
    dsimp only [δmass]
    rw [collapse, collapse]
    calc
      _ = ∑' r, (1/32 : ℝ≥0∞) * ((γ^r * ∑' f, referencePlanar_p115_inputMass A diff r 0 f) +
            (ENNReal.ofReal K₂ * e) * (γ^r * ∑' f, referencePlanar_p115_inputMass A planar r 0 f)) := by
        apply tsum_congr
        intro r
        simp only [mul_add]
        ac_rfl
      _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add]
  let U' (r _q : ℕ) := U r
  have hbr := hn (fun r _ => 2*r) γ 0 w L hL M h σw N δ v U'
    (fun r _ => referencePlanar_p115_canonicalExteriors_card_inj r) G J a A
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hσ hσs hΓ ha
    (ha'.symm ▸ hreserve) hsmallBoth hsmallP
  let B' (b r q : ℕ) := if hp : 0 < r+q then
    letI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
    letI : DecidablePred (fun F : Finset (ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))) =>
      referenceUV_fullIncomingFamily F) := Classical.decPred _
    let V := {F : Finset (ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))) //
      referenceUV_fullIncomingFamily F}
    ∑ F : V, if F.val.card = b+2 then
      ∑ u ∈ U' r q, ENNReal.ofReal (a^u.card) * ∑ ψ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
        referencePlanar_p115_assembledBlockBudget (r := r) (q := q)
          C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v F.val
          (referenceUV_incomingBlockEnumeration (r := r) (q := q) F.val F.property)
          (referencePlanar_p115_fullIncomingFamily_nonempty F.property) ψ u α
      else 0
    else 0
  change (∑' b : ℕ, ∑' r, ∑' q, γ^r * (0 : ℝ≥0∞)^q * B' b r q) ≤
    η * δmass both * δmass diff + (2+ENNReal.ofReal K₂) * eₙ * δmass planar * (η * δmass planar) at hbr
  have hB₀ (b r : ℕ) : B' b r 0 = branched b r := by
    by_cases hr : 0 < r+0
    swap
    · simp only [B', branched, dite_eq_right hr]
    let : Nonempty (Fin (r+0)) := ⟨⟨0,hr⟩⟩
    simp only [B', branched, dite_eq_left hr]
    apply Finset.sum_congr rfl
    intro F _
    by_cases hb : F.val.card = b+2
    swap
    · simp only [ite_eq_right hb]
    simp only [ite_eq_left hb]
    apply Finset.sum_congr rfl
    intro u _
    apply congrArg (ENNReal.ofReal (a^u.card) * ·)
    exact Fintype.sum_subsingleton (fun ψ : Fin 0 → Bool => ∑ α : Fin u.card → Bool × Bool,
      referencePlanar_p115_assembledBlockBudget (r := r) (q := 0)
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v F.val
        (referenceUV_incomingBlockEnumeration (r := r) (q := 0) F.val F.property)
        (referencePlanar_p115_fullIncomingFamily_nonempty F.property) ψ u α) χ
  have hn' : (∑' b : ℕ, ∑' r, γ^r * branched b r) ≤
      η * δmass both * δmass diff + (2+ENNReal.ofReal K₂) * e * δmass planar * (η * δmass planar) := by
    refine le_trans (b := η * δmass both * δmass diff +
      (2+ENNReal.ofReal K₂) * eₙ * δmass planar * (η * δmass planar)) ?_
      (add_le_add le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl heₙ) le_rfl) le_rfl))
    refine le_trans ?_ hbr
    apply le_of_eq
    apply tsum_congr
    intro b
    apply tsum_congr
    intro r
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one, hB₀]
    · intro q hq
      simp [zero_pow hq]
  let Out (r : ℕ) := ∑ u : U r, ENNReal.ofReal (a^u.val.card) * ∑ α : Fin u.val.card → Bool × Bool,
    let j := referencePlanar_p115_canonicalPin r u
    torusMass 0 u.val.card (lower r u.val.card α j - input r u.val.card α j)
  have hout (r : ℕ) : Out r ≤ single r + ∑' b, branched b r := by
    by_cases hr : 0 < r+0
    swap
    · have hr₀ : r = 0 := by omega
      subst r
      have hdeg : referencePlanar_p115_sourceFreeDegrees 0 = ∅ := by decide
      have hempty : U 0 = ∅ := by simp [U, referencePlanar_p115_canonicalExteriors, hdeg]
      have he (u : Finset (Fin (2*(2*0)))) : u ∉ U 0 := by
        rw [hempty]
        exact Finset.notMem_empty _
      let : IsEmpty (U 0) := ⟨fun u => he u.val u.property⟩
      simp only [Out, Finset.univ_eq_empty, Finset.sum_empty, zero_le]
    let : Nonempty (Fin (r+0)) := ⟨⟨0, hr⟩⟩
    calc
      _ ≤ ∑ u : U r, ENNReal.ofReal (a^u.val.card) * ∑ α : Fin u.val.card → Bool × Bool,
          ∑ F, budget F u α := by
        apply Finset.sum_le_sum
        intro u _
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => hShell r u α)
      _ = ∑ F : S r, Z r F.val (referenceUV_incomingFamily_full F)
          (referencePlanar_p115_fullIncomingFamily_nonempty (referenceUV_incomingFamily_full F)) := by
        simp_rw [Finset.mul_sum]
        have hf (u : U r) : (∑ α, ∑ F, ENNReal.ofReal (a^u.val.card) * budget F u α) =
            ∑ F, ∑ α, ENNReal.ofReal (a^u.val.card) * budget F u α := Finset.sum_comm
        simp_rw [hf]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro F _
        let term (u : Finset (Fin (2*(2*r)))) :=
          ENNReal.ofReal (a^u.card) * ∑ α : Fin u.card → Bool × Bool,
            referencePlanar_p115_assembledBlockBudget (r := r) (q := 0)
              C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v F.val
              (referenceUV_incomingBlockEnumeration (r := r) (q := 0) F.val (referenceUV_incomingFamily_full F))
              (referencePlanar_p115_fullIncomingFamily_nonempty (referenceUV_incomingFamily_full F)) χ u α
        have hterm (u : U r) : (∑ α, ENNReal.ofReal (a^u.val.card) * budget F u α) = term u.val := by
          unfold term
          rw [Finset.mul_sum]
        simp_rw [hterm]
        rw [← Finset.attach_eq_univ, Finset.sum_attach (U r) term]
      _ = _ := by
        have H := referencePlanar_p115_incomingBudget_eq_single_add_nonlinear (r := r) (q := 0)
          (fun F hF => Z r F hF (referencePlanar_p115_fullIncomingFamily_nonempty hF))
        simpa only [single, branched, dite_eq_left hr] using H
  calc
    _ ≤ ∑' r, γ^r * (single r + ∑' b, branched b r) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hout r)
    _ = (∑' r, γ^r * single r) + ∑' b, ∑' r, γ^r * branched b r := by
      simp_rw [mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add hsource hn'

end TiltedIsing.Impl.RG
