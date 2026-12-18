-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSourceFreeShellNorm
public import TiltedIsing.Impl.RG.ReferencePlanarDefectCarry
import TiltedIsing.Impl.RG.ReferencePlanarScaleReserves
import Mathlib.Tactic

/-! # A normalized recurrence for the source-free finite-size defect -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- In the presence of the finite-cutoff shell budgets and the
incoming norm bounds, one shell amplifies the normalized defect
by at most nine and adds the common finite-size exponential. -/
theorem referencePlanar_p115_sourceFree_normalizedStep_le_of_blockBounds
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ c > 0, ∀ (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (G J ε : ℝ) (γ : ℝ≥0∞)
    (hG : 0 < G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hε : 0 < ε) (hsmall : Real.sqrt (G/(4/5)) * ε ≤ 1/64)
    (σ' : ℝ) [Fact (0 < σ' * L)] (hσ' : 0 < σ') (hσ'le : σ' ≤ σw)
    (hσ : 0 < σw) (hσs : σw ≤ (2 : ℝ)^h) (hδ : 0 ≤ δ) (B₀ : ℝ≥0∞)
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
    let τ := referenceUV_uvNormScale h
    let Λ := ENNReal.ofReal (J/(G/(4/5)))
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
    Λ * B₀ ≤ 1 → τ * δmass both ≤ B₀ → τ * δmass planar ≤ B₀ →
    (∀ r : ℕ, ∀ [Nonempty (Fin (r+0))], ∀ (u : U r) (α : Fin u.val.card → Bool × Bool),
      let j := referencePlanar_p115_canonicalPin r u
      torusMass 0 u.val.card (lower r u.val.card α j - input r u.val.card α j) ≤ ∑ F, budget F u α) →
    referencePlanar_p115_sourceFreeDefectNorm w L hL v M (h-1) (1+N) σ' δ ε γ ≤
      9 * referencePlanar_p115_sourceFreeDefectNorm w L hL v M h N σw δ ε γ +
        4 * ((1/32 : ℝ≥0∞) * ENNReal.ofReal K₂ + (2 + ENNReal.ofReal K₂)) * B₀ * e := by
  classical
  obtain ⟨c, hc, H⟩ := referencePlanar_p115_sourceFree_shellNorm_le_of_blockBounds
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix hc₁ hc₂ hc₃
  refine ⟨c, hc, ?_⟩
  intro w L instL hL M h σw instS N δ v G J ε γ hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂
    hC₃ hBmix hK₂ hε hsmall σ' instS' hσ' hσ'le hσ hσs hδ B₀ hΓ
    P W T torusMass planar both diff A a χ U S δmass τ Λ e lower input budget
    hΛ hBoth hP hShell
  let d := τ * δmass diff
  let p := τ * δmass planar
  let n := τ * δmass both
  let K := ENNReal.ofReal K₂
  have hn : Λ*n ≤ 1 := (mul_le_mul' le_rfl hBoth).trans hΛ
  have hp : Λ*p ≤ 1 := (mul_le_mul' le_rfl hP).trans hΛ
  let η := ENNReal.ofReal ((J * (2 : ℝ)^(-h))/((G * (2 : ℝ)^h)/(4/5)))
  have hη : η = Λ * τ := referencePlanar_p115_branchingParameter_eq_scaled G J hG hJ h
  have hs₁ : η * δmass both ≤ 1 := by rw [hη, mul_assoc]; exact hn
  have hs₂ : η * δmass planar ≤ 1 := by rw [hη, mul_assoc]; exact hp
  let E := ∑' r, γ^r * ∑ u : U r, ENNReal.ofReal (a^u.val.card) *
    ∑ α : Fin u.val.card → Bool × Bool,
      let j := referencePlanar_p115_canonicalPin r u
      torusMass 0 u.val.card (lower r u.val.card α j - input r u.val.card α j)
  have hE : E ≤ (1/32 : ℝ≥0∞) * (δmass diff + K * e * δmass planar) +
      η * δmass both * δmass diff + (2+K) * e * δmass planar * (η * δmass planar) :=
    H w L hL M h σw N δ v G J ε γ hG.le hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix
      hK₂ hε hsmall hσ.le hσs hΓ hs₁ hs₂ hShell
  have hcarry : referencePlanar_p115_sourceFreeDefectNorm w L hL v M (h-1) (1+N) σ' δ ε γ ≤
      4 * (d + τ * E) :=
    referencePlanar_p115_sourceFree_carry_le w L hL v M h N σw σ' δ ε hσ hσ' hσ'le hδ hε γ
  have hEnorm : τ*E ≤ (1/32 : ℝ≥0∞) * (d + K*e*p) + (Λ*n)*d + (2+K)*e*p*(Λ*p) := by
    refine (mul_le_mul' le_rfl hE).trans_eq ?_
    rw [hη]
    dsimp [d,n,p]
    simp only [mul_add, add_mul]
    ac_rfl
  have hE' : τ*E ≤ (1/32 : ℝ≥0∞) * (d + K*e*B₀) + d + (2+K)*e*B₀ := by
    refine hEnorm.trans ?_
    refine add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hP))) ?_) ?_
    · simpa only [one_mul] using mul_le_mul' hn (le_rfl (a := d))
    · simpa only [mul_one] using mul_le_mul' (mul_le_mul' le_rfl hP) hp
  calc
    _ ≤ 4 * (d + ((1/32 : ℝ≥0∞) * (d + K*e*B₀) + d + (2+K)*e*B₀)) :=
      hcarry.trans (mul_le_mul' le_rfl (add_le_add le_rfl hE'))
    _ = (4 * (2 + (1/32 : ℝ≥0∞))) * d +
          4 * ((1/32 : ℝ≥0∞) * K + (2+K)) * B₀ * e := by
      rw [show (2 : ℝ≥0∞) = 1+1 by norm_num]
      simp only [mul_add, add_mul, one_mul, mul_one]
      ac_rfl
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply mul_le_mul' _ le_rfl
      rw [one_div]
      calc
        _ ≤ (4 : ℝ≥0∞) * (2 + (4 : ℝ≥0∞)⁻¹) :=
          mul_le_mul' le_rfl (add_le_add le_rfl (ENNReal.inv_le_inv.mpr (by norm_num)))
        _ = 9 := by
          rw [mul_add, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          norm_num

end TiltedIsing.Impl.RG
