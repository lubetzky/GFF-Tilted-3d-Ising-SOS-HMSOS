-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPhysicalWickStep
import Mathlib.Tactic

/-! # Reality of the Taylor subtraction and field change, the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section
open scoped ComplexConjugate BigOperators
namespace TiltedIsing.Impl.RG

@[simp] theorem criticalQuarticExchange_labelSign (a : Fin 4) :
    jetLabelSign (criticalQuarticExchange a) = jetLabelSign a := by
  fin_cases a <;> rfl

/-- Reality in position space becomes reflection of the entire symbol,
including the Fourier phase and the derivative factors. -/
theorem JetKernel.PhysicalReal.symbol_reflect
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.PhysicalReal)
    (n : ℕ) (a : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) :
    K.symbol n (criticalQuarticExchange ∘ a) (-q) = conj (K.symbol n a q) := by
  unfold JetKernel.symbol
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul]
  congr 1
  · rw [Complex.conj_tsum]
    apply tsum_congr
    intro x
    have hk : K.value (n + 1) (fun i => ((criticalQuarticExchange ∘ a) i, m i)) x.val =
        conj (K.value (n + 1) (fun i => (a i, m i)) x.val) :=
      hK (n + 1) (fun i => (a i, m i)) x.val
    rw [map_mul, ← Complex.exp_conj, hk]
    congr 1
    congr 1
    simp only [map_sum, map_mul, Complex.conj_I, Complex.conj_ofReal, Function.comp_apply,
      criticalQuarticExchange_labelSign, Pi.neg_apply]
    have hn (i : Fin (n + 1)) :
        momentumPairing (-q i) (rgIntegerDisplacement (x.val i)) =
          -momentumPairing (q i) (rgIntegerDisplacement (x.val i)) := by
      simp [momentumPairing]
      ring
    simp_rw [hn, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
    ring
  · unfold jetWordMultiplier
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    unfold jetLegMultiplier
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b _
    simp only [map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Function.comp_apply, criticalQuarticExchange_labelSign, Pi.neg_apply]
    congr 1
    have he : jetMomentumCoordinate (-q i) b = -jetMomentumCoordinate (q i) b := by
      fin_cases b <;> rfl
    rw [he, mul_neg, Complex.ofReal_neg, mul_neg, neg_mul]

/-- A real kernel has real physical local coefficients. -/
theorem JetKernel.PhysicalReal.localReadout
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.PhysicalReal) (s : ℝ) :
    CriticalLocalCoefficientsReal (K.localReadout s) := by
  apply K.localReadout_real_of_conjugateSymbols s
  · intro w q
    have hl : criticalQuarticExchange ∘ jetQuadraticLabels w =
        jetQuadraticLabels (criticalFermiExchange w) := by
      funext i
      fin_cases w <;> fin_cases i <;> rfl
    simpa only [hl, Pi.neg_def] using hK.symbol_reflect 1 (jetQuadraticLabels w) (fun _ => q)
  · simpa only [Function.comp_id, neg_zero] using
      hK.symbol_reflect 3 (id : Fin 4 → Fin 4) 0

/-- Real field normalizations preserve the position-space reality. -/
theorem JetKernel.PhysicalReal.normalize
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.PhysicalReal) (ζ : ℝ) :
    (K.normalize (ζ : ℂ)).PhysicalReal := by
  intro n a x
  simp only [JetKernel.normalize, hK n a x, map_mul, map_pow, map_inv₀, Complex.conj_ofReal]

/-- Flavor exchange on an on-site alternating coefficient is column
exchange on its defining determinant. -/
private theorem critical_onsite_delta
    {n : ℕ} (b a : Fin n → JetLeg) :
    jetWordDelta b (criticalJetLegExchange ∘ a) =
      conj (jetWordDelta (criticalJetLegExchange.symm ∘ b) a) := by
  let M : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => if a i = criticalJetLegExchange.symm (b j) then 1 else 0
  change _ = conj M.det
  rw [(starRingEnd ℂ).map_det]
  unfold jetWordDelta
  congr 1
  ext i j
  have he : criticalJetLegExchange (a i) = b j ↔
      a i = criticalJetLegExchange.symm (b j) :=
    criticalJetLegExchange.eq_symm_apply.symm
  change (if criticalJetLegExchange (a i) = b j then (1 : ℂ) else 0) =
    conj (if a i = criticalJetLegExchange.symm (b j) then (1 : ℂ) else 0)
  by_cases h : a i = criticalJetLegExchange.symm (b j)
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, map_one]
  · rw [ite_eq_right (fun hh => h (he.mp hh)), ite_eq_right h, map_zero]

private theorem critical_localQuadratic_exchange
    (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (m : JetMultiIndex) (c : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (jetLocalQuadratic p w m c).value n (criticalJetLegExchange ∘ a) x =
      conj ((jetLocalQuadratic p (criticalFermiExchange w) m (conj c)).value n a x) := by
  by_cases hn : n = 2
  · subst n
    have he : criticalJetLegExchange.symm ∘ jetQuadraticWord w m =
        jetQuadraticWord (criticalFermiExchange w) m := by
      funext i
      fin_cases w <;> fin_cases i <;> rfl
    simp only [jetLocalQuadratic, JetKernel.onsite_value, critical_onsite_delta, he]
    split_ifs <;> simp
  · simp [jetLocalQuadratic, JetKernel.onsite, hn]

private theorem critical_localQuartic_real
    (p : Fin 2 → ℝ × ℝ) (c : ℂ) (hc : conj c = c) :
    (jetLocalQuartic p c).PhysicalReal := by
  intro n a x
  by_cases hn : n = 4
  · subst n
    have he : criticalJetLegExchange.symm ∘ jetQuarticWord =
        jetQuarticWord ∘ criticalQuarticExchange := by
      funext i
      fin_cases i <;> rfl
    have hd : jetWordDelta (jetQuarticWord ∘ criticalQuarticExchange) a =
        jetWordDelta jetQuarticWord a := by
      let M : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if a i = jetQuarticWord j then 1 else 0
      change (M.submatrix id criticalQuarticExchange).det = M.det
      rw [Matrix.det_permute' criticalQuarticExchange, criticalQuarticExchange_sign]
      simp
    simp only [jetLocalQuartic, JetKernel.onsite_value, critical_onsite_delta, he, hd]
    split_ifs <;> simp [hc]
  · simp [jetLocalQuartic, JetKernel.onsite, hn]

/-- The physical reality relations are preserved by the literal local
Taylor polynomial. The white-leg factor i compensates the slope sign. -/
theorem JetKernel.localize_physicalReal
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    (hl : CriticalLocalCoefficientsReal l) :
    (JetKernel.localize p s l).PhysicalReal := by
  intro n a x
  have hmass (w : Fin 2) :
      conj ((s : ℂ) * l.nu w) = (s : ℂ) * l.nu (criticalFermiExchange w) := by
    rw [map_mul, Complex.conj_ofReal, hl.1]
  have hslope (w b : Fin 2) :
      conj (Complex.I * l.slope w b) = Complex.I * l.slope (criticalFermiExchange w) b := by
    rw [map_mul, Complex.conj_I, hl.2.1]
    ring
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, map_add, map_sum,
    critical_localQuadratic_exchange, hmass, hslope]
  rw [critical_localQuartic_real p _ hl.2.2 n a x]
  simp only [Fin.sum_univ_two, Fintype.sum_prod_type]
  change (_ + _ + _) = (_ + _ + _)
  have h₀ : criticalFermiExchange 0 = 1 := rfl
  have h₁ : criticalFermiExchange 1 = 0 := rfl
  simp only [h₀, h₁]
  abel

end TiltedIsing.Impl.RG
