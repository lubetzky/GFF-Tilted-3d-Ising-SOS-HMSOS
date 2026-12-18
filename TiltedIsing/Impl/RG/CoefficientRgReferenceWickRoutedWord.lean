-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexSymbols
import all TiltedIsing.Impl.RG.CoefficientRgReferenceContractedRouting
import Mathlib.Tactic

/-! # Complete incoming Fourier words on a routed Wick branch -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The routed exponent on a shifted line is the same black-to-white
phase as the physical Wick covariance. -/
theorem referenceWickAngularMomentum_shellPhase
    (w : Fin 2) (p : ReferenceSamplingPlane) (x : ℤ × ℤ) :
    let q := referenceWickAngularMomentum p
    jetShellPhase (jetBlackLabel w) ⟨q.1, q.2⟩ (jetShellSite x) =
      Complex.exp (referenceLatticeFourierPairing p ![x.1, x.2]) := by
  intro q
  rw [← referenceWickAngularMomentum_character]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [shellPhase_eq_occurrencePhase]
  have hb : jetLabelSign (jetBlackLabel w) = 1 := by fin_cases w <;> rfl
  simp only [hb, one_mul]
  rfl

/-- At fixed routed momenta the retained and paired phases form the
complete incoming-word phase. The leg jets likewise form its complete
ordered derivative factor. Both identities use the same momentum for
the black and white ends of each Wick line. They apply on every
reciprocal branch, including the branch selected by exact conservation
for original local vertices (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem referenceWickRoutedWord_factors
    {T E : Type*} [Fintype T] [Fintype E] {n : ℕ}
    (π : (T ⊕ (E ⊕ E)) ≃ Fin n) (α : Fin n → Fin 4)
    (w : E → Fin 2) (u : T → ℝ × ℝ) (p : E → ReferenceSamplingPlane)
    (m : Fin n → JetMultiIndex) (x : Fin n → ℤ × ℤ)
    (hb : ∀ e, α (π (Sum.inr (Sum.inl e))) = jetBlackLabel (w e))
    (hw : ∀ e, α (π (Sum.inr (Sum.inr e))) = jetWhiteLabel (w e)) :
    let b (e : E) := π (Sum.inr (Sum.inl e))
    let c (e : E) := π (Sum.inr (Sum.inr e))
    let q := referenceWickAngularMomentum ∘ p
    let k := Sum.elim u (Sum.elim q q) ∘ π.symm
    jetSymbolPhase α k x =
      (∏ t, renormalizedLatticeCharacter (jetLabelSign (α (π (Sum.inl t))) • u t) (x (π (Sum.inl t)))) *
        ∏ e, Complex.exp (referenceLatticeFourierPairing (p e)
          ![(x (b e) - x (c e)).1, (x (b e) - x (c e)).2]) ∧
    jetWordMultiplier α m k =
      (∏ t, jetLegMultiplier (α (π (Sum.inl t))) (m (π (Sum.inl t))) (u t)) *
        ∏ e, jetLegMultiplier (jetBlackLabel (w e)) (m (b e)) (q e) *
          jetLegMultiplier (jetWhiteLabel (w e)) (m (c e)) (q e) := by
  intro b c q k
  constructor
  · have h := jetSymbolPhase_wickRouting π α w u (fun e => ⟨(q e).1, (q e).2⟩) x hb hw
    have hext (t : T) :
        renormalizedLatticeCharacter (jetLabelSign (α (π (Sum.inl t))) • u t) (x (π (Sum.inl t))) =
        Complex.exp (Complex.I * ((jetLabelSign (α (π (Sum.inl t))) *
          momentumPairing (u t) (rgIntegerDisplacement (x (π (Sum.inl t)))) : ℝ) : ℂ)) := by
      unfold renormalizedLatticeCharacter momentumPairing sourceMomentumDot
      apply congrArg (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
      let d := jetLabelSign (α (π (Sum.inl t)))
      let y := rgIntegerDisplacement (x (π (Sum.inl t)))
      change (d * (u t).1) * y.1 + (d * (u t).2) * y.2 =
        d * ((u t).1 * y.1 + (u t).2 * y.2)
      ring
    simp only [hext]
    refine h.trans (congrArg (_ * ·) ?_)
    apply Finset.prod_congr rfl
    intro e _
    exact referenceWickAngularMomentum_shellPhase (w e) (p e) (x (b e) - x (c e))
  · unfold jetWordMultiplier
    rw [← π.prod_comp (fun i => jetLegMultiplier (α i) (m i) (k i)), Fintype.prod_sum_type,
      Fintype.prod_sum_type, Finset.prod_mul_distrib]
    simp only [k, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      hb, hw, b, c]

end TiltedIsing.Impl.RG
