-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopHigherScalarSum
import all TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
import Mathlib.Tactic

/-! # Signed higher scalar cutoff differences on the actual C.3 band

The common upper comparison depth includes the partial top of the shorter
run and the remaining upper shells of the longer run.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The absolute upper scalar bounds and the signed interior estimates
give the cutoff rate at each source order at least three. -/
theorem nativeUVC3TopHigherScalar_cutoff_le_of_shellBudgets
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (hEdge : ∀ k cut, 1 ≤ k → k ≤ cut → ∀ ω,
      (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (cut+1) k ω κ z ∂volume) ≤
        ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ))))
    (γ B D P : ℝ≥0∞) {q : ℕ} (hq : 3 ≤ q) (j : Fin q) :
    let lam := ENNReal.ofReal (C/1000)
    let τ (k : ℕ) := referenceUV_uvNormScale (k : ℤ)
    let ζ (k : ℕ) := referenceUV_sourceFugacity ρ k
    let A (k : ℕ) := referenceUV_fermionFugacity ε k
    let abs t cut k := τ k * referenceUV_uvJointMass γ (ζ k)
      (nativeUVC3TopSteinerInputMass L width hL hw t cut k κ (A k))
    let diff k := τ k * referenceUV_uvJointMass γ (ζ k)
      (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' k κ (A k))
    let W t cut k := fun r (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) =>
      nativeUVC3TopCoefficient L width hL hw t k cut r χ α (.inr j)
    let mass := referenceUV_uvScalarSeries (q := q) L κ γ
    let p := ENNReal.ofReal (ρ⁻¹^q)
    lam*B ≤ 1 →
    (∀ k, h < k → k ≤ M → abs top M k ≤ B) →
    (∀ k, h < k → k ≤ M' → abs top' M' k ≤ B) →
    (∀ k, h < k → k ≤ M → diff k ≤ D*(3/4 : ℝ≥0∞)^(M-k)) →
    mass (W top M M) ≤ P*(1/2 : ℝ≥0∞)^M →
    mass (W top' M' M') ≤ P*(1/2 : ℝ≥0∞)^M' →
    mass (fun r χ α => W top' M' h r χ α - W top M h r χ α) ≤
      (2*P+2*p*((1/32 : ℝ≥0∞)*B+lam*B^2/2)+2*p*((1/32 : ℝ≥0∞)+lam*B)*D)*
        (1/2 : ℝ≥0∞)^h*(3/4 : ℝ≥0∞)^(M-h) := by
  intro lam τ ζ A abs diff W mass p hLam hAbs hAbs' hDiff htop htop'
  let S := (1/32 : ℝ≥0∞)*B+lam*B^2/2
  let T := (1/32 : ℝ≥0∞)+lam*B
  let s (k : ℕ) := (1/2 : ℝ≥0∞)^k
  let F (k : ℕ) := fun r χ α => W top' M' k r χ α - W top M k r χ α
  have hlong : mass (W top' M' M) ≤ (P+2*(p*S))*s M := by
    have H := nativeUVC3ScalarSeries_le_of_geometricIncrements L κ γ (W top' M') M M' hcut
      P (p*S) 1 (by
        apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_div]) htop'
    rw [one_pow, mul_one] at H
    apply H
    intro k hk hk'
    rw [one_pow, mul_one]
    have Hk := nativeUVC3TopScalarIncrement_le_of_mass L width hL hw hside top' M' k
      (by omega) hk' hv κ ε ρ C hκ hε hρ hC hsmall (hEdge k M' (by omega) hk')
      γ B j hLam (hAbs' k (by omega) hk')
    refine Hk.trans ((mul_le_mul' (nativeUVC3ScalarScale_le (k := k) hq hρ) le_rfl).trans_eq ?_)
    change (p*s k)*S = (p*S)*s k
    ac_rfl
  have hupper : mass (F M) ≤ (2*P+2*(p*S))*s M := by
    have H : mass (F M) ≤ mass (W top' M' M) + mass (W top M M) := by
      simpa only [F, mass, ← sub_eq_add_neg, referenceUV_uvScalarSeries, VectorMeasure.variation_neg] using
        scalar_series_add_le L κ γ (W top' M' M) (fun r χ α => -W top M M r χ α)
    exact H.trans ((add_le_add hlong htop).trans_eq (by ring))
  refine (nativeUVC3ScalarSeries_le_of_geometricIncrements L κ γ F h M hh _
    (p*T*D) (3/4) le_rfl hupper ?_).trans_eq (by unfold S T; ring)
  intro k hk hk'
  have H := nativeUVC3TopScalarIncrement_difference_le_of_mass L width hL hw hside top top'
    M M' k (by omega) hk' hcut hv κ ε ρ C hκ hε hρ hC hsmall
    (hEdge k M' (by omega) (hk'.trans hcut)) γ B j hLam (hAbs' k hk (hk'.trans hcut))
    (hAbs k hk hk')
  have he (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :
      F (k-1) r χ α - F k r χ α =
        (W top' M' (k-1) r χ α - W top' M' k r χ α) -
          (W top M (k-1) r χ α - W top M k r χ α) := by
    unfold F
    abel
  simp_rw [he]
  refine H.trans ((mul_le_mul' (nativeUVC3ScalarScale_le (k := k) hq hρ)
    (mul_le_mul' le_rfl (hDiff k hk hk'))).trans_eq ?_)
  change (p*s k)*(T*(D*(3/4 : ℝ≥0∞)^(M-k))) = _
  ac_rfl

end TiltedIsing.Impl.Reference
