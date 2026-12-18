-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularScalarCompactCutoff
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarSplit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # Summability of the finite-cutoff C.3 vacuum logarithm -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem scalarEdgeMass_ne_top (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) [IsFiniteMeasure μ.variation] :
    packet7C3ScalarEdgeMass L κ μ ≠ ⊤ := by
  let f (x : ReferenceUVSquareTorus L) := referenceUV_edgeWeight κ ‖x‖
  have hf : Continuous f := by unfold f referenceUV_edgeWeight; fun_prop
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have leB (x : ReferenceUVSquareTorus L) : referenceUV_torusScalarEdgeWeight L κ x ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x (mem_univ _)))
  exact ne_top_of_le_ne_top (by rw [lintegral_const]; finiteness) (lintegral_mono leB)

/-- The connected scalar vacuum series is absolutely summable at each
finite cutoff, on one compact-width coupling disc. The radius is independent
of the cutoff and period. The free term is used only at finite cutoff. -/
theorem nativeUVC3TopVacuumSeries_summable_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ γ > 0, ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : width ∈ K), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (h M : ℕ), h ≤ M → ∀ z : ℂ, ‖z‖ ≤ γ →
      Summable (fun r => ‖z^r * nativeUVC3TopVacuumCoefficient L width hL (hpos hw) top h M r‖) := by
  obtain ⟨κ,hκ,γ,hγ,A,hA,HC⟩ := nativeUVC3TopScalar_positiveCutoff_on_compact K hK hpos ε hε hsmall
  obtain ⟨C,_,_,hC,_,_,HP⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  refine ⟨γ,hγ,?_⟩
  intro L width _ hL hw hside top h M hh z hz
  let v := nativeUVTorusPotential L width hL (hpos hw)
  let hp := HP width hw L hL hside
  let D := referenceUV_torusScalarDisplacement L
  let R := fun U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ => packet7C3ScalarEdgeMass L κ (U.map D)
  let U r (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL (hpos hw) top h M r c
    (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
  let B r := ∑ c : Fin 2 → Bool, R (U r c)
  let V := nativeUVC3TopVacuumCoefficient L width hL (hpos hw) top h M
  let g := ENNReal.ofReal γ
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have hzero (r : ℕ) (c : Fin 2 → Bool) : nativeUVC3TopCoefficient L width hL (hpos hw) unit h h r c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1) = 0 :=
    nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (r := r) (q := 2) (f := 0)
      (by omega) L width hL (hpos hw)
      hp.continuous h c _ _
  have hNeg (U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) : R (-U) = R U := by
    change packet7C3ScalarEdgeMass L κ ((VectorMeasure.mapGm D) (-U)) = _
    rw [map_neg]
    simp only [R, packet7C3ScalarEdgeMass, VectorMeasure.variation_neg, VectorMeasure.mapGm_apply]
  have hEq (r : ℕ) : nativeUVC3TopTwoSourceDifferenceOrderMass L width hL (hpos hw)
      R unit top h h M r = B r := by
    unfold nativeUVC3TopTwoSourceDifferenceOrderMass B
    apply Finset.sum_congr rfl
    intro c _
    change R (nativeUVC3TopCoefficient L width hL (hpos hw) unit h h r c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1) - U r c) = R (U r c)
    rw [hzero, zero_sub, hNeg]
  have hB : (∑' r, g^(r+1)*B (r+1)) ≤ A := by
    have H := HC L width hL hw hside unit top h h M le_rfl hh
    change (∑' r, g^(r+1)*nativeUVC3TopTwoSourceDifferenceOrderMass L width hL (hpos hw)
      R unit top h h M (r+1)) ≤ A*(3/4 : ℝ≥0∞)^(h-h) at H
    simpa only [hEq, Nat.sub_self, pow_zero, mul_one] using H
  have hfin r c : IsFiniteMeasure (U r c).variation := by
    have : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
    exact topCoefficient_finiteVariation L hL width (hpos hw) hp.continuous top h M c _ (.inr 1)
  have hB₀ : B 0 ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.mpr (fun c _ => ?_)).ne
    have := hfin 0 c
    exact (scalarEdgeMass_ne_top L κ ((U 0 c).map D)).lt_top
  have hsum : (∑' r, g^r*B r) ≤ B 0+A := by
    rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, one_mul]
    exact add_le_add le_rfl hB
  have hg : ‖z‖ₑ ≤ g := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hz
  have hV (r : ℕ) : ‖V (r+1)‖ₑ ≤ 2*ENNReal.ofReal C * B r := by
    let c : Fin 2 → Bool := fun i => decide (i = 0)
    let ν := (U r c).map D
    let I := ∫ᵛ x, v x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]
    have H := nativeUVC3TopVacuumCoefficient_succ_eq_pinnedTrace L width hL (hpos hw)
      top h M r (by omega) C hp.continuous hp.even hp.supNorm
    change (↑(r+1) : ℂ) * V (r+1) = 2*I at H
    have hr : (1 : ℝ≥0∞) ≤ ‖(↑(r+1) : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have hpair : ‖I‖ₑ ≤ ENNReal.ofReal C * ν.variation Set.univ := by
      have ht : ‖I‖ₑ ≤ referenceUV_torusScalarTestNorm L v ν := by
        simpa [referenceUV_torusScalarTest, I] using referenceUV_torusScalarTest_pair_le L v ν 0 false
      exact ht.trans (referenceUV_torusScalarTestNorm_le_variation L v _ (fun z => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hp.supNorm z)) _)
    have hvar : ν.variation Set.univ ≤ B r := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun c => R (U r c)) (fun _ _ => zero_le)
        (Finset.mem_univ c))
      rw [← lintegral_one]
      exact lintegral_mono (referenceUV_torusScalarEdgeWeight_one_le L κ hκ.le)
    calc
      _ ≤ ‖(↑(r+1) : ℂ) * V (r+1)‖ₑ := by rw [enorm_mul]; exact le_mul_of_one_le_left' hr
      _ = 2*‖I‖ₑ := by rw [H, enorm_mul, ← ofReal_norm, Complex.norm_two]; norm_num
      _ ≤ _ := (mul_le_mul' le_rfl (hpair.trans (mul_le_mul' le_rfl hvar))).trans_eq (mul_assoc _ _ _).symm
  rw [← summable_nat_add_iff 1, ← tsum_enorm_ne_top_iff_summable_norm]
  have hresult : (∑' r, ‖z^(r+1)*V (r+1)‖ₑ) ≤ (g*(2*ENNReal.ofReal C))*(B 0+A) := by
    have h r : ‖z^(r+1)*V (r+1)‖ₑ ≤ (g*(2*ENNReal.ofReal C))*(g^r*B r) := by
      rw [enorm_mul, enorm_pow]
      exact (mul_le_mul' (pow_le_pow_left' hg _) (hV r)).trans_eq (by rw [pow_succ']; ring)
    refine (ENNReal.tsum_le_tsum h).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hsum
  have hcap : (g*(2*ENNReal.ofReal C))*(B 0+A) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)) (ENNReal.add_ne_top.mpr ⟨hB₀,hA⟩)
  exact ne_top_of_le_ne_top hcap hresult

end TiltedIsing.Impl.Reference
