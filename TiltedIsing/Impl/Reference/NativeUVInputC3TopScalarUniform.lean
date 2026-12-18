-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBoundaryScalarUniform
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopInteriorScalarUniform
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # The compact-width C.3 scalar shell bound

Lemma 5.49 [`lem:gaussian-uv-input`]. The common smaller radius and weight cover both the
integer shells and the transported upper boundary.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem scalarShellWeight_mono {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    {c c' : ℝ} (h : c ≤ c') (x : I → X) : nativeUVWeight c x ≤ nativeUVWeight c' x := by
  classical
  let s := Finset.univ.image x
  have hlen : 0 ≤ nativeUVTreeLength s := by
    unfold nativeUVTreeLength
    apply Real.sInf_nonneg
    rintro _ ⟨T, _, rfl⟩
    unfold referenceUV_steinerTreeCost
    exact Finset.sum_nonneg fun e _ => steinerEdge_nonneg s e
  unfold nativeUVWeight
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hlen)) (sq_nonneg _))

private theorem scalarShellMass_mono (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (top : NativeUVC3TopDilation) {c c' : ℝ} (hc : c ≤ c')
    (h M m r : ℕ) :
    nativeUVC3TopScalarShellMass L w hL hw top c h M m r ≤
      nativeUVC3TopScalarShellMass L w hL hw top c' h M m r := by
  unfold nativeUVC3TopScalarShellMass
  by_cases hm : 0 < m
  · simp only [dif_pos hm, nativeUVFamilyMass]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      lintegral_mono fun x => scalarShellWeight_mono hc (referenceUV_toSquareTorus L ∘ x)
  · simp only [dif_neg hm, le_refl]

/-- The scalar shell increment has bound `C b⁻ᵐ 2^(h(2-m))` on the
entire compact-width C.3 band. The constants precede the width, period,
real upper dilation, cutoff and both orders. -/
theorem nativeUVC3TopScalarShellMass_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ c > 0, ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M h : ℕ), 1 ≤ h → h ≤ M+1 →
      ∀ m : ℕ,
        (∑' r, (ENNReal.ofReal γ)^r *
          nativeUVC3TopScalarShellMass L w hL (hpos hw) top c h M m r) ≤
          ENNReal.ofReal (C*b⁻¹^m*(2 : ℝ)^((h : ℤ)*(2-(m : ℤ)))) := by
  obtain ⟨c₁,hc₁,b₁,hb₁,γ₁,hγ₁,C₁,hC₁,H₁⟩ :=
    nativeUVC3TopScalarShellMass_interior_on_compact K hK hpos ε hε hsmall
  obtain ⟨c₂,hc₂,b₂,hb₂,γ₂,hγ₂,C₂,hC₂,H₂⟩ :=
    nativeUVC3TopScalarShellMass_boundary_on_compact K hK hpos
  let c := min c₁ c₂
  let b := min b₁ b₂
  let γ := min γ₁ γ₂
  let C := max C₁ C₂
  have hb : 0 < b := lt_min hb₁ hb₂
  refine ⟨c,lt_min hc₁ hc₂,b,hb,γ,lt_min hγ₁ hγ₂,C,hC₁.trans_le (le_max_left _ _),?_⟩
  intro w hw L _ hL hside top M h hh hM m
  have transfer (c' b' γ' C' : ℝ) (hc' : c ≤ c') (hb' : b ≤ b') (hγ' : γ ≤ γ')
      (hC' : C' ≤ C) (hC'₀ : 0 ≤ C')
      (H : (∑' r, (ENNReal.ofReal γ')^r *
        nativeUVC3TopScalarShellMass L w hL (hpos hw) top c' h M m r) ≤
        ENNReal.ofReal (C'*b'⁻¹^m*(2 : ℝ)^((h : ℤ)*(2-(m : ℤ))))) :
      (∑' r, (ENNReal.ofReal γ)^r *
        nativeUVC3TopScalarShellMass L w hL (hpos hw) top c h M m r) ≤
        ENNReal.ofReal (C*b⁻¹^m*(2 : ℝ)^((h : ℤ)*(2-(m : ℤ)))) := by
    have hb'pos := hb.trans_le hb'
    have hrad : b'⁻¹^m ≤ b⁻¹^m :=
      pow_le_pow_left₀ (by positivity : 0 ≤ b'⁻¹) (inv_anti₀ hb hb') _
    refine (ENNReal.tsum_le_tsum fun r => mul_le_mul'
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hγ') r)
      (scalarShellMass_mono L w hL (hpos hw) top hc' h M m r)).trans
      (H.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hC' hrad (by positivity) (hC'₀.trans hC')) (by positivity)
  by_cases hin : h ≤ M
  · exact transfer c₁ b₁ γ₁ C₁ (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
      (le_max_left _ _) hC₁.le (H₁ w hw L hL hside top M h hh hin m)
  · have he : h = M+1 := by omega
    apply transfer c₂ b₂ γ₂ C₂ (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
      (le_max_right _ _) hC₂.le
    rw [he]
    exact H₂ w hw L hL hside top M m

end TiltedIsing.Impl.Reference
