-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusDegreeSeries
import Mathlib.Tactic

/-! # Fixed-period ultraviolet limits of the positive-field coefficients -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- At each fixed period the signed transported coefficient has a limit
in its weighted variation, including the collision strata. The same
limit works for every upper dilation. A smaller coupling radius sums all
orders with one geometric error constant on compact positive widths. -/
theorem nativeUVC3Top_positiveSeries_limit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ γ' > 0, ∀ (h q f : ℕ), 2 ≤ f → Even f → ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q),
      ∃ U : ℕ → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ,
      ∀ (top : NativeUVC3TopDilation) (M : ℕ), h ≤ M →
        (∑' r, ENNReal.ofReal (γ')^r * ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
          (U r - nativeUVC3TopCoefficient L width hL (hpos hw) top h M r χ α j).variation) ≤
          A*(3/4 : ℝ≥0∞)^(M-h) := by
  obtain ⟨κ,hκ,ρ,hρ,γ,hγ,N,hN,H⟩ := nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  let G := ENNReal.ofReal γ
  let G' := ENNReal.ofReal (γ/2)
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hG' : G⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hG
  have hdisc : G'*G⁻¹ < 1 := by
    change ENNReal.ofReal (γ/2) * (ENNReal.ofReal γ)⁻¹ < 1
    rw [← ENNReal.ofReal_inv_of_pos hγ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ γ/2),
      ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
    rw [show γ/2 * γ⁻¹ = 1/2 by field_simp]
    norm_num
  let θ : ℝ≥0∞ := 3/4
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (by unfold θ; finiteness) (by finiteness)).mp
    norm_num [θ, ENNReal.toReal_div]
  refine ⟨κ,hκ,γ/2,half_pos hγ,?_⟩
  intro h q f hf hef
  let τ := referenceUV_uvNormScale (h : ℤ)
  let ζ := referenceUV_sourceFugacity ρ (h : ℤ)
  let F := referenceUV_fermionFugacity ε (h : ℤ)
  let b := τ * (ζ^q*ENNReal.ofReal (F^f))
  have hb : b ≠ 0 := by
    unfold b τ ζ F referenceUV_uvNormScale referenceUV_sourceFugacity referenceUV_fermionFugacity
    positivity
  have hbt : b ≠ ⊤ := by
    unfold b τ ζ F referenceUV_uvNormScale referenceUV_sourceFugacity referenceUV_fermionFugacity
    finiteness
  let C := b⁻¹*ENNReal.ofReal (2*N)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hb) ENNReal.ofReal_ne_top
  let A := (C*(1-θ)⁻¹+C)*(1-G'*G⁻¹)⁻¹
  have hinv (x : ℝ≥0∞) (hx : x < 1) : (1-x)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hx).ne'
  refine ⟨A, ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC (hinv _ hθ),hC⟩) (hinv _ hdisc), ?_⟩
  intro width hw L _ hL hside χ α j
  let : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  let j₀ : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  let W (r : ℕ) (t : NativeUVC3TopDilation) (M : ℕ) (i : Fin f ⊕ Fin q) :=
    nativeUVC3TopCoefficient L width hL (hpos hw) t h M r χ α i
  obtain ⟨_,_,_,_,_,_,hp⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  have hv := (hp width hw L hL hside).continuous
  have hfinite (r : ℕ) (t t' : NativeUVC3TopDilation) (M M' : ℕ) (hh : h ≤ M) (hm : M ≤ M') :
      (∫⁻ x, w x ∂(W r t' M' j - W r t M j).variation) ≤ C*G⁻¹^r*θ^(M-h) := by
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL (hpos hw) t t' M M' h κ F
    let T i := ∫⁻ x, w x ∂(W r t' M' i - W r t M i).variation
    have hT : ENNReal.ofReal (F^f)*T j₀ ≤ D r q f := by
      unfold D nativeUVC3TopSteinerInputDifferenceMass
      rw [dite_eq_left (show 2 ≤ f ∧ Even f from ⟨hf,hef⟩)]
      dsimp only
      apply mul_le_mul' le_rfl
      let z (χ' : Fin q → Bool) (α' : Fin f → Bool × Bool) :=
        ∫⁻ x, w x ∂(nativeUVC3TopCoefficient L width hL (hpos hw) t' h M' r χ' α' j₀ -
          nativeUVC3TopCoefficient L width hL (hpos hw) t h M r χ' α' j₀).variation
      change z χ α ≤ ∑ χ', ∑ α', z χ' α'
      exact (Finset.single_le_sum (f := z χ) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
        (Finset.single_le_sum (f := fun χ' => ∑ α', z χ' α') (fun _ _ => zero_le) (Finset.mem_univ χ))
    have hAnchor : T j₀ = T j := by
      by_cases he : 0 < r+q
      · let : Nonempty (Fin (r+q)) := ⟨⟨0,he⟩⟩
        exact nativeUVC3TopCoefficient_difference_steinerMass_reanchor L width hL (hpos hw)
          t' t h M' M hv κ hef χ α j₀ j
      · have hz (t₀ : NativeUVC3TopDilation) (m : ℕ) (i : Fin f ⊕ Fin q) : W r t₀ m i = 0 :=
          nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt (by omega) L width hL (hpos hw)
            t₀ h m χ α i
        simp only [T,hz]
    have hR : G^r*ζ^q*D r q f ≤ referenceUV_uvJointMass G ζ D :=
      (ENNReal.le_tsum (f := fun a => G^a*ζ^q*D a q f) r).trans
        (referenceUV_uvJointMass_degreeSeries_le G ζ D q f)
    have hN' := (H γ hγ.le le_rfl width hw L hL hside).2 t t' h M M' hh hm
    have hB : (b*G^r)*T j ≤ ENNReal.ofReal (2*N)*θ^(M-h) := by
      calc
        (b*G^r)*T j = τ*((G^r*ζ^q)*(ENNReal.ofReal (F^f)*T j₀)) := by rw [hAnchor]; unfold b; ac_rfl
        _ ≤ τ*(G^r*ζ^q*D r q f) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hT)
        _ ≤ τ*referenceUV_uvJointMass G ζ D := mul_le_mul' le_rfl hR
        _ ≤ _ := by
          simpa only [θ, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*N),
            ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3/4),
            show ENNReal.ofReal (3/4 : ℝ) = 3/4 by norm_num [ENNReal.ofReal_div_of_pos]] using hN'
    have hcancel : (b*G^r)⁻¹*(b*G^r) = 1 :=
      ENNReal.inv_mul_cancel (mul_ne_zero hb (pow_ne_zero _ hG))
        (ENNReal.mul_ne_top hbt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    have Hb := mul_le_mul' (le_refl (b*G^r)⁻¹) hB
    rw [← mul_assoc, hcancel, one_mul] at Hb
    refine Hb.trans_eq ?_
    rw [ENNReal.mul_inv (Or.inl hb) (Or.inr (pow_ne_zero _ hG)), ENNReal.inv_pow]
    unfold C
    ac_rfl
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨U,hU⟩ := referenceUV_allDegree_limit_of_cutoff_increments
    (fun _ => (Fin f ⊕ Fin q) → ℝ × ℝ) (fun r n => W r unit (h+n) j) (fun _ => w)
    (fun _ => referenceUV_torusSteinerWeight_one_le L κ hκ.le) C G' G⁻¹ θ hC hG' hθ hdisc
    (fun r n => by
      have hn := hfinite r unit unit (h+n) (h+(n+1)) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel_left] using hn)
  refine ⟨U,?_⟩
  intro top M hM
  have hcenter : h+(M-h) = M := Nat.add_sub_of_le hM
  have hU' := (hU (M-h)).1
  rw [hcenter] at hU'
  let mass (V : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂V.variation
  have hsplit (r : ℕ) : mass (U r-W r top M j) ≤
      mass (U r-W r unit M j) + C*G⁻¹^r*θ^(M-h) := by
    have he : U r-W r top M j = (U r-W r unit M j)+(W r unit M j-W r top M j) := by abel
    unfold mass
    rw [he]
    refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add le_rfl (hfinite r top unit M M hM le_rfl)
  change (∑' r, G'^r * mass (U r-W r top M j)) ≤ A*θ^(M-h)
  calc
    _ ≤ ∑' r, G'^r * (mass (U r-W r unit M j) + C*G⁻¹^r*θ^(M-h)) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
    _ = (∑' r, G'^r * mass (U r-W r unit M j)) +
        (C*θ^(M-h))*(1-G'*G⁻¹)⁻¹ := by
      simp_rw [mul_add, ENNReal.tsum_add]
      congr 1
      have he (r : ℕ) : G'^r*(C*G⁻¹^r*θ^(M-h)) =
          (C*θ^(M-h))*(G'*G⁻¹)^r := by
        rw [mul_pow]
        ring
      simp_rw [he]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ _ := by
      refine (add_le_add hU' le_rfl).trans_eq ?_
      unfold A
      ring

end TiltedIsing.Impl.Reference
