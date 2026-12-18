-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularHalfGaussianFree
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopCalibratedCutoff
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import all TiltedIsing.Impl.Reference.C3AnnularFourSourceCutoff
import Mathlib.Tactic

/-! # Compact-width raw cutoff decay at positive coupling order -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The positive coupling orders of the unsmoothed two-source scalar have
summable signed cutoff differences on the compact width family. Constants
are chosen before both upper dilations, the width, and the real period. -/
theorem nativeUVC3TopScalar_positiveCutoff_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : width ∈ K), 1 ≤ L →
      ∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
      let R := fun U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ =>
        packet7C3ScalarEdgeMass L κ (U.map (referenceUV_torusScalarDisplacement L))
      (∑' r, ENNReal.ofReal γ^(r+1) *
        nativeUVC3TopTwoSourceDifferenceOrderMass L width hL (hpos hw) R top top' h M M' (r+1)) ≤
        A*(3/4 : ℝ≥0∞)^(M-h) := by
  let half (w : ℝ) := w / Real.sqrt 2
  let J := K ∪ half '' K
  have hJ : IsCompact J := hK.union (hK.image (continuous_id.div_const _))
  have hJpos : J ⊆ Ioi 0 := by
    intro w hw
    rcases hw with hw | ⟨w₀, hw₀, rfl⟩
    · exact hpos hw
    · exact div_pos (hpos hw₀) (by positivity)
  obtain ⟨κ,hκ,C,hC,B,hB,B',hB',K₄,hK₄,hEdge,hStart,hFree⟩ :=
    nativeUVC3Top_spatialBudgets_on_compact J hJ hJpos
  obtain ⟨C₀,V,D,hC₀,hV,hD,hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact J hJ hJpos κ hκ.le
  obtain ⟨N,hN,hLam,hIstep⟩ := nativeUVC3Top_chooseScaleCap C hC.le
  obtain ⟨η,hη,hTop⟩ := hStart ε (N/4) hε (by positivity)
  let ρ := η/2
  have hρ : 0 < ρ := half_pos hη
  have hρη : ρ ≤ η := by unfold ρ; linarith
  obtain ⟨bare,hInd⟩ := nativeUVC3TopUniformMass_of_scaleBudgets
  obtain ⟨η',hη',hCoupling⟩ := nativeUVC3Top_chooseScaleCouplingRadius C C₀ V B K₄.toReal N ε ρ
    bare hC.le hC₀ hV hB.le ENNReal.toReal_nonneg hN hε hρ
  obtain ⟨η'',hη'',hCutoff⟩ := nativeUVC3Top_cutoffRadius_of_absoluteBudgets κ ε ρ C C₀ V D
    B B' N K₄ hK₄ hκ.le hε hρ hC.le hC₀ hN hsmall hLam
  let cap := ENNReal.ofReal N
  let lam := ENNReal.ofReal (C/1000)
  let p := ENNReal.ofReal (ρ⁻¹^4)
  let δ₄ := p*((1/32 : ℝ≥0∞)*cap + lam*cap^2/2)
  let T₀ := K₄+δ₄
  let T₁ := 2*K₄+δ₄+2*p*ENNReal.ofReal (2*N)
  let a := 576*ENNReal.ofReal C₀
  let W := ENNReal.ofReal V
  let Y := 2*(ENNReal.ofReal B + a*T₀*W)
  let E := 2*(ENNReal.ofReal B' + a*T₁*W)
  let S := 2*(ENNReal.ofReal B' + a*T₁*W + 64*(Y*E))
  let U := a*T₁ + 64*(S*Y+Y*S)
  have hYfin : 128*Y ≠ ⊤ := by unfold Y a T₀ W δ₄ p cap lam; finiteness
  have hT₁fin : T₁ ≠ ⊤ := by unfold T₁ δ₄ p cap lam; finiteness
  have hYfin' : Y ≠ ⊤ := by unfold Y a T₀ W δ₄ p cap lam; finiteness
  have hEfin : E ≠ ⊤ := by unfold E a W; finiteness
  have hSfin : S ≠ ⊤ := by unfold S a W; finiteness
  have hU : U ≠ ⊤ := by unfold U a; finiteness
  obtain ⟨_,_,η''',hη''',_,hR⟩ := cutoffRadius N hN (128*Y) hYfin
  let γ := min (min η η') (min η'' η''')
  have hγ : 0 < γ := lt_min (lt_min hη hη') (lt_min hη'' hη''')
  refine ⟨κ,hκ,γ,hγ,U,hU,?_⟩
  intro L width _ hL hw hside top top' h M M' hh hMM R
  let G := ENNReal.ofReal γ
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let re := (3/4 : ℝ≥0∞)^(M-h)
  let τ (k : ℕ) := referenceUV_uvNormScale (k : ℤ)
  let ζ (k : ℕ) := referenceUV_sourceFugacity ρ (k : ℤ)
  let F (k : ℕ) := referenceUV_fermionFugacity ε (k : ℤ)
  let abs t cut k := τ k * referenceUV_uvJointMass G (ζ k)
    (nativeUVC3TopSteinerInputMass L width hL (hpos hw) t cut k κ (F k))
  have hwJ : width ∈ J := Or.inl hw
  have hw' : half width ∈ J := Or.inr (Set.mem_image_of_mem half hw)
  let hv := hPotential width hwJ L hL hside
  let hu := hPotential (half width) hw' L hL hside
  have hγη := (min_le_left _ _ : γ ≤ min η η').trans (min_le_left _ _)
  have hγη' := (min_le_left _ _ : γ ≤ min η η').trans (min_le_right _ _)
  have hγη'' := (min_le_right _ _ : γ ≤ min η'' η''').trans (min_le_left _ _)
  have hγη''' := (min_le_right _ _ : γ ≤ min η'' η''').trans (min_le_right _ _)
  obtain ⟨hG,_,hSmall⟩ := hR γ hγ.le hγη'''
  have hYS : G*64*(Y+Y) ≤ 1/2 := by
    change G*(128*Y) ≤ 1/2 at hSmall
    exact (show G*64*(Y+Y) = G*(128*Y) by ring).le.trans hSmall
  have hY₁ : G*64*Y ≤ 1/2 :=
    (mul_le_mul' le_rfl (show Y ≤ Y+Y from le_add_right le_rfl)).trans hYS
  have hLam₁ : lam*cap ≤ 1 := hLam.trans (by norm_num)
  have hLam' : (1/32 : ℝ≥0∞)+lam*cap ≤ 1 := by
    refine (add_le_add le_rfl hLam).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add, ENNReal.toReal_div]
  have htop (t : NativeUVC3TopDilation) (k : ℕ) :=
    hTop γ ρ hγ.le hγη hρ.le hρη width hwJ L hL hside t k
  have hLine (k cut : ℕ) (_ : 1 ≤ k) (hk : k ≤ cut) (ω : Bool) :=
    hEdge L hL hside (cut+1) (k : ℤ) (by omega) (by omega) ω
  have hV' := (referenceUV_torusPotentialEdgeBudget_eq L κ _ hv.continuous hv.even).le.trans hv.variation
  obtain ⟨hY,hP⟩ := hCoupling γ hγ.le hγη'
  rw [ENNReal.ofReal_toReal hK₄] at hY hP
  have hAbs (t : NativeUVC3TopDilation) (cut k : ℕ) (hk : k ≤ cut) :
      τ k * referenceUV_uvIrrelevantJointMass G (ζ k)
        (nativeUVC3TopSteinerInputMass L width hL (hpos hw) t cut k κ (F k)) ≤ ENNReal.ofReal (N/4) ∧
        abs t cut k ≤ cap := by
    have htI :=
      (mul_le_mul' (le_refl (τ cut)) (uvIrrelevantJointMass_le_jointMass G (ζ cut)
        (nativeUVC3TopSteinerInputMass L width hL (hpos hw) t cut cut κ (F cut)))).trans (htop t cut).1
    have htJ := (htop t cut).1.trans (ENNReal.ofReal_le_ofReal (show N/4 ≤ N by linarith))
    exact hInd L width hL (hpos hw) hside t cut hv.continuous hv.even κ ε ρ C C₀ hκ.le hε hρ
      hC.le hC₀ hv.supNorm hsmall (fun k hk hk' => hLine k cut hk hk') G (ENNReal.ofReal (N/4)) cap
      (ENNReal.ofReal B) K₄ W W (ENNReal.ofReal (N/4)) hLam₁ hIstep htJ htI hY hP
      (fun k hk => (hFree width hwJ L hL hside t t k cut cut hk le_rfl hv.continuous).1)
      (fun k _ => (htop unit k).1) ((htop t cut).2 1) hv.variation hV' k hk
  have hSigned (k : ℕ) (hk : k ≤ M) :=
    hCutoff γ hγ.le hγη'' L width hL (hpos hw) hside hv
      (fun k cut hk hk' => hLine k cut hk hk') (fun t k n hk => (hAbs t n k hk).2)
      (fun t k => (htop t k).2 1)
      (fun t t' k n n' hk hk' => hFree width hwJ L hL hside t t' k n n' hk hk' hv.continuous)
      top top' k M M' hk hMM
  have hrate (k : ℕ) :
      ENNReal.ofReal ((2*N)*(3/4 : ℝ)^(M-k)) = ENNReal.ofReal (2*N)*(3/4 : ℝ≥0∞)^(M-k) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have htδ := nativeUVC3TopFourSourceDifferenceSeries_cutoffDecay_of_mass L width hL (hpos hw) hside
    top top' M M' h hh hMM hv.continuous κ ε ρ C hκ.le hε hρ hC.le hsmall
    (fun k hk hm => hLine k M' hk hm) G cap (ENNReal.ofReal (2*N)) K₄ hLam₁ hLam'
    (fun k _ hk => (hAbs top M k hk).2) (fun k _ hk => (hAbs top' M' k hk).2)
    (fun k _ hk => (hSigned k hk).trans_eq (hrate k)) ((htop top M).2 1) ((htop top' M').2 1)
  change (∑' r, G^r*nativeUVC3TopFourSourceDifferenceOrderMass L width hL (hpos hw) top top' h M M' κ r)
    ≤ T₁*re at htδ
  have hτ k : τ k ≤ 1 := by
    unfold τ
    rw [uvNormScale_nat]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hτM : τ M ≤ re := by
    unfold τ re
    rw [uvNormScale_nat]
    have ha : (1/4 : ℝ≥0∞) ≤ 3/4 := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have ha' : (3/4 : ℝ≥0∞) ≤ 1 := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    exact (pow_le_pow_left' ha _).trans (pow_le_pow_right_of_le_one' ha' (Nat.sub_le _ _))
  let y t cut := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv.continuous
    t unit h cut h κ
  let dy := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv.continuous
    top top' h M M' κ
  have ht₀ t cut (hk : h ≤ cut) :
      (∑' r, G^r*nativeUVC3TopFourSourceDifferenceOrderMass L width hL (hpos hw) t unit h cut h κ r)
        ≤ T₀*τ h :=
    (nativeUVC3TopFourSourceSeries_le_of_shellMass_and_partialTop L width hL (hpos hw) hside
      t cut h hk hv.continuous κ ε ρ C hκ.le hε hρ hC.le hsmall
      (fun k hk' hk'' => hLine k cut (by omega) hk'') G cap K₄ hLam₁
      (fun k _ hk' => (hAbs t cut k hk').2) ((htop t cut).2 1)).trans_eq (mul_comm _ _)
  have hy t cut (hk : h ≤ cut) : (∑' r, G^r*y t cut r) ≤ Y := by
    have H := nativeUVC3TopSmoothedScalarSeries_le_of_scaledMasses
      L width hL (hpos hw) t h cut (by omega) hv.continuous hv.even C₀ hC₀ hv.supNorm κ hκ.le
      G (ENNReal.ofReal B) T₀ W hv.variation
      (hFree width hwJ L hL hside t t h cut cut hk le_rfl hv.continuous).1 (ht₀ t cut hk)
    let Y' := 2*(ENNReal.ofReal B+G*((576*ENNReal.ofReal C₀*W)*T₀))
    have hY' : Y' ≤ Y := by
      unfold Y' Y a
      exact mul_le_mul' le_rfl (add_le_add le_rfl ((mul_le_of_le_one_left' hG).trans_eq (by ring)))
    exact (H ((mul_le_mul' le_rfl hY').trans hY₁)).trans
      ((mul_le_of_le_one_right' (hτ h)).trans hY')
  have hys := hy top M hh
  have hys' := hy top' M' (hh.trans hMM)
  have hed : (∑' r, G^r*dy r) ≤ E*re := by
    have H := nativeUVC3TopSmoothedScalarDifferenceSeries_le_of_fourSourceMass
      L width hL (hpos hw) top top' h M M' (by omega) (by omega)
      hv.continuous hv.even C₀ hC₀ hv.supNorm κ hκ.le G
      (ENNReal.ofReal B'*τ M) (T₁*re) Y Y
      (hFree width hwJ L hL hside top top' h M M' hh hMM hv.continuous).2 htδ hys' hys hYS
    let qV := packet7C3ScalarEdgeMass L κ ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ
      (nativeUVTorusPotential L width hL (hpos hw)))
    have hprod : G*((a*qV)*(T₁*re)) ≤ (a*W)*(T₁*re) :=
      (mul_le_of_le_one_left' hG).trans (mul_le_mul' (mul_le_mul' le_rfl hv.variation) le_rfl)
    change (∑' r, G^r*dy r) ≤ 2*(ENNReal.ofReal B'*τ M+G*((a*qV)*(T₁*re))) at H
    exact H.trans ((mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hτM) hprod)).trans_eq
      (by unfold E; ring))
  let hs := nativeUVC3TopSmoothedScalarMass L κ _ hu.continuous
  let q := packet7C3ScalarEdgeMass L κ
    ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ (nativeUVTorusPotential L (half width) hL (hJpos hw')))
  have hq : q ≤ W := hu.variation
  let Hm := nativeUVC3TopTwoSourceDifferenceOrderMass L width hL (hpos hw) hs
  have hfree t u m n :
      Hm t u h m n 0 =
        nativeUVC3TopSmoothedScalarDifferenceOrderMass L (half width) hL (hJpos hw') hu.continuous
          t u h m n κ 0 := by
    unfold Hm nativeUVC3TopTwoSourceDifferenceOrderMass nativeUVC3TopSmoothedScalarDifferenceOrderMass
    apply Finset.sum_congr rfl
    intro c _
    dsimp only
    rw [nativeUVC3TopCoefficient_zeroOrder_eq_of_width L width (half width) hL (hpos hw) (hJpos hw') t h m,
      nativeUVC3TopCoefficient_zeroOrder_eq_of_width L width (half width) hL (hpos hw) (hJpos hw') u h n]
  have hfreeabs t m (hk : h ≤ m) : Hm t unit h m h 0 ≤ ENNReal.ofReal B := by
    rw [hfree]
    exact ((hFree (half width) hw' L hL hside t t h m m hk le_rfl hu.continuous).1).trans
      (mul_le_of_le_one_right' (hτ h))
  have hfreediff : Hm top top' h M M' 0 ≤ ENNReal.ofReal B'*re := by
    rw [hfree]
    exact ((hFree (half width) hw' L hL hside top top' h M M' hh hMM hu.continuous).2).trans
      (mul_le_mul' le_rfl hτM)
  have H := (nativeUVC3TopScalar_positiveSeriesDifference_le_of_smoothedBudgets
    L width hL (hpos hw) hside top top' h M M' (by omega) (by omega)
    hv.continuous hv.even hu.continuous hu.even C₀ hC₀ hv.supNorm κ hκ.le G
    (ENNReal.ofReal B) (ENNReal.ofReal B'*re) Y (E*re) T₀ (T₁*re)
    (hfreeabs top M hh) (hfreeabs top' M' (hh.trans hMM)) hfreediff hys hys' hed
    ((ht₀ top M hh).trans (mul_le_of_le_one_right' (hτ h)))
    ((ht₀ top' M' (hh.trans hMM)).trans (mul_le_of_le_one_right' (hτ h))) htδ hY₁).2
  let X := 2*(ENNReal.ofReal B+G*(a*T₀*q))
  let Z := 2*(ENNReal.ofReal B'*re+G*(a*(T₁*re)*q+64*(X*(E*re))))
  have hX : X ≤ Y := (mul_le_mul' le_rfl
    (add_le_add le_rfl ((mul_le_of_le_one_left' hG).trans (mul_le_mul' le_rfl hq))))
  have hZ : Z ≤ S*re := by
    refine (mul_le_mul' le_rfl (add_le_add le_rfl ((mul_le_of_le_one_left' hG).trans
      (add_le_add (mul_le_mul' le_rfl hq)
        (mul_le_mul' le_rfl (mul_le_mul' hX le_rfl)))))).trans_eq ?_
    unfold S
    ring
  change _ ≤ G*(a*(T₁*re)+64*(Z*X+X*Z)) at H
  exact H.trans (((mul_le_of_le_one_left' hG).trans (add_le_add le_rfl
    (mul_le_mul' le_rfl (add_le_add (mul_le_mul' hZ hX) (mul_le_mul' hX hZ))))).trans_eq
    (by unfold U; ring))

end TiltedIsing.Impl.Reference
