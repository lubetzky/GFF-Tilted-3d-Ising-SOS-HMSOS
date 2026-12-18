-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopHigherScalarCutoff
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarBoundary
import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import TiltedIsing.Impl.Reference.NativeUVInputC3TopInteriorShellBounds
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopCompactBudgets
import Mathlib.Tactic

/-! # Uniform cutoff attenuation of the higher C.3 scalar coefficients -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem topJointDifference_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) {κ κ' A : ℝ} (hκ : κ ≤ κ')
    {G G' ζ ζ' : ℝ≥0∞} (hG : G ≤ G') (hζ : ζ ≤ ζ') :
    referenceUV_uvJointMass G ζ
        (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ A) ≤
      referenceUV_uvJointMass G' ζ'
        (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ' A) := by
  unfold referenceUV_uvJointMass
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
    ENNReal.tsum_le_tsum fun f => mul_le_mul' (mul_le_mul'
      (pow_le_pow_left' hG r) (pow_le_pow_left' hζ q)) ?_
  unfold nativeUVC3TopSteinerInputDifferenceMass
  split_ifs with hf
  · let : Nonempty (Fin f ⊕ Fin q) := ⟨.inl ⟨0, by omega⟩⟩
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      lintegral_mono (steinerWeight_le_of_exponent_le L hκ))
  · rfl

/-- The full higher-source cutoff comparison uses one radius and exponent
for all widths, periods, upper dilations, shells, and source orders. -/
theorem nativeUVC3TopHigherScalar_cutoff_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ b > 0, ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
      ∀ (q : ℕ), 3 ≤ q → ∀ j : Fin q,
        referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) (fun r χ α =>
          nativeUVC3TopCoefficient L width hL (hpos hw) top' h M' r χ α (.inr j) -
            nativeUVC3TopCoefficient L width hL (hpos hw) top h M r χ α (.inr j)) ≤
          ENNReal.ofReal (b⁻¹^q)*A*(3/4 : ℝ≥0∞)^(M-h) := by
  obtain ⟨κ₀,hκ₀,ρ₀,hρ₀,γ₀,hγ₀,N,hN,H⟩ :=
    nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  obtain ⟨κ₁,C,hκ₁,hC,hLine⟩ := nativeUVC3TorusShellEdgeMass_le 1 zero_lt_one
  obtain ⟨κf,Cf,hκf,hCf,hf⟩ := nativeUVC3TopShellEdgeMass_le false
  obtain ⟨κt,Ct,hκt,hCt,ht⟩ := nativeUVC3TopShellEdgeMass_le true
  let κ := min κ₀ (min κ₁ (min κf κt))
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hκ₁ (lt_min hκf hκt))
  let Ctop := max Cf Ct
  have hCtop : 0 < Ctop := hCf.trans_le (le_max_left _ _)
  obtain ⟨_,V,_,_,hV,_,hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  let Btop := 4*Real.sqrt 1700
  let Dtop := max 1 (Ctop/1700)
  let Y := 2*Dtop*Btop^2
  let Q := Dtop*V*Btop^4
  have hY : 0 < Y := by unfold Y Dtop Btop; positivity
  have hQ : 0 ≤ Q := by unfold Q Dtop Btop; positivity
  let γtop := (2*(1+Q))⁻¹
  have hγtop : 0 < γtop := by unfold γtop; positivity
  let lam := ENNReal.ofReal (C/1000)
  let s := (1+C/1000*N)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : s ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  let γ := s*min γ₀ γtop
  let ρ := s*ρ₀
  let b := min ρ Y⁻¹
  have hγ : 0 < γ := mul_pos hs (lt_min hγ₀ hγtop)
  have hρ : 0 < ρ := mul_pos hs hρ₀
  have hb : 0 < b := lt_min hρ (inv_pos.mpr hY)
  let B := ENNReal.ofReal s * ENNReal.ofReal N
  have hLamB : lam*B ≤ 1 := by
    unfold lam B
    rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (C/1000*N)/(1+C/1000*N) := by unfold s; rw [div_eq_mul_inv]; ring
      _ ≤ _ := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  let D := ENNReal.ofReal (2*N)
  let A := 4+2*((1/32 : ℝ≥0∞)*B+lam*B^2/2)+2*((1/32 : ℝ≥0∞)+lam*B)*D
  have hB : B ≠ ⊤ := by unfold B; finiteness
  have hA : A ≠ ⊤ := by unfold A lam D; finiteness
  refine ⟨κ,hκ,b,hb,γ,hγ,A,hA,?_⟩
  intro width hw L _ hL hside top top' h M M' hh hcut q hq j
  let G := ENNReal.ofReal γ
  let G₀ := ENNReal.ofReal (min γ₀ γtop)
  let ζ (k : ℕ) := referenceUV_sourceFugacity ρ k
  let ζ₀ (k : ℕ) := referenceUV_sourceFugacity ρ₀ k
  let τ (k : ℕ) := referenceUV_uvNormScale (k : ℤ)
  let F (k : ℕ) := referenceUV_fermionFugacity ε k
  have hκmin : κ ≤ κ₀ := min_le_left _ _
  have hsG : G = ENNReal.ofReal s*G₀ := ENNReal.ofReal_mul hs.le
  have hsζ k : ζ k = ENNReal.ofReal s*ζ₀ k := by
    unfold ζ ζ₀ ρ referenceUV_sourceFugacity
    rw [mul_assoc, ENNReal.ofReal_mul hs.le]
  have hG₀ : min γ₀ γtop ≤ γ₀ := min_le_left _ _
  have hγ₀' : γ ≤ min γ₀ γtop := mul_le_of_le_one_left (le_of_lt (lt_min hγ₀ hγtop)) hs₁
  have hγtop' : γ ≤ γtop := hγ₀'.trans (min_le_right _ _)
  have hsE : ENNReal.ofReal s ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hs₁
  have hp := hPotential width hw L hL hside
  have H₀ := H (min γ₀ γtop) (lt_min hγ₀ hγtop).le hG₀ width hw L hL hside
  have habs t cut k (hk : k ≤ cut) :
      τ k * referenceUV_uvJointMass G (ζ k)
        (nativeUVC3TopSteinerInputMass L width hL (hpos hw) t cut k κ (F k)) ≤ B := by
    have hmono := topJointMass_le_of_exponent_le L width hL (hpos hw) t cut k
      hκmin (F k) G₀ (ζ₀ k)
    have hcur := (mul_le_mul' (le_rfl (a := τ k)) hmono).trans ((H₀.1 t cut k hk).2)
    rw [hsG, hsζ]
    refine (mul_le_mul' (le_rfl (a := τ k))
      (nativeUVC3TopSteinerInputMass_joint_shrink_le L width hL (hpos hw) t cut k κ (F k)
        (ENNReal.ofReal s) G₀ (ζ₀ k) hsE)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl hcur
  have hdiff k (hk : k ≤ M) :
      τ k * referenceUV_uvJointMass G (ζ k)
        (nativeUVC3TopSteinerInputDifferenceMass L width hL (hpos hw) top top' M M' k κ (F k)) ≤
        D*(3/4 : ℝ≥0∞)^(M-k) := by
    have hm := topJointDifference_le L width hL (hpos hw) top top' M M' k (A := F k) hκmin
      (ENNReal.ofReal_le_ofReal hγ₀') (by rw [hsζ]; exact mul_le_of_le_one_left' hsE : ζ k ≤ ζ₀ k)
    refine (mul_le_mul' (le_rfl (a := τ k)) hm).trans ((H₀.2 top top' k M M' hk hcut).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    congr 1
    norm_num [ENNReal.ofReal_div_of_pos]
  have hedge (k cut : ℕ) (_ : 1 ≤ k) (hk : k ≤ cut) (ω : Bool) :=
    hLine L hL (cut+1) (k : ℤ) ω κ (by omega) (by omega)
      (one_le_mul_of_one_le_of_one_le hside (one_le_zpow₀ one_le_two (by omega)))
      ((min_le_right _ _ : κ ≤ min κ₁ (min κf κt)).trans (min_le_left _ _))
  let p := ENNReal.ofReal (b⁻¹^q)
  have hr : ENNReal.ofReal (ρ⁻¹^q) ≤ p :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (inv_anti₀ hb (min_le_left _ _)) q)
  have hy : ENNReal.ofReal Y^q ≤ p := by
    rw [← ENNReal.ofReal_pow hY.le]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ hY.le
    simpa only [inv_inv] using inv_anti₀ hb (min_le_right ρ Y⁻¹)
  have hsmallTop : ENNReal.ofReal (γ*Q) ≤ 1/2 := by
    rw [show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) by norm_num [ENNReal.ofReal_div_of_pos]]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hγtop' hQ).trans ?_
    unfold γtop
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have htop (t : NativeUVC3TopDilation) (cut : ℕ) :
      referenceUV_uvScalarSeries L κ G (fun r χ α =>
        nativeUVC3TopCoefficient L width hL (hpos hw) t cut cut r χ α (.inr j)) ≤
        (2*p)*(1/2 : ℝ≥0∞)^cut := by
    let scale : ℝ := 2^cut
    have hi (ω : Bool) :
        (∫⁻ z, nativeUVC3TopShellEdgeMass L hL t cut ω κ z ∂volume) ≤
          ENNReal.ofReal (Ctop*scale⁻¹) := by
      have hup {C' : ℝ} (hC' : C' ≤ Ctop) :
          ENNReal.ofReal (C'*((2 : ℝ)^(cut+1))⁻¹) ≤ ENNReal.ofReal (Ctop*scale⁻¹) := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hC' (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀
          (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ cut))) hCtop.le
      have hc : κ ≤ min κf κt := (min_le_right _ _ : κ ≤ min κ₁ (min κf κt)).trans (min_le_right _ _)
      cases ω
      · exact (hf L hL t cut κ hside (hc.trans (min_le_left _ _))).trans (hup (le_max_left _ _))
      · exact (ht L hL t cut κ hside (hc.trans (min_le_right _ _))).trans (hup (le_max_right _ _))
    have Ht := nativeUVC3Top_sourceSeries_le L width hL hside (hpos hw) t cut q (by omega) j
      κ Ctop V γ hκ.le hCtop.le hV hγ.le hp.continuous hp.even hp.variation hi hsmallTop
    change _ ≤ ENNReal.ofReal (scale^2/scale^q)*(2*ENNReal.ofReal Y^q) at Ht
    have hscale : scale^2/scale^q = (2 : ℝ)^((2-(q : ℤ))*(cut : ℤ)) := by
      unfold scale
      rw [← zpow_natCast (2 : ℝ) cut, ← zpow_natCast ((2 : ℝ)^(cut : ℤ)) 2,
        ← zpow_natCast ((2 : ℝ)^(cut : ℤ)) q, ← zpow_mul, ← zpow_mul,
        ← zpow_sub₀ (by norm_num)]
      congr 1
      push_cast
      ring
    have hscale' : ENNReal.ofReal (scale^2/scale^q) ≤ (1/2 : ℝ≥0∞)^cut := by
      rw [hscale]
      simpa only [inv_one, one_pow, one_mul, ENNReal.ofReal_one] using
        (nativeUVC3ScalarScale_le (k := cut) hq (b := 1) zero_lt_one)
    exact Ht.trans ((mul_le_mul' hscale' (mul_le_mul' le_rfl hy)).trans_eq (mul_comm _ _))
  have Hcut := nativeUVC3TopHigherScalar_cutoff_le_of_shellBudgets L width hL (hpos hw) hside
    top top' h M M' hh hcut hp.continuous κ ε ρ C hκ.le hε hρ hC.le hsmall hedge
    G B D (2*p) hq j hLamB (fun k _ hk => habs top M k hk)
    (fun k _ hk => habs top' M' k hk) (fun k _ hk => hdiff k hk) (htop top M) (htop top' M')
  have hpow : (1/2 : ℝ≥0∞)^h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hconst :
      2*(2*p)+2*ENNReal.ofReal (ρ⁻¹^q)*((1/32 : ℝ≥0∞)*B+lam*B^2/2)+
        2*ENNReal.ofReal (ρ⁻¹^q)*((1/32 : ℝ≥0∞)+lam*B)*D ≤ p*A := by
    refine (add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hr) le_rfl))
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hr) le_rfl) le_rfl)).trans_eq ?_
    unfold A
    ring
  exact Hcut.trans ((mul_le_mul' (mul_le_mul' hconst hpow) le_rfl).trans_eq (by rw [mul_one]))

end TiltedIsing.Impl.Reference
