-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellNormalizedDifference
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarginalMemory
public import TiltedIsing.Impl.RG.ReferenceUVENNRealCutoffInduction
import all TiltedIsing.Impl.RG.ReferenceUVTorusScalarCutoffMemory
import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousNorm
import Mathlib.Tactic

/-! # Downward induction for two independently transported C.3 cutoffs -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem topDifferenceMass_le_add
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (κ F : ℝ) (r q f : ℕ) :
    nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ F r q f ≤
      nativeUVC3TopSteinerInputMass L width hL hw top M h κ F r q f +
      nativeUVC3TopSteinerInputMass L width hL hw top' M' h κ F r q f := by
  classical
  unfold nativeUVC3TopSteinerInputDifferenceMass nativeUVC3TopSteinerInputMass
  split_ifs <;> try dsimp only
  · rw [← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul' le_rfl
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    exact (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_eq
      ((lintegral_add_measure _ _ _).trans (add_comm _ _))
  · rw [add_zero]

/-- The proof of Lemma 5.49 [`lem:gaussian-uv-input`] at the actual common lower scale. The estimates
for the marginal recurrence and absolute norm are internal inputs.
The comparison makes no assumption that the residual top dilations agree. -/
theorem nativeUVC3TopCutoffDecay_of_marginalStep
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' : ℕ) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (γ : ℝ≥0∞) (B B' a : ℝ) (hB : 0 ≤ B) (hB' : 2*B ≤ B') (ha : 0 ≤ a)
    (hLam : ENNReal.ofReal (C/1000)*ENNReal.ofReal B ≤ 1)
    (hLam' : 4*ENNReal.ofReal (C/1000)*ENNReal.ofReal B ≤ (1/16 : ℝ≥0∞))
    (hRate : a*(1+(35/16)*B') ≤ B'/16)
    (hEdge : ∀ h : ℕ, 1 ≤ h → h ≤ M → ∀ ω,
      (∫⁻ x, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω κ x ∂volume) ≤
        ENNReal.ofReal (C*(2 : ℝ)^(-(h : ℤ)))) :
    let τ (h : ℕ) := referenceUV_uvNormScale (h : ℤ)
    let ζ (h : ℕ) := referenceUV_sourceFugacity ρ (h : ℤ)
    let F (h : ℕ) := referenceUV_fermionFugacity ε (h : ℤ)
    let T (t : NativeUVC3TopDilation) (cut h : ℕ) := τ h * referenceUV_uvJointMass γ (ζ h)
      (nativeUVC3TopSteinerInputMass L width hL hw t cut h κ (F h))
    let m h := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ (F h)
    let Δ h := τ h*referenceUV_uvJointMass γ (ζ h) (m h)
    let I h := τ h*referenceUV_uvIrrelevantJointMass γ (ζ h) (m h)
    let D h := τ h*referenceUV_uvDangerousJointMass γ (ζ h) (m h)
    (∀ h ≤ M, T top M h ≤ ENNReal.ofReal B ∧ T top' M' h ≤ ENNReal.ofReal B) →
    (∀ h < M, D h ≤ ENNReal.ofReal a*(I h+τ M+∑ k ∈ Finset.Ico h M, τ (k+1)*Δ (k+1))) →
    ∀ h ≤ M, Δ h ≤ ENNReal.ofReal (B'*(3/4 : ℝ)^(M-h)) := by
  intro τ ζ F T m Δ I D hT hDang h hh
  have hSplit k : Δ k = I k+D k := by
    unfold Δ I D referenceUV_uvDangerousJointMass
    rw [referenceUV_uvJointMass_eq_irrelevant_add_dangerous, mul_add]
  have hΔ k (hk : k ≤ M) : Δ k ≤ ENNReal.ofReal (2*B) := by
    let U t n := nativeUVC3TopSteinerInputMass L width hL hw t n k κ (F k)
    have H : referenceUV_uvJointMass γ (ζ k) (m k) ≤
        referenceUV_uvJointMass γ (ζ k) (U top M) + referenceUV_uvJointMass γ (ζ k) (U top' M') := by
      unfold referenceUV_uvJointMass
      simp only [← ENNReal.tsum_add, ← mul_add]
      apply ENNReal.tsum_le_tsum
      intro r
      apply ENNReal.tsum_le_tsum
      intro q
      apply ENNReal.tsum_le_tsum
      intro f
      exact mul_le_mul' le_rfl (topDifferenceMass_le_add L width hL hw top top' k M M' κ (F k) r q f)
    have H' : Δ k ≤ T top M k+T top' M' k :=
      (mul_le_mul' (le_refl (τ k)) H).trans_eq (mul_add _ _ _)
    rw [two_mul, ENNReal.ofReal_add hB hB]
    exact H'.trans (add_le_add (hT k hk).1 (hT k hk).2)
  let p (n : ℕ) := M-n
  let d (k : ℤ) := Δ k.toNat
  let A (n : ℕ) := referenceUV_uvCutoffMemory n (p n : ℤ) d
  have hp n (hn : n < M) : (p (n+1) : ℤ) = (p n : ℤ)-1 := by unfold p; omega
  have hmem n (hn : n < M) : A (n+1) = I (p n)+D (p n)+A n/4 := by
    unfold A
    rw [hp n hn, referenceUV_uvCutoffMemory_succ]
    simp only [d, Int.toNat_natCast, hSplit, div_eq_mul_inv, one_mul]
    ac_rfl
  have hmemory (n : ℕ) (hn : n ≤ M) :
      (∑ k ∈ Finset.Ico (p n) M, τ (k+1)*Δ (k+1)) ≤ A n := by
    unfold A referenceUV_uvCutoffMemory
    rw [Finset.sum_Ico_eq_sum_range, show M-p n = n by unfold p; omega]
    apply Finset.sum_le_sum
    intro k _
    have he : ((p n : ℤ)+(k : ℤ)+1).toNat = p n+k+1 := by omega
    have hw := uvNormScale_le_cutoffPower (p n : ℤ) (Int.natCast_nonneg _) k
    simpa only [τ, d, he, Nat.cast_add, Nat.cast_one] using
      (mul_le_mul' hw (le_refl (Δ (p n+k+1))))
  have hfin (n : ℕ) : I (p n)+D (p n) ≠ ⊤ := by
    rw [← hSplit]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hΔ (p n) (Nat.sub_le _ _))
  have hAf (n : ℕ) (hn : n ≤ M) : A n ≠ ⊤ := by
    unfold A referenceUV_uvCutoffMemory
    refine (ENNReal.sum_lt_top.mpr fun k hk => ?_).ne
    have hk' := Finset.mem_range.mp hk
    apply ENNReal.mul_lt_top (by finiteness)
    exact lt_of_le_of_lt (hΔ _ (by unfold p; omega)) ENNReal.ofReal_lt_top
  have hirr n (hn : n < M) : I (p (n+1)) ≤ (11/16 : ℝ≥0∞)*(I (p n)+D (p n)) := by
    have hk : 1 ≤ p n := by unfold p; omega
    have hkM : p n ≤ M := Nat.sub_le _ _
    have H := nativeUVC3TopNormalizedShell_difference_irrelevant_le L width hL hw hside
      top top' M M' (p n) hk hkM hcut hv κ ε ρ C hκ hε hC hsmall (hEdge _ hk hkM)
      γ (ENNReal.ofReal B) hLam (hT _ hkM).2 (hT _ hkM).1
    change I (p n-1) ≤ (5/8 : ℝ≥0∞)*I (p n) + (4*ENNReal.ofReal (C/1000)*ENNReal.ofReal B)*Δ (p n) at H
    rw [show p n-1 = p (n+1) by unfold p; omega, hSplit] at H
    let total := I (p n)+D (p n)
    have hI : I (p n) ≤ total := le_add_right le_rfl
    calc
      _ ≤ (5/8 : ℝ≥0∞)*I (p n) + (4*ENNReal.ofReal (C/1000)*ENNReal.ofReal B)*total := H
      _ ≤ (5/8 : ℝ≥0∞)*total + (1/16 : ℝ≥0∞)*total :=
        add_le_add (mul_le_mul' le_rfl hI) (mul_le_mul' hLam' le_rfl)
      _ = _ := by
        rw [← add_mul]
        have he := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
          (show (5/8 : ℝ≥0)+(1/16 : ℝ≥0) = 11/16 by norm_num)
        rw [ENNReal.coe_add, ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0),
          ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0),
          ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0)] at he
        simpa only [ENNReal.coe_ofNat, ENNReal.coe_one] using congrArg (· * total) he
  have hu : (2 : ℝ)^(-2*(M : ℤ)) ≤ (3/4 : ℝ)^M := by
    have he : (2 : ℝ)^(-2*(M : ℤ)) = (1/4 : ℝ)^M := by rw [zpow_mul, zpow_natCast]; norm_num
    rw [he]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hB₀ : I (p 0)+D (p 0) ≤ ENNReal.ofReal B' := by
    rw [← hSplit]
    exact (hΔ _ (Nat.sub_le _ _)).trans (ENNReal.ofReal_le_ofReal hB')
  have H := referenceUV_cutoff_decay_of_ennreal_recurrences M B' a _ (I ∘ p) (D ∘ p) A
    (by linarith) ha (by positivity) hu hRate
    (fun n _ => (ENNReal.add_ne_top.mp (hfin n)).1)
    (fun n _ => (ENNReal.add_ne_top.mp (hfin n)).2) hAf hB₀
    (by simp [A, referenceUV_uvCutoffMemory]) hmem hirr
    (fun n hn => (hDang (p (n+1)) (by unfold p; omega)).trans
      (mul_le_mul' le_rfl (add_le_add le_rfl (hmemory _ (by omega)))))
  rw [hSplit]
  simpa only [Function.comp_apply, p, Nat.sub_sub_self hh] using H (M-h) (Nat.sub_le _ _)

/-- With uniform absolute and scalar budgets, the signed shell memory
and the irrelevant one-step estimate give the common-scale cutoff rate
for the transported coefficients. -/
theorem nativeUVC3TopCutoffDecay_of_shellBudgets
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' : ℕ) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (κ ε ρ C C₀ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C₀)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (γ : ℝ≥0∞) (hγ : γ ≤ 1) (N N' rate : ℝ) (hN : 0 ≤ N) (hN' : 2*N ≤ N') (hrate : 0 ≤ rate)
    (hLam : ENNReal.ofReal (C/1000)*ENNReal.ofReal N ≤ 1)
    (hLam' : 4*ENNReal.ofReal (C/1000)*ENNReal.ofReal N ≤ (1/16 : ℝ≥0∞))
    (hLamMemory : (1/32 : ℝ≥0∞)+ENNReal.ofReal (C/1000)*ENNReal.ofReal N ≤ 1)
    (hRate : rate*(1+(35/16)*N') ≤ N'/16)
    (hEdge : ∀ h : ℕ, 1 ≤ h → h ≤ M → ∀ ω,
      (∫⁻ x, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω κ x ∂volume) ≤
        ENNReal.ofReal (C*(2 : ℝ)^(-(h : ℤ))))
    (A Y B T E V : ℝ≥0∞) (hYsmall : γ*128*Y ≤ 1/2) :
    let v := nativeUVTorusPotential L width hL hw
    let τ (h : ℕ) := referenceUV_uvNormScale (h : ℤ)
    let ζ (h : ℕ) := referenceUV_sourceFugacity ρ (h : ℤ)
    let F (h : ℕ) := referenceUV_fermionFugacity ε (h : ℤ)
    let absMass (t : NativeUVC3TopDilation) (cut h : ℕ) := τ h * referenceUV_uvJointMass γ (ζ h)
      (nativeUVC3TopSteinerInputMass L width hL hw t cut h κ (F h))
    let a (t : NativeUVC3TopDilation) (cut h r : ℕ) := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw t h cut r χ α (.inr 0))
    let y (t : NativeUVC3TopDilation) (cut h : ℕ) := nativeUVC3TopSmoothedScalarDifferenceOrderMass
      L width hL hw hv t ⟨1, by norm_num⟩ h cut h κ
    let δy h := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ
    let trace := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' M M M' κ
    let R := 2*(1024*ENNReal.ofReal C₀*(ENNReal.ofReal (ρ^3/ε^2))⁻¹+128*A)
    let K := 4*ENNReal.ofReal C₀*(ENNReal.ofReal ρ ^ 2)⁻¹ +
      ENNReal.ofReal (ε⁻¹^4)*(256*E*(R*A+A*R)) + ENNReal.ofReal (ρ*ε⁻¹^2)*R
    let S := 2*(B+576*ENNReal.ofReal C₀*V*(T+ENNReal.ofReal (ρ⁻¹^4)))
    γ*(K*(1+S)) ≤ ENNReal.ofReal rate →
    (∀ h ≤ M, absMass top M h ≤ ENNReal.ofReal N ∧ absMass top' M' h ≤ ENNReal.ofReal N) →
    (∀ h ≤ M, (∑' r, γ^r*a top M h r) ≤ A ∧ (∑' r, γ^r*a top' M' h r) ≤ A) →
    (∀ h ≤ M, (∑' r, γ^r*y top M h r) ≤ Y ∧ (∑' r, γ^r*y top' M' h r) ≤ Y) →
    (∀ h ≤ M, δy h 0 ≤ B*τ M) → (∑' r, γ^r*trace r) ≤ T*τ M →
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V →
    (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) ≤ E →
    ∀ h ≤ M, τ h*referenceUV_uvJointMass γ (ζ h)
      (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ (F h)) ≤
        ENNReal.ofReal (N'*(3/4 : ℝ)^(M-h)) := by
  intro v τ ζ F absMass a y δy trace R K S hrate' hAbs hMark hScalar hFree hTrace hV hE
  apply nativeUVC3TopCutoffDecay_of_marginalStep L width hL hw hside top top' M M' hcut hv κ ε ρ C
    hκ hε hC hsmall γ N N' rate hN hN' hrate hLam hLam' hRate hEdge hAbs
  intro h hh
  have hEdge' k (hk : k ∈ Finset.Ico h M) := hEdge (k+1) (by omega)
    (Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2)
  have hScope k (hk : k ∈ Finset.Ico h M) := (hAbs (k+1)
    (Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2)).symm
  have H := nativeUVC3TopMarginalDifference_le_of_shellMemory L width hL hw hside
    top top' h M M' hh.le hcut hv hev κ ε ρ C C₀ hκ hε hρ hC hC₀ hbound hsmall hEdge'
    γ (ENNReal.ofReal N) A Y B T E V hγ hLam hLamMemory hScope
    (hMark h hh.le).1 (hMark h hh.le).2 (hScalar h hh.le).1 (hScalar h hh.le).2 hYsmall
    hV hE (hFree h hh.le) hTrace
  exact H.trans (mul_le_mul' hrate' le_rfl)

end TiltedIsing.Impl.Reference
