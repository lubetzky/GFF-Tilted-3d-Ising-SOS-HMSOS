-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StatementCards
public import TiltedIsing.Impl.RG.CriticalFlowNativeUVResponse
import TiltedIsing.Impl.RG.EdgeProfileRepresentation
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneTelescopeMass
import TiltedIsing.Impl.Height.HeightTestSummable
import Mathlib.Tactic

public section

open scoped BigOperators ENNReal NNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51

private theorem latticeCoordinateWeight_sum_le (k : ℕ+) :
    let f (z : ℤ) := ENNReal.ofReal (((1 + |(z : ℝ)| / (k : ℕ)) ^ 2)⁻¹)
    let W := ∑' z : ℤ, ENNReal.ofReal (((1 + |(z : ℝ)|) ^ 2)⁻¹)
    (∑' z, f z) ≤ 4 * (k : ℕ) * W := by
  intro f W
  let : NeZero (k : ℕ) := ⟨k.ne_zero⟩
  let E := Int.divModEquiv (k : ℕ)
  have hk : (0 : ℝ) < (k : ℕ) := by positivity
  have h (x : ℤ × Fin (k : ℕ)) :
      f (E.symm x) ≤ 4 * ENNReal.ofReal (((1 + |(x.1 : ℝ)|) ^ 2)⁻¹) := by
    let t := ((x.2.val : ℝ) / (k : ℕ))
    have ht : 0 ≤ t := by positivity
    have ht' : t ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast x.2.isLt.le)
    have he : ((E.symm x : ℤ) : ℝ) / (k : ℕ) = (x.1 : ℝ) + t := by
      simp only [E, Int.divModEquiv_symm_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      dsimp only [t]
      field_simp
    have htr : |(x.1 : ℝ)| ≤ |((E.symm x : ℤ) : ℝ)| / (k : ℕ) + 1 := by
      have ht'' := abs_add_le ((x.1 : ℝ) + t) (-t)
      rw [add_neg_cancel_right, abs_neg, abs_of_nonneg ht, ← he, abs_div, abs_of_pos hk] at ht''
      linarith
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hp : (1 + |(x.1 : ℝ)|)^2 ≤ 4 * (1 + |((E.symm x : ℤ) : ℝ)| / (k : ℕ))^2 := by
      calc
        _ ≤ (2 * (1 + |((E.symm x : ℤ) : ℝ)| / (k : ℕ)))^2 := by
          have hn : 0 ≤ |((E.symm x : ℤ) : ℝ)| / (k : ℕ) := by positivity
          gcongr; linarith
        _ = _ := by ring
    simpa only [div_eq_mul_inv, one_div] using
      (le_div_iff₀ (by positivity : 0 < (1 + |(x.1 : ℝ)|)^2)).2
        ((inv_mul_le_iff₀ (by positivity : 0 < (1 + |((E.symm x : ℤ) : ℝ)| / (k : ℕ))^2)).2 (by rwa [mul_comm]))
  rw [← E.symm.tsum_eq f, ENNReal.tsum_prod']
  calc
    _ ≤ ∑' z : ℤ, ∑' _r : Fin (k : ℕ), 4 * ENNReal.ofReal (((1 + |(z : ℝ)|)^2)⁻¹) :=
      ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum fun r => h (z, r)
    _ = ((k : ℕ) : ℝ≥0∞) * (4 * W) := by
      simp only [W, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.tsum_mul_left]
    _ = _ := by ac_rfl

/-- Schwartz bounds give the sharp lattice testing budgets, uniformly over a family
of scaled annular profiles. -/
theorem packet9LatticeProfiles_testingBudget {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ} :
    ∃ A ≥ (0 : ℝ), ∀ (a : Fin m → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ (k : ℕ+) (i : Fin m),
      (∑' e, ‖packet9LatticeProfiles a k i e‖ₑ) ≤ ENNReal.ofReal (A * (k : ℕ)) ∧
      ∀ e, ‖packet9LatticeProfiles a k i e‖ ≤ A / (k : ℕ) := by
  let W := ∑' z : ℤ, ENNReal.ofReal (((1 + |(z : ℝ)|)^2)⁻¹)
  have hW : W ≠ ⊤ := by
    have hs := summable_inv_one_add_abs_sq
    simpa [W, ← ofReal_norm] using
      (tsum_enorm_ne_top_iff_summable_norm.mpr
        (hs.congr fun x => (Real.norm_of_nonneg (by positivity)).symm))
  let B := 16 * (max 0 (S (0, 0)) + max 0 (S (4, 0)))
  let A := max B (3 * B * (4 * W.toReal)^2)
  have hB : 0 ≤ B := by positivity
  refine ⟨A, hB.trans (le_max_left _ _), ?_⟩
  intro a ha k i
  let K : ℝ := (k : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  let d (z : ℤ) : ℝ := (((1 + |(z : ℝ)| / K)^2)⁻¹)
  have hd (z : ℤ) : 0 ≤ d z := by dsimp [d]; positivity
  have hB₀ : S (0, 0) ≤ B := by dsimp [B]; linarith [le_max_right 0 (S (0,0)), le_max_left 0 (S (4,0))]
  have hsl (e : CoefficientRgEdge) :
      ‖packet9LatticeProfiles a k i e‖ = K⁻¹ * ‖a i k e.2 (edgeSourcePoint k e.1)‖ := by
    change ‖smoothSource_latticeProfile K (packet9ComplexProfile (a i) k) e‖ = _
    rw [packet9_latticeProfile_eq, Complex.norm_real]
    simp [smoothEdgeAmplitude, Real.norm_eq_abs, K]
  have hpt (e : CoefficientRgEdge) : ‖packet9LatticeProfiles a k i e‖ ≤
      (B / K) * d e.1.1 * d e.1.2 := by
    let x := edgeSourcePoint k e.1
    let z := ‖a i k e.2 x‖
    let D (n : ℤ) := (1 + |(n : ℝ)| / K)^2
    have h₀ : z ≤ S (0, 0) :=
      (SchwartzMap.norm_le_seminorm ℝ _ _).trans (ha.2.2.2.2 0 0 i k e.2)
    have h₄ : ‖x‖ ^ 4 * z ≤ S (4, 0) :=
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ _ 4 _).trans (ha.2.2.2.2 4 0 i k e.2)
    have hcoord (j : Fin 2) : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
    have hx : D e.1.1 * D e.1.2 ≤ (1 + ‖x‖)^4 := by
      have h1 : |(e.1.1 : ℝ)| / K ≤ ‖x‖ := by
        simpa [x, edgeSourcePoint, Real.norm_eq_abs, abs_div, abs_of_pos hK, K] using hcoord 0
      have h2 : |(e.1.2 : ℝ)| / K ≤ ‖x‖ := by
        simpa [x, edgeSourcePoint, Real.norm_eq_abs, abs_div, abs_of_pos hK, K] using hcoord 1
      calc
        _ ≤ (1 + ‖x‖)^2 * (1 + ‖x‖)^2 := by dsimp [D]; gcongr
        _ = _ := by ring
    have h := calc
      z * (D e.1.1 * D e.1.2) ≤ (1 + ‖x‖)^4 * z := by rw [mul_comm z]; gcongr
      _ ≤ B := by
        by_cases hx' : ‖x‖ ≤ 1
        · have hh : (1 + ‖x‖)^4 ≤ (2 : ℝ)^4 := by gcongr; linarith
          refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
          change (2 : ℝ)^4 * z ≤ B
          dsimp only [B]
          linarith [le_max_right 0 (S (0,0)), le_max_left 0 (S (4,0))]
        · have hh : (1 + ‖x‖)^4 ≤ (2 * ‖x‖)^4 := by gcongr; linarith
          exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (by
            rw [mul_pow]
            change (2 : ℝ)^4 * ‖x‖^4 * z ≤ B
            dsimp only [B]
            nlinarith only [h₄, le_max_right 0 (S (4,0)), le_max_left 0 (S (0,0))])
    rw [hsl]
    change K⁻¹ * z ≤ B / K * (D e.1.1)⁻¹ * (D e.1.2)⁻¹
    rw [show B / K * (D e.1.1)⁻¹ * (D e.1.2)⁻¹ = K⁻¹ * (B / (D e.1.1 * D e.1.2)) by
      simp only [div_eq_mul_inv, mul_inv]
      ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_div_iff₀ (by dsimp [D]; positivity)).mpr h
  constructor
  · have hW' : ENNReal.ofReal W.toReal = W := ENNReal.ofReal_toReal hW
    have h1 : (∑' z : ℤ, ENNReal.ofReal (d z)) ≤ ENNReal.ofReal (4 * K * W.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), hW', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      simpa [d, K, W] using latticeCoordinateWeight_sum_le k
    have h2 : (∑' e : CoefficientRgEdge, ENNReal.ofReal (d e.1.1) * ENNReal.ofReal (d e.1.2)) ≤
        ENNReal.ofReal (3 * (4 * K * W.toReal)^2) := by
      rw [ENNReal.tsum_prod', ENNReal.tsum_prod', ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by positivity), pow_two]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      have hsum : (∑' z : ℤ, ∑' z' : ℤ, ENNReal.ofReal (d z) * ENNReal.ofReal (d z')) ≤
          ENNReal.ofReal (4 * K * W.toReal) * ENNReal.ofReal (4 * K * W.toReal) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        exact mul_le_mul' h1 h1
      simpa only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc, Nat.cast_ofNat] using
        (mul_le_mul' (show (3 : ℝ≥0∞) ≤ 3 from le_rfl) hsum)
    calc
      _ ≤ ENNReal.ofReal (B / K) *
          ∑' e : CoefficientRgEdge, ENNReal.ofReal (d e.1.1) * ENNReal.ofReal (d e.1.2) := by
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (hd _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using hpt e)
      _ ≤ ENNReal.ofReal (B / K) * ENNReal.ofReal (3 * (4 * K * W.toReal)^2) :=
        mul_le_mul' le_rfl h2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (3 * B * (4 * W.toReal)^2) * K := by field_simp
          _ ≤ A * K := mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le
  · intro e
    rw [hsl]
    have h₀ := (SchwartzMap.norm_le_seminorm ℝ (a i k e.2) (edgeSourcePoint k e.1)).trans
      (ha.2.2.2.2 0 0 i k e.2)
    rw [div_eq_mul_inv, mul_comm A]
    exact mul_le_mul_of_nonneg_left (h₀.trans (hB₀.trans (le_max_left _ _))) (by positivity)

private theorem tsum_pi_product {E : Type*} (f : E → ℝ≥0∞) (n : ℕ) :
    (∑' e : Fin n → E, ∏ i, f (e i)) = (∑' e, f e) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).tsum_eq, ENNReal.tsum_prod']
    simp [Fin.consEquiv, Fin.prod_univ_succ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ih, pow_succ, mul_comm]

/-- Testing the signed lattice ultraviolet Taylor coefficients costs one integrated
profile and one supremum per other mark. The stretched exponential in the actual
compensated ultraviolet coefficient controls the relative edges, including repeated edges. -/
theorem packet9LatticeUV_tested_le_of_tupleBound
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    (m : ℕ) (hm : 3 ≤ m) {C₀ rate : ℝ} (hC₀ : 0 ≤ C₀) (hrate : 0 < rate)
    (hUV : ∀ e : Fin m → CoefficientRgEdge,
      ‖coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).ultraviolet) e‖ ≤
        C₀ * Real.exp (-rate * Real.sqrt (coefficientRgEdgeTupleDiameter e)))
    (ε R : ℝ) (S : ℕ × ℕ → ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Fin m → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
      Packet9TaylorPairingSummable (fun E => (B.sourceFunctional E).ultraviolet)
        (packet9LatticeProfiles a k) ∧
      ‖packet9TaylorPairing (fun E => (B.sourceFunctional E).ultraviolet)
          (packet9LatticeProfiles a k)‖ ≤ C * ((k : ℕ) : ℝ) ^ (2 - (m : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let rate' := rate / (n + 1)
  have hrate' : 0 < rate' := by dsimp [rate']; positivity
  let f (x : CoefficientRgEdge) := ENNReal.ofReal (Real.exp
    (-rate' * Real.sqrt (momentumNorm (x.1.1, x.1.2))))
  let W := ∑' x, f x
  have hW : W ≠ ⊤ := by
    obtain ⟨_, _, h⟩ := infrared_exp_sqrt_lattice_sum rate' 1 hrate' one_pos
    have hs := (h 1 one_pos le_rfl).1
    simp only [one_mul] at hs
    have hs' : (∑' x : ℤ × ℤ, ENNReal.ofReal (Real.exp
        (-rate' * Real.sqrt (momentumNorm (x.1, x.2))))) ≠ ⊤ := by
      simpa only [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)] using
        (tsum_enorm_ne_top_iff_summable_norm.mpr
          (hs.congr fun x => (Real.norm_of_nonneg (Real.exp_nonneg _)).symm))
    unfold W f
    rw [ENNReal.tsum_prod', show (∑' x : ℤ × ℤ, ∑' _ : Fin 3,
      ENNReal.ofReal (Real.exp (-rate' * Real.sqrt (momentumNorm (x.1, x.2))))) =
      3 * ∑' x : ℤ × ℤ, ENNReal.ofReal (Real.exp
        (-rate' * Real.sqrt (momentumNorm (x.1, x.2)))) by
      rw [← ENNReal.tsum_mul_left]
      simp [tsum_fintype, nsmul_eq_mul]]
    exact ENNReal.mul_ne_top (by finiteness) hs'
  obtain ⟨A, hA, hBudget⟩ := packet9LatticeProfiles_testingBudget (m := n + 1) (ε := ε) (R := R) (S := S)
  refine ⟨(Nat.factorial (n + 1) : ℝ) * C₀ * A ^ (n + 1) * W.toReal ^ n, by positivity, ?_⟩
  intro a ha k
  let K : ℝ := (k : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  let P := packet9LatticeProfiles a k
  let G := fun E => (B.sourceFunctional E).ultraviolet
  let H (e : Fin (n + 1) → CoefficientRgEdge) :=
    coefficientRgSourceTupleReadout G e * ∏ i, P i (e i)
  let rel (x y : CoefficientRgEdge) : CoefficientRgEdge := (y.1 - x.1, y.2)
  have hd (e : Fin (n + 1) → CoefficientRgEdge) (i : Fin n) :
      momentumNorm ((rel (e 0) (e i.succ)).1.1, (rel (e 0) (e i.succ)).1.2) ≤
        coefficientRgEdgeTupleDiameter e := by
    unfold coefficientRgEdgeTupleDiameter
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    exact Finset.le_sup' (fun ij : Fin (n + 1) × Fin (n + 1) =>
      Real.sqrt ((((e ij.1).1.1 - (e ij.2).1.1 : ℤ) : ℝ) ^ 2 +
        (((e ij.1).1.2 - (e ij.2).1.2 : ℤ) : ℝ) ^ 2))
      (Finset.mem_univ (i.succ, 0))
  have hDecay (e : Fin (n + 1) → CoefficientRgEdge) :
      ENNReal.ofReal (Real.exp (-rate * Real.sqrt (coefficientRgEdgeTupleDiameter e))) ≤
        ∏ i : Fin n, f (rel (e 0) (e i.succ)) := by
    unfold f
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    have hh (i : Fin n) := mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (hd e i))
      (neg_nonpos.mpr hrate'.le)
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => hh i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold rate'
    have hnn : 0 ≤ Real.sqrt (coefficientRgEdgeTupleDiameter e) := Real.sqrt_nonneg _
    calc
      _ ≤ (-rate * Real.sqrt (coefficientRgEdgeTupleDiameter e)) * ((n : ℝ) / ((n : ℝ) + 1)) := by
        simpa only [mul_one] using mul_le_mul_of_nonpos_left
          ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith))
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) hnn)
      _ = _ := by ring
  have hPt (e : Fin (n + 1) → CoefficientRgEdge) :
      ‖H e‖ₑ ≤ (ENNReal.ofReal C₀ * ENNReal.ofReal (A / K) ^ n) *
        (‖P 0 (e 0)‖ₑ * ∏ i : Fin n, f (rel (e 0) (e i.succ))) := by
    dsimp only [H]
    rw [enorm_mul, uvPlane_enorm_prod_eq, Fin.prod_univ_succ]
    have htail : (∏ i : Fin n, ‖P i.succ (e i.succ)‖ₑ) ≤ ENNReal.ofReal (A / K)^n := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin n => ENNReal.ofReal (A / K))
        (fun i _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ((hBudget a ha k i.succ).2 _))
    have hkern : ‖coefficientRgSourceTupleReadout G e‖ₑ ≤
        ENNReal.ofReal C₀ * ∏ i : Fin n, f (rel (e 0) (e i.succ)) := by
      rw [← ofReal_norm]
      exact ((ENNReal.ofReal_le_ofReal (hUV e)).trans_eq
        (ENNReal.ofReal_mul hC₀)).trans (mul_le_mul' le_rfl (hDecay e))
    exact (mul_le_mul' hkern (mul_le_mul' le_rfl htail)).trans_eq (by ac_rfl)
  have hRel (x : CoefficientRgEdge) :
      (∑' y : Fin n → CoefficientRgEdge, ∏ i, f (rel x (y i))) = W ^ n := by
    let E : CoefficientRgEdge ≃ CoefficientRgEdge :=
      (Equiv.addRight (-x.1)).prodCongr (Equiv.refl (Fin 3))
    let F := Equiv.piCongrRight (fun _ : Fin n => E)
    simp only [rel, sub_eq_add_neg]
    change (∑' y, ∏ i, f (F y i)) = W ^ n
    exact (F.tsum_eq (fun y : Fin n → CoefficientRgEdge => ∏ i, f (y i))).trans (tsum_pi_product f n)
  let X := ENNReal.ofReal C₀ * ENNReal.ofReal (A / K)^n
  have hNorm : (∑' e, ‖H e‖ₑ) ≤ X * (ENNReal.ofReal (A * K) * W ^ n) := by
    calc
      _ ≤ X * ∑' e : Fin (n+1) → CoefficientRgEdge,
          ‖P 0 (e 0)‖ₑ * ∏ i : Fin n, f (rel (e 0) (e i.succ)) := by
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum hPt
      _ ≤ _ := by
        apply mul_le_mul' le_rfl
        rw [← (Fin.consEquiv (fun _ : Fin (n+1) => CoefficientRgEdge)).tsum_eq, ENNReal.tsum_prod']
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left, hRel,
          ENNReal.tsum_mul_right]
        exact mul_le_mul' (hBudget a ha k 0).1 le_rfl
  have hSumm := tsum_enorm_ne_top_iff_summable_norm.mp
    (ne_top_of_le_ne_top (by unfold X; finiteness) hNorm)
  refine ⟨hSumm.of_norm, ?_⟩
  have h := (enorm_tsum_le_tsum_enorm (f := H)).trans hNorm
  rw [← ofReal_norm] at h
  unfold X at h
  rw [← ENNReal.ofReal_toReal hW, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ A / K), ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * K),
    ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * (A / K)^n)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  rw [packet9TaylorPairing, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hreal (by positivity)).trans_eq ?_
  change (Nat.factorial (n + 1) : ℝ) * (C₀ * (A / K)^n * (A * K * W.toReal ^ n)) =
    _ * K ^ (2 - (↑(n + 1) : ℝ))
  rw [show (2 - (↑(n+1) : ℝ)) = 1 - (n : ℝ) by push_cast; ring,
      Real.rpow_sub hK, Real.rpow_one, Real.rpow_natCast, div_pow, pow_succ]
  field_simp

local instance packet9SelectedLatticeUVFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The compensated lattice UV producer satisfies the tested bound on its native trajectory.
The same marked norm and outer-shell caps already used to construct the bulk response
supply the pointwise decay consumed by the testing estimate. -/
theorem packet9LatticeUV_tested_le_of_compensatedBudgets
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    (htie : Packet9ResponseIsProducer B (fun E => T.uvSource (E := E))
      (fun E => T.shellSource (E := E)))
    (σ : ℝ≥0) (hσ : 0 < σ) (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ Bmax)
    {κ ρ Ci Cg Cp q x₀ η : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hCp : 0 ≤ Cp) (hx₀ : 0 < x₀) (hqx : q < x₀) (hη : 0 < η)
    (G : JetKernelTreeShellControl (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer))
      κ (infraredScale T.outer.shell 0) Ci Cg)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.outer.shell 0) (l.2 - b.2) ≤
        Cp * (infraredScale T.outer.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hκs : κ * Real.sqrt (infraredScale T.outer.shell 0) ≤ T.spatialWeight.val)
    (hs : infraredScale T.outer.shell 0 ≤ 1)
    (hFin : T.outerInput.FiniteAt κ ρ (infraredScale T.outer.shell 0))
    (hNorm : (T.outerInput.normAt κ ρ (infraredScale T.outer.shell 0)).toReal ≤ q)
    (hρg : 4 * Real.sqrt Cg ≤ ρ)
    (hDegree : 16 * Real.sqrt (Cg * infraredScale T.outer.shell 0) /
      min 1 T.fieldWeight.val ≤ 1 / 2)
    (hMargin : η ≤ 1 - 2 * max (Cp / Cg) (Ci / Cg) * x₀)
    (m : ℕ) (hm : 3 ≤ m) (ε R : ℝ) (S : ℕ × ℕ → ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Fin m → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
      Packet9TaylorPairingSummable (fun E => (B.sourceFunctional E).ultraviolet)
        (packet9LatticeProfiles a k) ∧
      ‖packet9TaylorPairing (fun E => (B.sourceFunctional E).ultraviolet)
          (packet9LatticeProfiles a k)‖ ≤ C * ((k : ℕ) : ℝ) ^ (2 - (m : ℝ)) := by
  have h := T.uvSource_tuple_le_of_compensatedBudgets σ hσ Bmax hBmax hMarked
    hρ hκ hCp hx₀ hqx hη G hpoint hκs hs hFin hNorm hρg hDegree hMargin
  let t := min 1 ((x₀ - q) / (1 + 4 * Bmax.toReal))
  let C := max 1 (x₀ / η) * (2 * (t * (σ : ℝ))⁻¹)
  let s := infraredScale T.native.shell 0
  have hσ' : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have ht : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hqx) (by positivity))
  have hC : 0 ≤ C := by unfold C; positivity
  have hs' : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  refine packet9LatticeUV_tested_le_of_tupleBound B m hm
    (C₀ := (max 1 Bmax.toReal * (σ : ℝ)⁻¹ + C)^m) (rate := κ / Real.sqrt 2 * Real.sqrt s)
    (by positivity) (by positivity) (fun e => ?_) ε R S
  rw [show (fun E => (B.sourceFunctional E).ultraviolet) =
    (fun E => T.uvSource (E := E)) from funext htie.1]
  simpa only [s, Real.sqrt_mul hs'.le, neg_mul, mul_assoc, t, C] using h m e

end TiltedIsing.Impl.RG.Weak51
