-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeCoefficientControl
public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTreeLength
import Mathlib.Tactic

/-! # Taylor readouts of the corrected native field -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance p188FieldReadoutOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights} {d : ℝ}

private theorem hasSum_of_succ {f : ℕ → ℂ} {z : ℂ}
    (h : HasSum (fun k => f (k + 1)) z) (hzero : f 0 = 0) : HasSum f z := by
  have hs0 : HasSum (fun k => f (k + 1)) (z - f 0) := by
    simpa [hzero] using h
  have h' : HasSum (fun k => f (k + 1))
      (z - ∑ i ∈ Finset.range 1, f i) := by
    simpa only [Finset.range_one, Finset.sum_singleton] using hs0
  have hfull := (hasSum_nat_add_iff' 1).1 h'
  simpa only [Finset.range_one, Finset.sum_singleton, add_sub_cancel_left] using hfull

/-- Positive Taylor readouts of the native source field are the corrected
ordered coefficients carried by the transfer statement. -/
theorem sourceField_tupleReadout_eq_correctedSource
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {r : ℝ≥0} (hCorrected : P188.Corrected T a c K r)
    (hr : 0 < r) {m : ℕ} (hm : 0 < m)
    (e : Fin m → CoefficientRgEdge) {n : ℕ} (hn : 0 < n)
    (α : Fin n → JetLeg) (p : Fin n → Pt) :
    coefficientRgSourceTupleReadout (fun E A => T.sourceField A n α p) e =
      T.correctedSource (List.ofFn e) n α p := by
  classical
  let E := coefficientRgSourceTupleSupport e
  let G (A : CoefficientRgFiniteSource E) := T.sourceField A n α p
  let W (k : ℕ) (v : Fin k → CoefficientRgEdge) : ℂ :=
    if hk : k = 0 then 0 else T.correctedSource (List.ofFn v) n α p
  let ρ₀ : ℝ≥0 := r / 2
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; exact half_pos hr
  have hρ₀r : ρ₀ ≤ r := by
    dsimp [ρ₀]
    have hrr : (0 : ℝ) ≤ (r : ℝ) := by positivity
    exact_mod_cast (half_le_self hrr)
  let D₀ : ℝ := c.val ^ n / n.factorial
  have hD₀ : 0 < D₀ := by
    dsimp [D₀]
    exact div_pos (pow_pos c.property _) (by positivity)
  let B₀ : ℝ := max 0 (K.val * (d + (ρ₀ : ℝ)))
  let C₀ : ℝ := (max 1 ((ρ₀ : ℝ)⁻¹)) * max 1 (B₀ / D₀)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hW : ∀ k v, ‖W k v‖ ≤ C₀ ^ k := by
    intro k v
    by_cases hk : k = 0
    · simp [W, hk]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let root := firstTreePlanarOccurrence (blackVertex (v ⟨0, hkpos⟩).1)
    have hroot : root ∈ firstBulkSourceMarkedSupport
        (Finset.univ.image
          (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(p i))))
        (P188.counts v) := by
      dsimp [root]
      apply (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      right
      have hv : (P188.counts v) (v ⟨0, hkpos⟩) ≠ 0 := by
        change ((↑(List.ofFn v) : Multiset CoefficientRgEdge).toFinsupp)
          (v ⟨0, hkpos⟩) ≠ 0
        rw [← Finsupp.mem_support_iff, Multiset.toFinsupp_support]
        apply Multiset.mem_toFinset.mpr
        simpa only [Multiset.mem_coe, List.mem_ofFn] using
          (show ∃ i, v i = v ⟨0, hkpos⟩ from ⟨⟨0, hkpos⟩, rfl⟩)
      exact ⟨v ⟨0, hkpos⟩, hv, by simp [firstBulkSourceEdgeOccurrences]⟩
    have hterm := T.correctedSource_massTerm_le_of_P188 hCorrected hρ₀r hn
      (fun i => (α i, p i)) v root hroot
    have hBcast : ENNReal.ofReal (K.val * (d + (ρ₀ : ℝ))) = ENNReal.ofReal B₀ := by
      by_cases hnonneg : 0 ≤ K.val * (d + (ρ₀ : ℝ))
      · simp [B₀, max_eq_right hnonneg]
      · have hnonpos : K.val * (d + (ρ₀ : ℝ)) ≤ 0 := le_of_not_ge hnonneg
        rw [show B₀ = 0 by simp [B₀, max_eq_left hnonpos]]
        rw [ENNReal.ofReal_of_nonpos hnonpos, ENNReal.ofReal_of_nonpos (by norm_num)]
    rw [hBcast] at hterm
    have hfull : ‖T.correctedSource (List.ofFn v) n α p‖ * c.val ^ n / n.factorial *
        (ρ₀ : ℝ) ^ k * Real.exp (a.val * anchoredTreeLength
          (firstBulkSourceMarkedSupport
            (Finset.univ.image
              (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(p i))))
            (P188.counts v))) ≤ B₀ := by
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_left (0 : ℝ) _)).mp hterm
    have hlen : 0 ≤ anchoredTreeLength
        (firstBulkSourceMarkedSupport
          (Finset.univ.image
            (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(p i))))
          (P188.counts v)) := by
      have h := sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength hroot hroot
      simpa using h
    have hexp : 1 ≤ Real.exp (a.val * anchoredTreeLength
        (firstBulkSourceMarkedSupport
          (Finset.univ.image
            (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(p i))))
          (P188.counts v))) :=
      Real.one_le_exp (mul_nonneg a.property.le hlen)
    have hbase : 0 ≤ ‖T.correctedSource (List.ofFn v) n α p‖ * D₀ * (ρ₀ : ℝ)^k := by
      dsimp [D₀]
      positivity
    have hcoeff : ‖T.correctedSource (List.ofFn v) n α p‖ * D₀ * (ρ₀ : ℝ)^k ≤ B₀ := by
      calc
        _ ≤ ‖T.correctedSource (List.ofFn v) n α p‖ * D₀ * (ρ₀ : ℝ)^k *
            Real.exp (a.val * anchoredTreeLength
              (firstBulkSourceMarkedSupport
                (Finset.univ.image
                  (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(p i))))
                (P188.counts v))) :=
          le_mul_of_one_le_right hbase hexp
        _ = ‖T.correctedSource (List.ofFn v) n α p‖ * c.val ^ n / n.factorial *
            (ρ₀ : ℝ)^k * Real.exp (a.val * anchoredTreeLength
              (firstBulkSourceMarkedSupport
                (Finset.univ.image
                  (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(p i))))
                (P188.counts v))) := by dsimp [D₀]; ring
        _ ≤ B₀ := hfull
    have hrpow : 0 < (ρ₀ : ℝ) ^ k := pow_pos (by exact_mod_cast hρ₀) _
    have hcoef : ‖T.correctedSource (List.ofFn v) n α p‖ ≤
        (B₀ / D₀) * ((ρ₀ : ℝ)⁻¹) ^ k := by
      have hcoeff' : ‖T.correctedSource (List.ofFn v) n α p‖ *
          (D₀ * (ρ₀ : ℝ)^k) ≤ B₀ := by simpa [mul_assoc] using hcoeff
      have hdiv : ‖T.correctedSource (List.ofFn v) n α p‖ ≤
          B₀ / (D₀ * (ρ₀ : ℝ)^k) :=
        (le_div_iff₀ (mul_pos hD₀ hrpow)).2 hcoeff'
      calc
        _ ≤ B₀ / (D₀ * (ρ₀ : ℝ)^k) := hdiv
        _ = (B₀ / D₀) * ((ρ₀ : ℝ)⁻¹) ^ k := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
          ring
    have hQ : 0 ≤ B₀ / D₀ := div_nonneg (le_max_left _ _) hD₀.le
    have hQpow : B₀ / D₀ ≤ (max 1 (B₀ / D₀)) ^ k := by
      calc
        B₀ / D₀ ≤ max 1 (B₀ / D₀) := le_max_right _ _
        _ ≤ (max 1 (B₀ / D₀)) ^ k := by
          have hx : (max 1 (B₀ / D₀)) ^ (k - 1) * max 1 (B₀ / D₀) =
              (max 1 (B₀ / D₀)) ^ k := by
            calc
              _ = (max 1 (B₀ / D₀)) ^ ((k - 1) + 1) := by rw [pow_succ]
              _ = _ := by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
          calc
            max 1 (B₀ / D₀) = 1 * max 1 (B₀ / D₀) := by ring
            _ ≤ (max 1 (B₀ / D₀)) ^ (k - 1) * max 1 (B₀ / D₀) :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ (le_max_left _ _))
                (le_trans zero_le_one (le_max_left _ _))
            _ = (max 1 (B₀ / D₀)) ^ k := hx
    have hRinv : (ρ₀ : ℝ)⁻¹ ≤ max 1 ((ρ₀ : ℝ)⁻¹) := le_max_right _ _
    have hRinvNonneg : 0 ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast hρ₀.le)
    have hfinal : (B₀ / D₀) * ((ρ₀ : ℝ)⁻¹)^k ≤ C₀ ^ k := by
      calc
        (B₀ / D₀) * ((ρ₀ : ℝ)⁻¹)^k ≤
            (max 1 (B₀ / D₀)) ^ k * (max 1 ((ρ₀ : ℝ)⁻¹)) ^ k :=
          mul_le_mul hQpow (pow_le_pow_left₀ hRinvNonneg hRinv k)
            (pow_nonneg hRinvNonneg _)
            (pow_nonneg (by positivity : 0 ≤ max 1 (B₀ / D₀)) _)
        _ = C₀ ^ k := by dsimp [C₀]; rw [mul_pow]; ring
    simpa [W, hk] using hcoef.trans hfinal
  have hsym : ∀ k (v : Fin k → CoefficientRgEdge) (σ : Equiv.Perm (Fin k)),
      W k (v ∘ σ) = W k v := by
    intro k v σ
    by_cases hk : k = 0
    · simp [W, hk]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have ht := (hCorrected.2.2.2.1 n α p).1 j v σ
    simpa [W] using ht
  let S (A : CoefficientRgFiniteSource E) :=
    ∑' k, coefficientRgSourceTaylorSum k (fun v => W k (Subtype.val ∘ v)) A
  have hTaylor := hCorrected.2.2.2.1 n α p
  have hSum (A : CoefficientRgFiniteSource E) (hA : ‖A‖ < (r : ℝ)) :
      HasSum (fun k => coefficientRgSourceTaylorSum k
        (fun v : Fin k → E => W k (Subtype.val ∘ v)) A) (G A) := by
    have hpos := (P188.Taylor.hasSum_orders hTaylor A hA)
    let f (k : ℕ) := coefficientRgSourceTaylorSum k
      (fun v : Fin k → E => W k (Subtype.val ∘ v)) A
    have hpos' : HasSum (fun k => f (k + 1)) (G A) := by
      convert hpos using 1 <;> simp [f, W]
    have hzero : f 0 = 0 := by simp [f, W, coefficientRgSourceTaylorSum]
    simpa [f, hzero] using hasSum_of_succ hpos' hzero
  have hRadiusReal : 0 < min (r : ℝ) (1 / (2 * C₀ * ((E.card : ℝ) + 1))) := by
    exact lt_min (by exact_mod_cast hr) (by positivity)
  have hSource : ∀ A, ‖A‖ < min (r : ℝ) (1 / (2 * C₀ * ((E.card : ℝ) + 1))) → G A = S A := by
    intro A hA
    have hA' : ‖A‖ < r := hA.trans_le (min_le_left _ _)
    have h1 := hSum A hA'
    have hAeball : A ∈ Metric.eball (0 : CoefficientRgFiniteSource E)
        (ENNReal.ofReal (1 / (2 * C₀ * ((E.card : ℝ) + 1)))) := by
      have hAed : edist A (0 : CoefficientRgFiniteSource E) <
          ENNReal.ofReal (1 / (2 * C₀ * ((E.card : ℝ) + 1))) := by
        rw [edist_dist, dist_zero_right]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (hA.trans_le (min_le_right _ _))
      exact Metric.mem_eball.mpr hAed
    have h2 : HasSum (fun k => coefficientRgSourceTaylorSum k
        (fun v : Fin k → E => W k (Subtype.val ∘ v)) A) (S A) := by
      simpa [S, coefficientRgSourceTaylorMultilinear_apply_const] using
        (coefficientRgSource_hasPowerSeries_of_orderedBound E W hC₀ hW).1.hasSum hAeball
    exact h1.tsum_eq.symm.trans h2.tsum_eq
  let hp := (coefficientRgSource_hasPowerSeries_of_orderedBound E W hC₀ hW).1
  have hpG : HasFPowerSeriesOnBall (𝕜 := ℂ) G
      (fun k => coefficientRgSourceTaylorMultilinear k
        (fun v => W k (Subtype.val ∘ v))) 0
      (ENNReal.ofReal (min (r : ℝ) (1 / (2 * C₀ * ((E.card : ℝ) + 1))))) := by
    have hPos : 0 < ENNReal.ofReal
        (min (r : ℝ) (1 / (2 * C₀ * ((E.card : ℝ) + 1)))) :=
      ENNReal.ofReal_pos.mpr hRadiusReal
    have hpSmall := hp.mono hPos (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    refine hpSmall.congr ?_
    intro A hA
    have hAnorm : ‖A‖ < min (r : ℝ) (1 / (2 * C₀ * ((E.card : ℝ) + 1))) := by
      have hA' : ENNReal.ofReal ‖A‖ < ENNReal.ofReal
          (min (r : ℝ) (1 / (2 * C₀ * ((E.card : ℝ) + 1)))) := by
        have hAed := Metric.mem_eball.mp hA
        rw [edist_dist, dist_zero_right] at hAed
        exact hAed
      exact (ENNReal.ofReal_lt_ofReal_iff hRadiusReal).mp hA'
    simpa [S] using (hSource A hAnorm).symm
  let eE' (i : Fin m) : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (eE' i) 1
  have hDer := hpG.iteratedFDeriv_eq_sum_of_completeSpace v
  have hEval (σ : Equiv.Perm (Fin m)) :
      coefficientRgSourceTaylorMultilinear m (fun z => W m (Subtype.val ∘ z)) (v ∘ σ) =
        W m (e ∘ σ) := by
    rw [coefficientRgSourceTaylorMultilinear_apply, Finset.sum_eq_single (eE' ∘ σ)]
    · have hvalσ : (fun i => (eE' (σ i)).val) = (fun i => e (σ i)) := by
        funext i
        rfl
      have hprod : (∏ i : Fin m, (v ∘ σ) i ((eE' ∘ σ) i)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp [v]
      change W m (fun i => (eE' (σ i)).val) *
        (∏ i : Fin m, (v ∘ σ) i ((eE' ∘ σ) i)) = W m (fun i => e (σ i))
      rw [hvalσ, hprod, mul_one]
    · intro b _ hb
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      have hne : eE' (σ i) ≠ b i := by
        intro heq
        apply hi
        simpa using heq.symm
      have hzero : v (σ i) (b i) = 0 := by
        change (Pi.single (eE' (σ i)) 1) (b i) = 0
        simp [hne]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
    · simp
  have hreadout : coefficientRgSourceTaylorReadout G (fun i => eE' i) = W m e := by
    unfold coefficientRgSourceTaylorReadout
    rw [hDer]
    have hterm (σ : Equiv.Perm (Fin m)) :
        coefficientRgSourceTaylorMultilinear m (fun z => W m (Subtype.val ∘ z))
            (fun i => v (σ i)) = W m e := by
      have h1 := hEval σ
      have h2 := hsym m e σ
      exact h1.trans h2
    have hsum :
        (∑ σ : Equiv.Perm (Fin m),
          coefficientRgSourceTaylorMultilinear m (fun z => W m (Subtype.val ∘ z))
            (fun i => v (σ i))) = ∑ _σ : Equiv.Perm (Fin m), W m e := by
      apply Finset.sum_congr rfl
      intro σ hσ
      exact hterm σ
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_mul]
  change coefficientRgSourceTaylorReadout G (fun i => eE' i) = _
  rw [hreadout]
  simp [W, Nat.ne_of_gt hm]

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

end
