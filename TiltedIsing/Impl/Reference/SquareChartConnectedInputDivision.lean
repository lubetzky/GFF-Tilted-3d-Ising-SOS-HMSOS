-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartConnectedOrder
public import TiltedIsing.Impl.Reference.SquareChartSourceDegree
public import TiltedIsing.Impl.Reference.NativeField
import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
import TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.ReceivingContractions
import Mathlib.Tactic

/-! # Square-chart connected rows with field division -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem double_connected_bound {x b v : ℝ≥0∞}
    (h : x ≤ 4*b*v) : 2*x ≤ 8*b*v := by
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num]
  ac_rfl

/-- The square-chart construction places the field division on the prescribed
side of the cumulant. For ordinary rows take the input divisors to be one
and include the outgoing division and the factorial correction. For rooted
rows divide the marked input and take the output multipliers to be one.
The auxiliary degree reserve is returned before the estimate is stated. -/
theorem selectedNativeSquareConnectedOrder_of_divisions :
    ∃ δ > (0 : ℝ),
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b),
    ∃ θ Γ κ₀ ρ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ρ₀ ∧
      ∀ (ρ : ℝ), ρ₀ ≤ ρ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let site := nativeUVC3PositionEquiv (packet7C3Parameters D) (c/2)
        (packet7C3PositionScale_pos D) ∘ rgIntegerDisplacement
      ‖nativeStepRatio D g j‖ ≤ 1/2 → Packet7R1PlateauCapAt D j δ →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ}, 0 < r →
      ∀ (f src : Fin (r+1) → ℕ), (∀ l, Even (f l)) →
      ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l u, (dirs l u).length ≤ 2) →
      ∀ (keep : Fin m ≃ Σ l, Fin (src l))
        (t : ℝ), 1 ≤ t → t ≤ 17/16 →
        ∀ (z : Fin (r+1) → ℂ), (∀ l, ‖z l‖ ≤ t) →
        ∀ (ζ : ℂ) (a₀ : ℝ), ‖(t : ℂ) * ζ‖ ≤ 17/16 → 0 ≤ a₀ → a₀ ≤ 1 →
      let Inputs := ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ
      let K := ∀ l, Finset (Fin (f l))
      let M l (U : VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ ρ R R (dirs l) U
      ∃ (n : K → ℕ) (γ : ∀ k, Fin (n k) → Bool × Bool)
        (d : ∀ k, Fin (n k) → List (Fin 2))
        (C : ∀ k, Inputs → VectorMeasure ((Fin (n k) ⊕ Fin m) → ℝ × ℝ) ℂ),
        (∀ k, n k = ∑ l, (k l).card) ∧ (∀ k u, (d k u).length ≤ 2) ∧
        (∀ (U : Inputs) [∀ l, IsFiniteMeasure (U l).variation],
          (∀ k, IsFiniteMeasure (C k U).variation) ∧
          (∀ k, ¬ (0 < n k ∧ Even (n k)) → C k U = 0) ∧
          (∀ u : Finset (Fin (4*irDim c L)),
            let Q := nativeReceivingLowModeProjection c L (j+1)
            let read := (basis _).coord u
            let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
            let input l := rescaleEven (z l) (nativeSuccessorPairedJetWord c L (T L) a (β l) (dirs l) (U l))
            read 1 = 0 →
            (∀ Y, read (Q Y) = read Y) →
            (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L (T L) z l) = 1) →
            (∑ k, read (Q (nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k) (C k U)))) =
              ((a₀ : ℂ) * (r.factorial : ℂ)⁻¹) * read (Q (rescaleEven ζ (phiEmbed
                (gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
                  (fun l => splitAlg (substitute (input l)))))))) ∧
          (∀ k E, MeasurableSet E →
            Disjoint E (range (fun z : (Fin (n k) ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
            C k U E = 0) ∧
          (∑ k, nativeJetMass (T L) κ ρ (R/2) R (d k) (C k U)) ≤
            8 * (4/3 : ℝ≥0∞)^m * (ENNReal.ofReal θ ^ r * ∏ l, M l (U l))) ∧
        ∀ (U V : Inputs) [∀ l, IsFiniteMeasure (U l).variation]
          [∀ l, IsFiniteMeasure (V l).variation],
          (∑ k, nativeJetMass (T L) κ ρ (R/2) R (d k) (C k U - C k V)) ≤
            8 * (4/3 : ℝ≥0∞)^m * (ENNReal.ofReal θ ^ r *
              ∑ l, ∏ a, M a (if a = l then U a - V a else if a < l then U a else V a)) := by
  classical
  obtain ⟨δ, hδ, H⟩ := selectedNativeSquareConnectedOrder_of_plateauCap
  refine ⟨δ, hδ, ?_⟩
  intro W support b s P
  obtain ⟨θ, Γ, κ₀, p₀, hθ, hΓ, hκ₀, hp₀, HP⟩ := H P
  refine ⟨θ, Γ, κ₀, p₀ * Real.sqrt (17/16), hθ, hΓ, hκ₀, by positivity, ?_⟩
  intro ρ hρ ι g j D c T R site hz hPlateau L hL _ _ κ hκ hcap
    r m hr f src hf β dirs hdirs keep t ht htTop z hz' ζ a₀ hζ ha₀₀ ha₀
  intro Inputs K M
  have hroot : 0 < Real.sqrt t := Real.sqrt_pos_of_pos (zero_lt_one.trans_le ht)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht).ne'
  have ht₂ : ENNReal.ofReal (Real.sqrt t) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by norm_num)).mpr (htTop.trans (by norm_num)))
  let p := ρ / Real.sqrt t
  have hρt := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htTop) hp₀.le).trans hρ
  have hp : p₀ ≤ p := (le_div_iff₀ hroot).mpr hρt
  have hρ' : 0 ≤ ρ := (mul_pos hp₀ hroot).le.trans hρt
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨n, γ, d, C, hn, hd, HC, HD⟩ := HP p hp ι g j hz hPlateau hL κ hκ hcap
    ((t : ℂ) * ζ) hζ
    hr f src hf β dirs hdirs keep
  let scale (U : Inputs) (i : Fin (r+1)) := z i^(f i/2) • U i
  let unscale (k : K) (X : VectorMeasure ((Fin (n k) ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    (a₀ : ℂ) • (((t : ℂ)⁻¹)^(n k/2) • X)
  have scaledFinite (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation] (i : Fin (r+1)) :
      IsFiniteMeasure (scale U i).variation := by
    unfold scale
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hScale (U : Inputs) (i : Fin (r+1)) :
      nativeJetMass (T L) κ p R R (dirs i) (scale U i) ≤ M i (U i) :=
    nativeSquareSource_inputDegreeReserve (T L) κ ρ R R t hR.le hρ' ht (z i) (hz' i) (dirs i) (U i)
  have hOut (U : ∀ k, VectorMeasure ((Fin (n k) ⊕ Fin m) → ℝ × ℝ) ℂ) :
      (∑ k, nativeJetMass (T L) κ ρ (R/2) R (d k) (unscale k (U k))) ≤
        2 * ∑ k, nativeJetMass (T L) κ p (R/2) R (d k) (U k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    unfold unscale
    rw [nativeJetMass_smul_eq, ← ofReal_norm]
    rw [Complex.norm_real, Real.norm_of_nonneg ha₀₀]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ha₀) le_rfl).trans ?_
    rw [ENNReal.ofReal_one, one_mul]
    exact (nativeSquareSource_outputDegreeReserve (T L) κ ρ (R/2) R t (half_pos hR).le
      hρ' ht (d k) (U k)).trans (mul_le_mul' ht₂ le_rfl)
  refine ⟨n,γ,d,fun k U => unscale k (C k (scale U)),hn,hd,?_ ,?_⟩
  · intro U _
    let _ (i) := scaledFinite U i
    obtain ⟨hFin,hZeroRows,hRead,hSupp,hMass⟩ := HC (scale U)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      let _ := hFin k
      unfold unscale
      simp only [VectorMeasure.variation_smul]
      infer_instance
    · intro k hk
      change unscale k (C k (scale U)) = 0
      unfold unscale
      simp only [hZeroRows k hk, smul_zero]
    · intro u Q read a input hZero hMask hNeutral
      let Y k := nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k) (C k (scale U))
      let X l := nativeSuccessorPairedJetWord c L (T L) a (β l) (dirs l) (scale U l)
      have hinput : X = input := by
        funext l
        exact (nativeSuccessorPairedJetWord_rescaleEven c L (T L) a (z l) (β l) (dirs l) (U l)).symm
      have hRead' :
          (∑ k, read (Q (Y k))) = (r.factorial : ℂ)⁻¹ * read (Q (rescaleEven ((t : ℂ) * ζ)
            (phiEmbed (gaussianCovarianceJointCumulant
              (Matrix.diagonal (nativeReceivingCovariance D g L j))
              (fun l => splitAlg (substitute (X l))))))) :=
        hRead u hZero hMask hNeutral
      rw [hinput] at hRead'
      have hCoord (Y : Alg (irDim c L)) (b : ℂ) :
          read (Q (rescaleEven b Y)) = b^(u.card/2) * read (Q Y) := by
        rw [hMask, hMask]
        exact coord_rescaleEven b Y u
      have hR' (k : K) : read (Q (nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k)
          (unscale k (C k (scale U))))) =
          ((a₀ : ℂ) * ((t : ℂ)⁻¹)^(u.card/2)) * read (Q (Y k)) := by
        let _ := hFin k
        let U₀ := ((t : ℂ)⁻¹)^(n k/2) • C k (scale U)
        letI : IsFiniteMeasure U₀.variation := by
          dsimp [U₀]
          rw [VectorMeasure.variation_smul]
          infer_instance
        change read (Q (nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k)
          ((a₀ : ℂ) • U₀))) = _
        have hScalar :
            nativeSuccessorPairedJetCoord c L (T L) a u (γ k) (d k) ((a₀ : ℂ) • U₀) =
              (a₀ : ℂ) * nativeSuccessorPairedJetCoord c L (T L) a u (γ k) (d k) U₀ := by
          unfold nativeSuccessorPairedJetCoord
          let μ := referenceUV_restoreCoefficient (T L) U₀
          have hμ : (a₀ : ℂ) • μ = a₀ • μ := by
            ext S hS
            rw [smul_apply, smul_apply, Complex.real_smul, smul_eq_mul]
          rw [referenceUV_restoreCoefficient_smul, hμ,
            VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
        rw [hMask, coord_nativeSuccessorPairedJetWord, hScalar, ← coord_nativeSuccessorPairedJetWord]
        have hReadU₀ : read (nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k) U₀) =
            ((t : ℂ)⁻¹)^(u.card/2) * read (Q (Y k)) := by
          dsimp only [U₀, Y]
          rw [← nativeSuccessorPairedJetWord_rescaleEven]
          rw [← hCoord, hMask]
        rw [hReadU₀]
        ring
      simp_rw [hR']
      rw [← Finset.mul_sum, hRead']
      simp only [hCoord, mul_pow]
      have hCancel : ((t : ℂ)⁻¹)^(u.card/2) * (t : ℂ)^(u.card/2) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ htC, one_pow]
      let v := read (Q (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun l => splitAlg (substitute (input l))))))
      calc
        _ = (((t : ℂ)⁻¹)^(u.card/2) * (t : ℂ)^(u.card/2)) *
            (((a₀ : ℂ) * (r.factorial : ℂ)⁻¹) * (ζ^(u.card/2) * v)) := by
          dsimp only [v]
          ring
        _ = _ := by rw [hCancel, one_mul]
    · intro k E hE hDis
      unfold unscale
      simp only [smul_apply, hSupp k E hE hDis, smul_zero]
    · refine (hOut _).trans (double_connected_bound ?_)
      refine hMass.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
      exact Finset.prod_le_prod (fun l _ => hScale U l)
  · intro U V _ _
    let _ (i) := scaledFinite U i
    let _ (i) := scaledFinite V i
    have hsub (k : K) : unscale k (C k (scale U)) - unscale k (C k (scale V)) =
        unscale k (C k (scale U) - C k (scale V)) := by simp only [unscale, smul_sub]
    simp_rw [hsub]
    refine (hOut _).trans (double_connected_bound ?_)
    refine (HD (scale U) (scale V)).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    apply Finset.sum_le_sum
    intro l _
    apply Finset.prod_le_prod
    intro k _
    split_ifs with h h'
    · unfold scale
      rw [← smul_sub]
      exact hScale (fun i => U i - V i) k
    · exact hScale U k
    · exact hScale V k

/-- Under the small ratio guard the actual marked incoming divisor meets
the uniform bound used by the connected row constructor. -/
theorem norm_nativeDivisor_inv_le_of_ratio
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (h : ‖nativeStepRatio D g j‖ ≤ 1/17) :
    ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 := by
  let z := nativeStepRatio D g j
  have hl : (16/17 : ℝ) ≤ ‖1+z‖ := by
    have hsub := norm_sub_le (1+z) z
    rw [add_sub_cancel_right, norm_one] at hsub
    linarith only [hsub, h]
  change ‖(1+z)⁻¹‖ ≤ 17/16
  rw [norm_inv]
  exact ((inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hl) (by norm_num)).mpr hl).trans_eq (by norm_num)

end TiltedIsing.Impl.Reference.Packet7R1
