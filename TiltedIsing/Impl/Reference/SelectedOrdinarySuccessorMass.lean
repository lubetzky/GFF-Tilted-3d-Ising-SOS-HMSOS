-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusRead
import TiltedIsing.Impl.Reference.SelectedKineticInput
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # The positive-field ordinary rooted sum at the first native shell -/

public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

private theorem nonlinearOrdinaryOrder_le {T θ ρ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ)
    {n : ℕ} {S : ℂ} (f : Fin (n+2) → ℕ) (v : Fin (n+2) → ℝ≥0∞)
    (hS : ‖S‖ₑ ≤ (∏ i, v i) *
      ENNReal.ofReal ((n.factorial : ℝ) / 4^(n+2) * θ^(n+1) * ρ^(∑ i, f i))) :
    ‖((n+2).factorial : ℂ)⁻¹ * (T : ℂ)^2 * S‖ₑ ≤
      ENNReal.ofReal (T^2) * ENNReal.ofReal θ ^ (n+1) *
        ∏ i, ENNReal.ofReal (ρ^(f i)) * v i := by
  let K : ℝ := (n.factorial : ℝ) / 4^(n+2) * θ^(n+1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hfactor : ENNReal.ofReal (((n+2).factorial : ℝ)⁻¹) * ENNReal.ofReal K ≤
      ENNReal.ofReal θ ^ (n+1) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hθ]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (by positivity)]
    have hn : (n.factorial : ℝ) ≤ (n+2).factorial := by
      exact_mod_cast Nat.factorial_le (show n ≤ n+2 by omega)
    exact mul_le_mul_of_nonneg_right
      ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hn) (pow_nonneg hθ _)
  have hM : (∏ i, ENNReal.ofReal (ρ^(f i)) * v i) =
      ENNReal.ofReal (ρ^(∑ i, f i)) * ∏ i, v i := by
    rw [← Finset.prod_pow_eq_pow_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hρ _), Finset.prod_mul_distrib]
  rw [enorm_mul, enorm_mul, ← ofReal_norm (((n+2).factorial : ℂ)⁻¹), norm_inv,
    Complex.norm_natCast, ← ofReal_norm ((T : ℂ)^2), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hT]
  change ‖S‖ₑ ≤ (∏ i, v i) * ENNReal.ofReal (K * ρ^(∑ i, f i)) at hS
  rw [ENNReal.ofReal_mul hK] at hS
  refine (mul_le_mul' le_rfl hS).trans ?_
  rw [hM]
  calc
    _ = (ENNReal.ofReal (T^2) * (ENNReal.ofReal (((n+2).factorial : ℝ)⁻¹) * ENNReal.ofReal K)) *
          (ENNReal.ofReal (ρ^(∑ i, f i)) * ∏ i, v i) := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hfactor) le_rfl

private theorem nonlinearOrdinaryOrderSum_le {T θ C g : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hsmall : ENNReal.ofReal θ * ENNReal.ofReal (C*g) ≤ (2 : ℝ≥0∞)⁻¹) (n : ℕ) :
    ENNReal.ofReal (T^2) * ENNReal.ofReal θ ^ (n+1) * ENNReal.ofReal (C*g)^(n+2) ≤
      ENNReal.ofReal (T^2 * (θ*C^2) * g^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  have h : ENNReal.ofReal (T^2 * (θ*C^2) * g^2) =
      ENNReal.ofReal (T^2) * ENNReal.ofReal θ * ENNReal.ofReal (C*g)^2 := by
    rw [← ENNReal.ofReal_pow (mul_nonneg hC hg), ← ENNReal.ofReal_mul (sq_nonneg T),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg T) hθ)]
    congr 1
    ring
  rw [h, pow_succ (ENNReal.ofReal (C*g)) (n+1), pow_succ (ENNReal.ofReal (C*g)) n,
    pow_succ (ENNReal.ofReal θ), pow_two (ENNReal.ofReal (C*g))]
  calc
    _ = (ENNReal.ofReal (T^2) * ENNReal.ofReal θ * (ENNReal.ofReal (C*g) * ENNReal.ofReal (C*g))) *
        (ENNReal.ofReal θ * ENNReal.ofReal (C*g))^n := by rw [mul_pow]; ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)

private theorem ordinaryTorusSubsetSeries_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)] (hz : ‖nativeStepRatio D g 0‖ ≤ 1/2)
    {I : Type*} (f : I → ℕ) (he : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (n : ℕ)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) (hr : read 1 = 0) :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let A : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let B l := nativeCenteredPairedWord c L T A (β l) (U l)
    let J := nativeCenteredPositionInput D g L 0
    let test := nativeCenteredRetainedRead c L T A read
    (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) →
    (∀ u, HasSum (fun l => (basis _).coord u (B l)) ((basis _).coord u J)) →
    (∀ k γ (y : Fin k → ℝ × ℝ) z, test k γ (fun l => y l + z) = test k γ y) →
    HasSum (fun p : Fin (n+1) → I => ((n+1).factorial : ℂ)⁻¹ * (T : ℂ)^2 *
      ∑ K, nativeCenteredProjectedTorusSubsetPair D g 0 L 0 (fun i => β (p i)) (fun i => U (p i)) K test)
      (read (stepLogCoefficient (nativeReceivingCovariance D g L 0) (substitute J) (n+1))) := by
  intro c t T A B J test hCoord hReconstruct hTrans
  let cov := nativeReceivingCovariance D g L 0
  have hsum := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    f c L T A β U cov read J (n+1) hCoord hReconstruct
  refine hsum.congr_fun fun p => ?_
  have h := nativeCenteredRestoredCumulant_pair_eq_torusSubsetSum_of_translate D g 0 hL hz
    (fun k => he (p k)) 0 (fun k => β (p k)) (fun k => U (p k)) read hr hTrans
  dsimp only at h
  rw [h, mul_assoc]

private theorem selectedOrdinaryFirstShell_tupleBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ‖nativeStepRatio D g 0‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c →
      ∀ [Fact (0 < c/2*L)] {n : ℕ} (f : Fin (n+2) → ℕ), (∀ i, Even (f i)) →
      ∀ (β : ∀ i, Fin (f i) → Bool × Bool)
        (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ i, IsFiniteMeasure (U i).variation],
      ∀ a : ℝ, 0 ≤ a → ∀ test : (k : ℕ) → (Fin k → Bool × Bool) → (Fin k → ℝ × ℝ) → ℂ,
      (∀ k γ, Measurable (test k γ)) → (∀ k γ y, ‖test k γ y‖ ≤ a^k) →
      let ρ := a + 4 * Real.sqrt Γ
      let T := c/2*L
      let S := ∑ K, nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β U K test
      ‖((n+2).factorial : ℂ)⁻¹ * (T : ℂ)^2 * S‖ₑ ≤
        ENNReal.ofReal (T^2) * ENNReal.ofReal θ ^ (n+1) *
          ∏ k, ENNReal.ofReal (ρ^(f k)) * (U k).variation univ := by
  obtain ⟨B,Γ,hB,hΓ,H⟩ := selectedCenteredZero_projectedTorusSubsetSum_le P
  have hθ : 0 < B/Γ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨B/Γ,Γ,hθ,hΓ,?_⟩
  intro i g D c hz L hL hp hpT n f hf β U hU a ha test htest htestBound ρ T S
  have hh := H i g hz hL hp (show 0 < n+1 by omega) f hf β 0 U a ρ ha le_rfl test htest htestBound
  exact nonlinearOrdinaryOrder_le (n := n) (S := S) hpT.out.le hθ.le
    (add_nonneg ha (by positivity)) f (fun k => (U k).variation univ) ((enorm_sum_le _ _).trans hh)

private theorem nonlinearOrdinaryTest_le_of_mass {I : Type*} {y : ℂ}
    {T θ C g : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hsmall : ENNReal.ofReal θ * ENNReal.ofReal (C*g) ≤ (2 : ℝ≥0∞)⁻¹) {n : ℕ}
    (m : I → ℝ≥0∞) (hMass : (∑' l, m l) ≤ ENNReal.ofReal (C*g))
    (F : (Fin (n+2) → I) → ℂ) (hS : HasSum F y)
    (hTerm : ∀ p, ‖F p‖ₑ ≤ ENNReal.ofReal (T^2) * ENNReal.ofReal θ ^ (n+1) * ∏ k, m (p k)) :
    ‖y‖ₑ ≤ ENNReal.ofReal (T^2 * (θ*C^2) * g^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  calc
    _ ≤ ∑' p, ENNReal.ofReal (T^2) * ENNReal.ofReal θ ^ (n+1) * ∏ k, m (p k) :=
        hS.enorm_le_of_bounded ENNReal.summable.hasSum hTerm
    _ ≤ ENNReal.ofReal (T^2) * ENNReal.ofReal θ ^ (n+1) * ENNReal.ofReal (C*g)^(n+2) := by
      rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+2) => m),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hMass _)
    _ ≤ _ := nonlinearOrdinaryOrderSum_le hθ hC hg hsmall n

/-- For the signed shell-zero ordinary input, all connected contributions
of arity `n+2` to a translation-invariant positive-field read have a
geometric envelope. The read may test any retained degree. The estimate
removes exactly one Haar area and starts at order `‖g‖²` (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem selectedOrdinaryFirstShell_nonlinearTest_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        ∀ (L : ℝ), 0 < L → 1 ≤ t*L → ‖adaptedMode L (0,0)‖ ≤ c →
          let T := t*L
          ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
          let test := nativeCenteredRetainedRead c L T A read
          (∀ k γ (y : Fin k → ℝ × ℝ) z, test k γ (fun l => y l + z) = test k γ y) →
          (∀ k γ y, ‖test k γ y‖ ≤ a^k) →
          ∀ n : ℕ, ‖read (stepLogCoefficient (nativeReceivingCovariance D g L 0)
            (substitute (nativeCenteredPositionInput D g L 0)) (n+2))‖ₑ ≤
              ENNReal.ofReal (T^2 * C * ‖g‖^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  classical
  obtain ⟨θ,Γ,hθ,hΓ,H⟩ := selectedOrdinaryFirstShell_tupleBound P
  let ρ := a + 4*Real.sqrt Γ
  have hρ : 1 ≤ ρ := ha.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,C,κ,hd,hC,_,hU⟩ := selectedCenteredZeroInput_weightedMeasureLimit P ρ hρ
  obtain ⟨dz,Cz,hdz,_,hz⟩ := selectedNativeUV_kinetic_le P
  let δ := min (min d dz) (2*θ*C)⁻¹
  refine ⟨δ, θ*C^2, lt_min (lt_min hd hdz) (by positivity), by positivity, ?_⟩
  intro i g hg D c t Q A L hL hSide hp T read hr test htrans htest n
  have hgd := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgz := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hratio : ‖nativeStepRatio D g 0‖ ≤ 1/2 := (hz i g hgz).2.1
  obtain ⟨U,V,hUfinite,_,_,hReconstruct,_⟩ := hU i g hgd
  let positiveSide : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  let finiteCoefficients (l : NativeCenteredZeroIndex) : IsFiniteMeasure (U L l).variation := hUfinite L l
  obtain ⟨hMass,hCoord,hReconstructCoord⟩ := hReconstruct L hL hSide
  let f := nativeCenteredZeroDegree
  let β := nativeCenteredZeroColors
  let m (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^f l) * (U L l).variation univ
  let J := nativeCenteredPositionInput D g L 0
  let cov := nativeReceivingCovariance D g L 0
  have he (l : NativeCenteredZeroIndex) : Even (f l) := by
    cases l with
    | inl l => exact l.1.property.2
    | inr l => change Even 2; decide
  let S (p : Fin (n+2) → NativeCenteredZeroIndex) :=
    ∑ K, nativeCenteredProjectedTorusSubsetPair D g 0 L 0 (fun i => β (p i)) (fun i => U L (p i)) K test
  have hS : HasSum (fun p => ((n+2).factorial : ℂ)⁻¹ * (T : ℂ)^2 * S p)
      (read (stepLogCoefficient cov (substitute J) (n+2))) :=
    ordinaryTorusSubsetSeries_hasSum D g hL hratio f he β (U L) (n+1) read hr
      hCoord hReconstructCoord htrans
  have hsmall : ENNReal.ofReal θ * ENNReal.ofReal (C*‖g‖) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hh := hg.trans_le (min_le_right _ _)
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < 2*θ*C)] at hh
    nlinarith only [hh]
  refine nonlinearOrdinaryTest_le_of_mass hθ.le hC.le (norm_nonneg g) hsmall m hMass _ hS ?_
  intro p
  exact H i g hratio hL hp (f ∘ p) (fun k => he (p k)) (fun k => β (p k)) (fun k => U L (p k))
    a (zero_le_one.trans ha) test (fun k γ => (nativeCenteredRetainedRead_measurable_bounded c L T A read k γ).1) htest

end TiltedIsing.Impl.Reference.Packet7R1
