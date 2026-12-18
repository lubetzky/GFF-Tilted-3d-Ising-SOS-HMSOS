-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroInput
public import TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.Reference.ReceivingScalar
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import TiltedIsing.Impl.Grassmann.Even
public import TiltedIsing.Impl.Reference.SelectedCenteredKineticVolume
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import TiltedIsing.Impl.Reference.SelectedCenteredKineticBudget
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import Mathlib.Tactic

/-! # Joint incoming mass for the first centered connected shell -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem steinerWeight_le_nativeWeight {I : Type*} [Fintype I] [Nonempty I]
    (T : ℝ) [Fact (0 < T)] {κ k : ℝ} (hκ : 0 ≤ κ) (hk : 2*κ ≤ k)
    (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T κ x ≤ nativeUVWeight k (referenceUV_toSquareTorus T ∘ x) := by
  have hhalf : 0 ≤ k/2 := by linarith
  refine le_trans ?_ (show referenceUV_torusSteinerWeight T (k/2) x ≤ _ from by
    simpa only [show 2*(k/2) = k by ring] using
      referenceUV_torusSteinerWeight_le_nativeUVWeight T (k/2) hhalf x)
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith)
    (referenceUV_steinerLength_nonneg _ (Finset.univ_nonempty.image _))

private theorem kineticSteinerWeight_le (T : ℝ) [Fact (0 < T)] {κ k : ℝ}
    (hκ : 0 ≤ κ) (hk : κ ≤ k) (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T κ x ≤ ENNReal.ofReal
      (referenceUV_steinerEdgeWeight k ((2 : ℝ) • (x (.inl 0) - x (.inl 1)) : ℝ × ℝ) 0) := by
  classical
  let q := referenceUV_toSquareTorus T
  let u := x (Sum.inl 0)
  let v := x (Sum.inl 1)
  have hS : Finset.univ.image (q ∘ x) = {q u, q v} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with i | i
      · fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Fin.elim0 i
    · rintro (rfl | rfl)
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inl 1, rfl⟩
  have hd : dist (q u) (q v) ≤ ‖u-v‖ := by
    rw [dist_eq_norm, ← show q (u-v) = q u - q v from
      Prod.ext (AddCircle.coe_sub T u.1 v.1) (AddCircle.coe_sub T u.2 v.2)]
    exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
  have htwo : dist (q u) (q v) ≤ dist ((2 : ℝ) • (u-v) : ℝ × ℝ) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact hd.trans (by linarith [norm_nonneg (u-v)])
  unfold referenceUV_torusSteinerWeight
  change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image (q ∘ x))) ≤ _
  rw [hS, referenceUV_steinerWeight, referenceUV_steinerLength_pair, Finset.coe_insert,
    Finset.coe_singleton, Metric.diam_pair, referenceUV_steinerEdgeWeight]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_)
    (Real.exp_nonneg _) (sq_nonneg _))
  · exact pow_le_pow_left₀ (by positivity) (by linarith only [htwo]) 2
  · exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt htwo) (Real.sqrt_nonneg _)
      (by linarith)

private theorem inverseRatio_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖(1+z)⁻¹‖ ≤ 2 := by
  have h := norm_sub_le (1+z) z
  rw [add_sub_cancel_right, norm_one] at h
  rw [norm_inv]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private theorem degreeWeight_pay_division {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : ‖z‖ ≤ 1/2) (f : ℕ) :
    ENNReal.ofReal (a^f) * ‖(1+z)⁻¹ ^ (f/2)‖ₑ ≤ ENNReal.ofReal ((2*a)^f) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg ha.le _), norm_pow, mul_pow, mul_comm (2^f)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.le _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (inverseRatio_norm_le_two hz) _).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))

private theorem centeredLocalizedInput_off_even_positive
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart
      (gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g L N) ≠ 0) :
    let c := packet7InitialRadius G
    let Q := packet7C3Parameters G
    let z := nativeStepRatio G g 0
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    ∀ (u : Finset (Fin (4*irDim c L))), ¬ (2 ≤ u.card ∧ Even u.card) →
      (basis _).coord u J = 0 := by
  classical
  intro c Q z J u hu
  have hKinetic : parityMap _ (nativeCenteredKinetic Q c L 0 z) =
      nativeCenteredKinetic Q c L 0 z := by
    simp only [nativeCenteredKinetic, map_smul, map_sum, map_mul, parityMap_phiMode, neg_mul_neg]
  have hEven : parityMap _ J = J := by
    have he := parityMap_gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L
    change parityMap _ (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L) =
      gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L at he
    simp only [J, parityMap_rescaleEven, map_sub, he, hKinetic]
  by_cases he : Even u.card
  · have hc : u.card = 0 := by
      obtain ⟨k,hk⟩ := he
      by_contra h
      exact hu ⟨by omega, ⟨k,hk⟩⟩
    rw [Finset.card_eq_zero.mp hc]
    change scalarPart J = 0
    have hv := scalarPart_nativePotential_eq_zero_of_vacua G g L 0 hUV (by simp)
    change scalarPart (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L) = 0 at hv
    simp only [J, scalarPart_rescaleEven, map_sub, hv, nativeCenteredKinetic, map_smul, map_sum,
      scalarPart_mul, scalarPart_phiMode, zero_mul, smul_zero, Finset.sum_const_zero, sub_zero]
  · exact coord_eq_zero_of_parity_of_odd (Nat.not_even_iff_odd.mp he) hEven

/-- At the first absorbed shell, the actual ordinary restart and the
localized kinetic subtraction have a joint degree-weighted Steiner
mass after the single field division, uniformly on the selected complex
disc. The signed coordinate series and the orderwise total-variation plane
limit use these same ordinary measures. The localized kinetic measures
also converge in variation in their signed two-field ordering.
The localization used here agrees in the centered vacuum and outgoing
pair with the native kinetic subtraction (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredZeroInput_signedBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
    let Side := {T : ℝ // 1 ≤ T}
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∃ (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → Side → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (Uplane : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) (η : ℝ≥0∞), 0 < η →
          ∀ᶠ T in (atTop : Filter Side), ∀ w : K,
            VectorMeasure.etvDist (U f hf β w T r) (Uplane f hf β w r) ≤ η) ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
          let G := packet7C3SelectedChart P i
          let Q := packet7C3Parameters G
          let c := packet7InitialRadius G
          let v := c/2
          let z := nativeStepRatio G g 0
          let coupling := g / (Q.discriminant : ℂ)
          let a : ℂ := (Real.sqrt (v^3 * Q.sqrtDisc) : ℂ)⁻¹
          (∀ ω : ℤˣ,
            let m q := a^2 * (v : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q
            let μplane := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map
              nativeCenteredKineticPositions
            IsFiniteMeasure μplane.variation ∧ Tendsto
              (fun T : ℝ => (nativeCenteredC3KineticCoefficient Q v T 0 z a ω -
                μplane).variation Set.univ) atTop (𝓝 0)) ∧
          ∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ v*L),
          let T := v*L
          let side : Side := ⟨T, hSide⟩
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let w : K := ⟨v, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
          let μ := nativeCenteredC3KineticCoefficient Q v T 0 z a
          let J := rescaleEven (1+z)⁻¹
            (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
              nativeCenteredKinetic Q c L 0 z)
          let mass (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * coupling^(r+1)‖ₑ *
              ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x
                ∂(U f hf β w side (r+1)).variation
            else 0
          let kinMass := ‖(1+z)⁻¹‖ₑ * ∑ ω : ℤˣ,
            ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(μ ω).variation
          nativeDivisor G g 0 ≠ 0 ∧
          (∀ᶠ N : ℤ in atTop, scalarPart
            (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
          (∑' f, ENNReal.ofReal (ρ^f) * mass f) +
            ENNReal.ofReal (ρ^2) * kinMass ≤ ENNReal.ofReal (C * ‖g‖) ∧
          (∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
            let ordinary (r : ℕ) :=
              coupling^(r+1) * ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β
                (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
                ∂[ContinuousLinearMap.mul ℝ ℂ;
                  referenceUV_restoreCoefficient T (U u.card hu β w side (r+1))]
            let kinetic :=
              ∑ ω : ℤˣ, ∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ 2
                (fun i => packet7C3RetainedPositionProbe c L T a
                  (decide (ω = 1), i = 0) (y (.inl i))))
                ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ ω)]
            HasSum (fun r : ℕ => (1+z)⁻¹ ^ (u.card/2) *
              (ordinary r - if r = 0 then kinetic else 0)) ((basis _).coord u J)) ∧
          (1 ≤ ρ →
            let V := nativeCenteredZeroMeasure z coupling (fun f hf β r => U f hf β w side r) μ
            let B l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (V l)
            (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ) ≤
              ENNReal.ofReal (C * ‖g‖) ∧
            (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) ∧
            (∀ u, HasSum (fun l => (basis _).coord u (B l)) ((basis _).coord u J))) := by
  classical
  intro K Side
  have hl : 0 < s.val / (4 * (1+b*s.val)) :=
    div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hK : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨ku, hku, du, hdu, Cu, hCu, U, Uplane, hplane, hU, hPair⟩ :=
    nativeCenteredZeroInput_coord_hasSum_on_compact K isCompact_Icc hK (2*ρ) (by positivity)
  obtain ⟨Ck, kk, hCk, hkk, hKin⟩ := nativeCenteredC3KineticCoefficient_weightedMass nativeUVC3Parameters
  obtain ⟨dz, Cz, hdz, hCz, hz⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨dv, hdv, hVac⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hK
  let κ := min (ku/2) kk
  let d := min (min du dv * s.val^2) dz
  let C := Cu/s.val^2 + 8*ρ^2*Ck*Cz
  have hs : 0 < s.val^2 := by positivity [s.property]
  have hκ : 0 < κ := lt_min (by positivity) hkk
  have hκu : 2*κ ≤ ku := by linarith [min_le_left (ku/2) kk]
  have hκk : κ ≤ kk := min_le_right _ _
  refine ⟨d, C, κ, lt_min (mul_pos (lt_min hdu hdv) hs) hdz,
    by dsimp [C]; positivity, hκ, U, Uplane, hplane, ?_⟩
  intro i g hg G Q c v z coupling a
  refine ⟨fun ω => tendsto_nativeCenteredC3KineticCoefficient_variation Q v 0 z a ω, ?_⟩
  intro L hL hSide T side w μ J mass kinMass
  have hv : 0 < v := hK w.property
  have hT : 0 < T := zero_lt_one.trans_le hSide
  letI periodPositive : Fact (0 < T) := ⟨hT⟩
  obtain ⟨hz₁, hz₂, hz₃⟩ := hz i g (hg.trans_le (min_le_right _ _))
  have hcoupling : ‖coupling‖ ≤ ‖g‖ / s.val^2 := norm_selected_div_discriminant_le P i g
  have hcouplingSmall : ‖coupling‖ < min du dv :=
    hcoupling.trans_lt ((div_lt_iff₀ hs).mpr (hg.trans_le (min_le_left _ _)))
  have hcouplingd : ‖coupling‖ < du := hcouplingSmall.trans_le (min_le_left _ _)
  have hOrd := hU w side coupling hcouplingd
  have hOrd' : (∑' f, ENNReal.ofReal (ρ^f) * mass f) ≤
      ENNReal.ofReal ((Cu/s.val^2) * ‖g‖) := by
    refine le_trans ?_ (hOrd.trans (ENNReal.ofReal_le_ofReal ?_))
    · apply ENNReal.tsum_le_tsum
      intro f
      by_cases hf : 2 ≤ f
      · letI slotsNonempty : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
        simp only [mass, dite_eq_left hf, enorm_mul, ← ENNReal.tsum_mul_left, ← mul_assoc]
        apply ENNReal.tsum_le_tsum
        intro r
        rw [show ‖coupling^(r+1)‖ₑ = ENNReal.ofReal (‖coupling‖^(r+1)) by rw [← ofReal_norm, norm_pow]]
        exact mul_le_mul'
          (mul_le_mul' (degreeWeight_pay_division hρ hz₂ f) le_rfl)
          (Finset.sum_le_sum fun β _ => lintegral_mono (steinerWeight_le_nativeWeight T hκ.le hκu))
      · simp [mass, hf]
    · calc
        Cu * ‖coupling‖ ≤ Cu * (‖g‖ / s.val^2) := mul_le_mul_of_nonneg_left hcoupling hCu.le
        _ = _ := by ring
  have hκmass (ω : ℤˣ) : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(μ ω).variation)
      ≤ ENNReal.ofReal (2*Ck*Cz*‖g‖) := by
    refine (lintegral_mono (kineticSteinerWeight_le T hκ.le hκk)).trans ?_
    have H := hKin Q rfl v T hv hT 0 z ω
    simp only [pow_zero, div_one] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_left hz₁ hCk.le]
  have hkin' : ENNReal.ofReal (ρ^2) * kinMass ≤ ENNReal.ofReal ((8*ρ^2*Ck*Cz)*‖g‖) := by
    have hr : ‖(1+z)⁻¹‖ₑ ≤ ENNReal.ofReal 2 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (inverseRatio_norm_le_two hz₂)
    have hcard : Fintype.card ℤˣ = 2 := by decide
    calc
      _ ≤ ENNReal.ofReal (ρ^2) * (ENNReal.ofReal 2 *
          ∑ _ : ℤˣ, ENNReal.ofReal (2*Ck*Cz*‖g‖)) := by
        exact mul_le_mul' le_rfl (mul_le_mul' hr (Finset.sum_le_sum fun ω _ => hκmass ω))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, hcard, two_nsmul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg ρ)]
        congr 1
        ring
  have hUV : ∀ᶠ N : ℤ in atTop, scalarPart
      (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0 := by
    obtain ⟨hwidth, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
    filter_upwards [eventually_ge_atTop (k+2)] with N hN
    let M := (N-k-1).toNat
    have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by omega)
    have hM' : 1 ≤ M := by omega
    have he : N = (M : ℤ)+k+1 := by omega
    rw [he, packet7C3WardUVVacuum_eq_transported G L hL k hwidth hk top M hM' (htop L hL M) g]
    exact hVac w T hT hSide top M coupling (hcouplingSmall.le.trans (min_le_right _ _))
  have hbudget : (∑' f, ENNReal.ofReal (ρ^f) * mass f) + ENNReal.ofReal (ρ^2) * kinMass ≤
      ENNReal.ofReal (C * ‖g‖) := by
    refine (add_le_add hOrd' hkin').trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [C]
    ring
  have hpaired := hPair G w.property L hL hSide g hcouplingd
  refine ⟨hz₃, hUV, hbudget, hpaired, ?_⟩
  intro hρ₁ V B
  let U₀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) := fun r => U f hf β w side r
  have hmassV : (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ) ≤
      ENNReal.ofReal (C * ‖g‖) := by
    refine (nativeCenteredZeroMeasure_mass_le z coupling U₀ μ ρ).trans ?_
    refine (add_le_add ?_ ?_).trans hbudget
    · apply ENNReal.tsum_le_tsum
      intro f
      refine mul_le_mul' le_rfl ?_
      dsimp only [mass]
      split_ifs with hf
      · letI slotsNonempty : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
        apply ENNReal.tsum_le_tsum
        intro r
        apply mul_le_mul' le_rfl
        exact Finset.sum_le_sum fun β _ => by
          rw [← lintegral_one]
          exact lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ.le)
      · exact le_rfl
    · refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      exact Finset.sum_le_sum fun ω _ => by
        rw [← lintegral_one]
        exact lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ.le)
  have hmassV₀ : (∑' l, (V l).variation univ) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun l => ?_).trans_lt (hmassV.trans_lt ENNReal.ofReal_lt_top)
    apply le_mul_of_one_le_left'
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ₁)
  have hFinite (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (U₀ f hf β (r+1)).variation := by
    letI slotsNonempty : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
    let e : ℂ := (du/2 : ℝ)
    have he : ‖e‖ = du/2 := Complex.norm_of_nonneg (by positivity)
    have HE := hU w side e (he.trans_lt (by linarith))
    let D (n : ℕ) := ENNReal.ofReal ((2*ρ)^n)
    let q (r : ℕ) := ENNReal.ofReal (‖e‖^(r+1))
    let I (f : ℕ) (r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑ β, ∫⁻ y, nativeUVWeight ku (referenceUV_toSquareTorus T ∘ y) ∂(U₀ f hf β r).variation
      else 0
    have hI : (U₀ f hf β (r+1)).variation univ ≤ I f (r+1) := by
      rw [show I f (r+1) = ∑ β, ∫⁻ y,
        nativeUVWeight ku (referenceUV_toSquareTorus T ∘ y) ∂(U₀ f hf β (r+1)).variation by
        simp only [I, dite_eq_left hf]]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ β))
      rw [← lintegral_one]
      exact lintegral_mono fun y => nativeUVWeight_one_le ku hku.le _
    have hbound : (D f * q r) * (U₀ f hf β (r+1)).variation univ < ⊤ := by
      rw [mul_assoc]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hI)).trans_lt ?_
      refine (mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun l => q l * I f (l+1)) r)).trans_lt ?_
      exact (ENNReal.le_tsum (f := fun f => D f * ∑' l, q l * I f (l+1)) f).trans_lt
        (HE.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨lt_top_iff_ne_top.mpr fun heq => ?_⟩
    have hD : D f ≠ 0 := (ENNReal.ofReal_pos.mpr
      (show 0 < (2*ρ)^f by positivity)).ne'
    have hq : q r ≠ 0 := (ENNReal.ofReal_pos.mpr
      (show 0 < ‖e‖^(r+1) by rw [he]; positivity)).ne'
    rw [heq, ENNReal.mul_top (mul_ne_zero hD hq)] at hbound
    exact lt_irrefl _ hbound
  haveI ordinaryFinite (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (U₀ f hf β (r+1)).variation := hFinite f hf β r
  haveI kineticFinite (ω : ℤˣ) : IsFiniteMeasure (μ ω).variation :=
    pinnedKineticCoefficient_finite _ _ _
  have hSeries (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card ∧ Even u.card) :
      HasSum (fun r => (basis _).coord u (nativeCenteredZeroPairedOrder c L T a z coupling U₀ μ r))
        ((basis _).coord u J) := by
    refine (hpaired u hu.1).congr_fun fun r => ?_
    exact nativeCenteredZeroPairedOrder_coord c L T a z coupling U₀ μ r u hu.1
  have hOff := centeredLocalizedInput_off_even_positive G g L hUV
  refine ⟨hmassV, ?_⟩
  exact nativeCenteredZeroMeasure_hasSum_of_orders c L T a z coupling U₀ μ J hmassV₀ hSeries hOff

end TiltedIsing.Impl.Reference.Packet7R1
