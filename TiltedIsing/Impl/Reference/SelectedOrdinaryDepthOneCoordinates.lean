-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOne
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedKineticArityLimit
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import TiltedIsing.Impl.Reference.SelectedOrdinaryHaarCoordinates
import Mathlib.Tactic

/-! # Actual depth-one ordinary coefficients after signed Haar restoration -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem ordinaryFirstInput_halfScaleMass_le
    {f : ℕ} (hf : 0 < f) (T a κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < (1/2 : ℝ)*T)]
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ κ')
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ENNReal.ofReal (a^f * (Real.sqrt (1/2))^f / (1/2)^2) *
        (∫⁻ x, referenceUV_torusSteinerWeight ((1/2 : ℝ)*T) κ
          (fun l => (1/2 : ℝ) • x l) ∂μ.variation) ≤
      4 * (ENNReal.ofReal (a^f) * ∫⁻ x, referenceUV_torusSteinerWeight T κ' x ∂μ.variation) := by
  have hT : 0 < T := Fact.out
  have : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0,hf⟩⟩
  have hw (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_torusSteinerWeight ((1/2 : ℝ)*T) κ (fun l => (1/2 : ℝ) • x l) ≤
        referenceUV_torusSteinerWeight T κ' x := by
    let : Fact (0 < (1 : ℝ)*T) := ⟨by simpa using hT⟩
    have h := referencePlanar_scaledTorusSteinerWeight_mono T (1/2) 1 κ hT
      (by norm_num) zero_lt_one (by norm_num) hκ x
    exact (by simpa only [one_mul, one_smul] using h :
      referenceUV_torusSteinerWeight ((1/2 : ℝ)*T) κ (fun l => (1/2 : ℝ) • x l) ≤
        referenceUV_torusSteinerWeight T κ x).trans (torusSteinerWeight_mono_exponent T hκ' x)
  have hfactor : a^f * (Real.sqrt (1/2))^f / (1/2)^2 ≤ 4 * a^f := by
    have h := pow_le_one₀ (Real.sqrt_nonneg (1/2))
      (Real.sqrt_le_one.mpr (by norm_num : (1/2 : ℝ) ≤ 1)) (n := f)
    calc
      _ ≤ a^f * 1 / (1/2)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (pow_nonneg ha f)) (by positivity)
      _ = _ := by ring
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor) (lintegral_mono hw)

/-- On the guarded first successor, the signed ordered measures in the depth-one
ordinary budget reconstruct every positive even slow coordinate on the receiving
mask. The connected orders keep their period and plane bounds. The separate
degree-two measure implements the actual kinetic subtraction. The total
positive-field mass is linear in the coupling in the next shell’s units. -/
theorem selectedOrdinaryFirstInput_haarCoordinates
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ δ C₁ C₂ Ck κ κk : ℝ, 0 < δ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < Ck ∧ 0 < κ ∧ 0 < κk ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let z := nativeStepRatio D g 1
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let I n := Fin (n+1) → NativeCenteredZeroIndex
        let K (n : ℕ) (p : I n) := ∀ l, Finset (Fin (nativeCenteredZeroDegree (p l)))
        let M (n : ℕ) := if n = 0 then ENNReal.ofReal (C₁ * ‖g‖)
          else ENNReal.ofReal (C₂ * ‖g‖^2) * (2 : ℝ≥0∞)⁻¹ ^ (n-1)
        let μ (L : ℝ) (w : ℤˣ) := (-(1+z)⁻¹) •
          nativeCenteredC3KineticCoefficient Q t (t*L) 1 z A w
        let μplane (w : ℤˣ) := (-(1+z)⁻¹) •
          (volume.withDensityᵥ (shellInverseFourierInterpolation
            (fun q => A^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 1 z w q))).map
              nativeCenteredKineticPositions
        ∃ (f : ∀ n p, K n p → ℕ) (β : ∀ n p k, Fin (f n p k) → Bool × Bool)
          (ν : ℝ → ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (νplane : ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (E : ∀ n, I n → ℝ≥0∞),
          ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 1 ≠ 0 ∧
          (∀ w, IsFiniteMeasure (μplane w).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (μ L w) (μplane w)) atTop (𝓝 0) ∧
            (∫⁻ x, referencePlanar_steinerWeight κk x ∂(μplane w).variation) ≤
              ENNReal.ofReal (Ck * ‖g‖)) ∧
          (∀ L n p k, IsFiniteMeasure (ν L n p k).variation) ∧
          (∀ n p k, IsFiniteMeasure (νplane n p k).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (ν L n p k) (νplane n p k)) atTop (𝓝 0)) ∧
          (∀ n, (∑' p, E n p) ≤ M n) ∧
          (∀ n, (∑' p, ∑ k, ENNReal.ofReal (a^(f n p k)) *
            (∫⁻ x, referencePlanar_steinerWeight κ x ∂(νplane n p k).variation)) ≤ M n) ∧
          ∀ᶠ L : ℝ in atTop, ∀ (hSide : 1 ≤ t*L),
            let T := t*L
            letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
            nativeReceivingVacuum D g L 0 ≠ 0 ∧
            (∀ w, IsFiniteMeasure (μ L w).variation ∧
              (∫⁻ x, referenceUV_torusSteinerWeight T κk x ∂(μ L w).variation) ≤
                ENNReal.ofReal (Ck * ‖g‖)) ∧
            (∀ n p, (∑ k, ENNReal.ofReal (a^(f n p k)) *
              (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(ν L n p k).variation)) ≤ E n p) ∧
            (let κ' := min κ κk
             let r : ℝ := 1/2
             letI : Fact (0 < r*T) := ⟨mul_pos (by norm_num) Fact.out⟩
             let mass (m : ℕ) (U : VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
               ENNReal.ofReal (a^m * (Real.sqrt r)^m / r^2) *
                 ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ' (fun l => r • x l) ∂U.variation
             (∑' n, ∑' p, ∑ k, if 0 < f n p k ∧ Even (f n p k) then mass _ (ν L n p k) else 0) +
                 (∑ w : ℤˣ, mass 2 (μ L w)) ≤
               ENNReal.ofReal ((4*(C₁+2*C₂) + 4*(Fintype.card ℤˣ : ℝ)*a^2*Ck) * ‖g‖)) ∧
            ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
              (∀ l ∈ u, InPhiBlock l) → Even u.card →
              let read := (basis (irDim c L)).coord u
              (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
              (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
              let R n := ∑' p, ∑ k, if Even (f n p k) then
                read (nativeCenteredPairedWord c L T A (β n p k) (ν L n p k)) else 0
              let S := ∑ w : ℤˣ, read (nativeCenteredPairedWord c L T A
                (fun i : Fin 2 => (decide (w = 1), i = 0)) (μ L w))
              HasSum (fun n => R n + if n = 0 then S else 0)
                (read (gmt20NativeShellInput Q c L z (V 1 L))) := by
  classical
  obtain ⟨d,C₁,C₂,Ck,κ,κk,hd,hC₁,hC₂,hCk,hκ,hκk,H⟩ :=
    selectedOrdinaryFirstInput_signedPlaneOrders P a ha
  obtain ⟨dt,hdt,HT⟩ := selectedOrdinaryInput_translate P
  refine ⟨min (min d dt) 1,C₁,C₂,Ck,κ,κk,lt_min (lt_min hd hdt) zero_lt_one,hC₁,hC₂,hCk,hκ,hκk,?_⟩
  intro i g hg D c t Q A z V I K M μ μplane
  obtain ⟨f,β,ν,νplane,E,hz,hDiv,hKin,hFin,hPfin,hE,hPmass,hData⟩ :=
    H i g (hg.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨f,β,ν,νplane,E,hz,hDiv,hKin,hFin,hPfin,hE,hPmass,?_⟩
  filter_upwards [hData] with L hL
  intro hSide T
  let periodPositive : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  obtain ⟨hvac,hK,hMass,hRead⟩ := hL hSide
  refine ⟨hvac,hK,hMass,?_,?_⟩
  · intro κ' r mass
    let halfSide : Fact (0 < r*T) := ⟨mul_pos (by norm_num [r]) periodPositive.out⟩
    have hκ' : 0 ≤ κ' := le_min hκ.le hκk.le
    have hOrd : (∑' n, ∑' p, ∑ k, if 0 < f n p k ∧ Even (f n p k) then
        mass _ (ν L n p k) else 0) ≤ 4 * (∑' n, M n) := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      refine le_trans ?_ (mul_le_mul' le_rfl (hE n))
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro p
      refine le_trans ?_ (mul_le_mul' le_rfl (hMass n p))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      split_ifs with hf
      · exact ordinaryFirstInput_halfScaleMass_le hf.1 T a κ' κ
          (zero_le_one.trans ha) hκ' (min_le_left _ _) (ν L n p k)
      · exact zero_le
    have hKinetic : (∑ w : ℤˣ, mass 2 (μ L w)) ≤
        ENNReal.ofReal (4 * (Fintype.card ℤˣ : ℝ) * a^2 * Ck * ‖g‖) := by
      calc
        _ ≤ ∑ w : ℤˣ, 4 * (ENNReal.ofReal (a^2) * ENNReal.ofReal (Ck * ‖g‖)) := by
          apply Finset.sum_le_sum
          intro w _
          refine (ordinaryFirstInput_halfScaleMass_le (by decide : 0 < 2) T a κ' κk
            (zero_le_one.trans ha) hκ' (min_le_right _ _) (μ L w)).trans ?_
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hK w).2)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_mul (sq_nonneg a),
            ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    have hM : (∑' n, M n) ≤ ENNReal.ofReal ((C₁+2*C₂) * ‖g‖) := by
      rw [tsum_eq_zero_add' ENNReal.summable]
      simp only [M, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric_two]
      have hg₁ := hg.trans_le (min_le_right _ _)
      rw [mul_comm _ (2 : ℝ≥0∞), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hg₂ := mul_le_mul_of_nonneg_right hg₁.le (norm_nonneg g)
      nlinarith only [mul_le_mul_of_nonneg_left hg₂ (show 0 ≤ 2*C₂ by positivity)]
    refine (add_le_add (hOrd.trans (mul_le_mul' le_rfl hM)) hKinetic).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro u hu hPhi hEven read hlow₀ hlow₁ R S
    let X := gmt20NativeShellInput Q c L z (V 1 L)
    have ht : 0 < t := half_pos (packet7Radius_pos D)
    have hLp : 0 < L := pos_of_mul_pos_right (show 0 < t*L from Fact.out) ht.le
    have hX (y : ℝ × ℝ) : nativeOrdinaryTranslate c L T y X = X :=
      HT i g (hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))) L hLp hSide 1 z T y
    let N : Prop := ∀ y, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T y l) = 1
    by_cases hN : N
    · have hreadOne : read 1 = 0 := by
        change (basis _).coord u (1 : Alg (irDim c L)) = 0
        rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp [Ne.symm (Finset.nonempty_iff_ne_empty.mp hu)]
      have htr (n β y w) :
          nativeCenteredRetainedRead c L T A read n β (fun l => y l + w) =
            nativeCenteredRetainedRead c L T A read n β y :=
        nativeCenteredRetainedRead_coord_translate_of_neutral c L T A u hN n β y w
      refine (hRead read hreadOne hlow₀ hlow₁ htr).congr_fun fun n => ?_
      congr 1
      apply tsum_congr
      intro p
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      let finiteCoeff := hFin L n p k
      by_cases h : Even (f n p k)
      · rw [ite_eq_left h, nativeCenteredPairedWord_coord_eq_haarNeutral c L T A u h,
          ite_eq_left hN]
      · rw [ite_eq_right h]
        have hne : u.card ≠ f n p k := fun he => h (he ▸ hEven)
        have H₀ (y : (Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) :
            nativeCenteredRetainedRead c L T A read (f n p k) (β n p k) (y ∘ Sum.inl) = 0 := by
          change ((Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L)))).coord u)
            (ExteriorAlgebra.ιMulti ℂ (f n p k) (fun l =>
              packet7C3RetainedPositionProbe c L T A (β n p k l) (y (.inl l)))) = 0
          exact coord_wedge_eq_zero_of_card_ne _ u (2*irDim c L) (by omega) hne
        change 0 = (T : ℂ)^2 * (∫ᵛ y, nativeCenteredRetainedRead c L T A read
          (f n p k) (β n p k) (y ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; ν L n p k])
        simp only [H₀, VectorMeasure.integral_zero, mul_zero]
    · have hx : read X = 0 := by
        by_contra hn
        exact hN (nativeOrdinaryTranslate_neutral_of_coord_ne_zero c L T X hX u hPhi hn)
      change HasSum (fun n => R n + if n = 0 then S else 0) (read X)
      have hR (n : ℕ) : R n = 0 := by
        unfold R
        refine (tsum_congr fun p => Finset.sum_eq_zero fun k _ => ?_).trans tsum_zero
        let finiteCoeff := hFin L n p k
        by_cases h : Even (f n p k)
        · rw [ite_eq_left h, nativeCenteredPairedWord_coord_eq_haarNeutral c L T A u h, ite_eq_right hN]
        · rw [ite_eq_right h]
      have hS : S = 0 := by
        apply Finset.sum_eq_zero
        intro w _
        let finiteKinetic := (hK w).1
        change (basis _).coord u (nativeCenteredPairedWord c L T A _ (μ L w)) = 0
        rw [nativeCenteredPairedWord_coord_eq_haarNeutral c L T A u (by decide : Even 2), ite_eq_right hN]
      simpa only [hx,hR,hS,ite_self,add_zero] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)

end TiltedIsing.Impl.Reference.Packet7R1
