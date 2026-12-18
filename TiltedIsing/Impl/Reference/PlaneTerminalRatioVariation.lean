-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedRatioBudget
public import TiltedIsing.Impl.Reference.PlanePrescribedUnaryRatioDifference
public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
import all TiltedIsing.Impl.Reference.PlaneMarkedContactLinear
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import TiltedIsing.Impl.Reference.PositionShellFinite
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

/-! # Absolute terminal contact variation from the changed covariance -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem contactDifference_le
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs)
    (κ R a : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (U V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel 1) :
    let read Y := nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 Y l
    ‖read U - read V‖ₑ ≤ ENNReal.ofReal ((a^2)⁻¹) * ENNReal.ofReal R⁻¹ *
      (ENNReal.ofReal ((a * Real.sqrt R)^f * R^ordinaryJetOrder dirs) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U - V).variation) := by
  intro read
  rw [nativePositionMarkedContactAmplitudeP_sub trim β U V l]
  refine (nativePositionMarkedContactAmplitudeP_enorm_le_of_mass trim κ R a hκ hR ha β (U - V) l).trans_eq ?_
  rw [mul_assoc (ENNReal.ofReal ((a^2)⁻¹)) (ENNReal.ofReal R⁻¹), ← mul_assoc (ENNReal.ofReal R⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ R⁻¹)]
  congr 3
  rw [mul_pow, pow_succ]
  field_simp

/-- The sum of the absolute changes of the terminal rows pays one
prescribed covariance-ratio difference at fixed incoming field factors. -/
theorem selectedPositionPlaneMarkedContactRow_ratioDifference_enorm_tsum_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (incoming : ℂ) (a A : ℝ), 0 < a → 0 < A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
        (∀ m l k, (labels.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        let E := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0)
        let M := nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
          (fun l => incoming⁻¹^(labels.degree 1 l/2) • U 1 l)
        ENNReal.ofReal θ * E ≤ 1/2 →
        ∀ l : NativePositionLocalLabel 1,
        let row z := nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryPAtRatio D j z) incoming U l
        (∑' τ, ‖row z τ - row z' τ‖ₑ) ≤
          60 * ENNReal.ofReal ((a^2)⁻¹) * ‖z-z'‖ₑ * M := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionPlaneProperUnary_engineeringRatioDifference_of_inputMass P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneConnectedTuple_untrimmedRatioDifference_of_inputMass P
  refine ⟨2*θ, max Γu Γc, min κu κc, by positivity, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap I labels U incoming a A ha hA hReserve hGram hReserveC
    hDirs hWin E M hsmall l row
  have hR : 0 < R := by dsimp [R]; positivity
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
  let e (m : Fin 2) (p : I m) :=
    ENNReal.ofReal (A^(labels.degree m p) * (Real.sqrt R)^(labels.degree m p) *
      R^(ordinaryJetOrder (labels.directions m p) + m.val) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d m ^ (labels.degree m p/2)) • U m p).variation
  have hE : (∑' p, e 0 p) = E := by simp [d, e, E, nativeJetPlaneFamilyMass]
  have hM : (∑' p, e 1 p) = M := by simp [d, e, M, nativeJetPlaneFamilyMass]
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let F := C * ENNReal.ofReal R⁻¹
  let diff (τ : NativePositionPlaneMarkedContactIndex labels) := ‖row z τ - row z' τ‖ₑ
  have hUnits : F * ENNReal.ofReal R = C := by
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hR.ne',
      ENNReal.ofReal_one, mul_one]
  change (∑' τ, diff τ) ≤ _
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [ENNReal.tsum_sigma']
  have hCarry : (∑' p : I 1, diff (.inl (.inl p))) = 0 := by simp [diff, row, nativePositionPlaneMarkedContactRow]
  rw [hCarry, zero_add]
  have hU (p : I 1) : (∑' K, diff (.inl (.inr ⟨p,K⟩))) ≤ 8 * C * ‖z-z'‖ₑ * e 1 p := by
    let dirs : Fin 1 → Fin (labels.degree 1 p) → List (Fin 2) := fun _ => labels.directions 1 p
    let ν (x : ℂ) (K : NativePositionProperUnarySubset (labels.colors 1 p)) :=
      K.val.coefficient (nativePositionShellGeometryPAtRatio D j x) 0 dirs
        (fun k => ⟨0,k⟩) (fun _ => U 1 p) (fun _ => incoming⁻¹) 1
    let mass (K : NativePositionProperUnarySubset (labels.colors 1 p)) :=
      ENNReal.ofReal ((a * Real.sqrt R)^K.val.degree * R^ordinaryJetOrder (K.val.directions dirs)) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν z K - ν z' K).variation
    have hRaw := hUnary i g j z z' hg hz hz' κ hκ (hcap.trans (min_le_left ..)) (labels.even 1 p)
      (labels.positive 1 p) (labels.colors 1 p) (labels.directions 1 p) (hDirs 1 p)
      (U 1 p) incoming⁻¹ a A ha.le hA hReserve ((le_max_left ..).trans hGram) (hWin 1 p)
    have hFactor : ENNReal.ofReal (16*Γu/A^2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith [(le_max_left Γu Γc).trans hGram])
    let X := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 1 p).variation
    let f := labels.degree 1 p
    let k := ordinaryJetOrder (labels.directions 1 p)
    let v := ‖incoming⁻¹^(f/2)‖ₑ
    have hPrice : ENNReal.ofReal R * e 1 p =
        ENNReal.ofReal A^f * ENNReal.ofReal ((Real.sqrt R)^f * R^k) * v * X := by
      have hInput : (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
          ∂((incoming⁻¹^(f/2)) • U 1 p).variation) = v * X := by
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
          smul_eq_mul, ← enorm_eq_nnnorm]
      have hCoeff : R * (A^f * (Real.sqrt R)^f * R^(k+1) / R^2) =
          A^f * ((Real.sqrt R)^f * R^k) := by
        rw [pow_succ]
        field_simp
      change ENNReal.ofReal R * (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(k+1) / R^2) *
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
          ∂((incoming⁻¹^(f/2)) • U 1 p).variation)) = _
      rw [hInput, ← mul_assoc, ← ENNReal.ofReal_mul hR.le, hCoeff,
        ENNReal.ofReal_mul (pow_nonneg hA.le _), ENNReal.ofReal_pow hA.le]
      ac_rfl
    have hPriceRaw : (∑' K, mass K) ≤ 8 * ‖z-z'‖ₑ * ENNReal.ofReal R * e 1 p := by
      rw [mul_assoc (8 * ‖z-z'‖ₑ), hPrice]
      refine hRaw.trans ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γu/A^2),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)), ENNReal.ofReal_ofNat, ofReal_norm]
      change X * v * ENNReal.ofReal ((Real.sqrt R)^f * R^k) *
        (ENNReal.ofReal (16*Γu/A^2) * ENNReal.ofReal (A^f)) * (8 * ‖z-z'‖ₑ) ≤ _
      rw [ENNReal.ofReal_pow hA.le]
      exact (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hFactor le_rfl)) le_rfl).trans_eq (by simp only [one_mul]; ac_rfl)
    calc
      _ ≤ ∑' K, F * mass K := ENNReal.tsum_le_tsum fun K =>
        contactDifference_le (K.val.trim dirs (nativePositionSourceDegree_le 1)) κ R a hκ hR ha
          K.val.colors (ν z K) (ν z' K) l
      _ ≤ F * (8 * ‖z-z'‖ₑ * ENNReal.ofReal R * e 1 p) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl hPriceRaw
      _ = _ := by rw [← hUnits]; ac_rfl
  have hW (n : ℕ) (p : I 1) (q : Fin (n+1) → I 0) :
      (∑' K, diff (.inr ⟨n,nativePositionRootedTuple p q,K⟩)) ≤
        13*C*‖z-z'‖ₑ*ENNReal.ofReal (2*θ)^(n+1)*(e 1 p * ∏ k, e 0 (q k)) := by
    let r := n+1
    let t : NativePositionShellTuple I 1 r := nativePositionRootedTuple p q
    let f (k : Fin (r+1)) := labels.degree _ (t k)
    let dirs (k : Fin (r+1)) := labels.directions _ (t k)
    let β (k : Fin (r+1)) := labels.colors _ (t k)
    let src (k : Fin (r+1)) := (nativePositionTupleSector 1 k).val
    let scale (k : Fin (r+1)) := d (nativePositionTupleSector 1 k)
    let keep : Fin 1 ≃ Σ k, Fin (src k) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective 1 r)
    let ν (x : ℂ) (K : NativePositionRetainedSubset f β) :=
      K.coefficient (nativePositionShellGeometryPAtRatio D j x) 0 dirs keep
        (fun k => U _ (t k)) scale 1
    let mass (K : NativePositionRetainedSubset f β) :=
      ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^ordinaryJetOrder (K.directions dirs)) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν z K - ν z' K).variation
    have hRes : a + 4*Real.sqrt Γc ≤ A :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γu Γc))
        (by norm_num : (0 : ℝ) ≤ 4))).trans hReserveC
    have hRaw := hConnected i g j z z' hg hz hz' κ hκ (hcap.trans (min_le_right ..)) β
      (Nat.succ_pos n) 0 dirs (fun k => hDirs _ (t k))
      (fun k => ⟨.inl ⟨0, labels.positive _ (t k)⟩⟩) keep (fun k => U _ (t k))
      scale 1 a A ha.le hRes (fun k => hWin _ (t k))
    change (∑' K, mass K) ≤ _ at hRaw
    have hProd : (∏ k, e (nativePositionTupleSector 1 k) (t k)) = e 1 p * ∏ k, e 0 (q k) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hPrice : ENNReal.ofReal θ^r * ENNReal.ofReal ((5*r+8)*‖z-z'‖) ≤
        13 * ‖z-z'‖ₑ * ENNReal.ofReal (2*θ)^r := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow hθ.le,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*θ),
        ← ENNReal.ofReal_mul (pow_nonneg hθ.le r),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (13 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (13 : ℝ) * ‖z-z'‖)]
      apply ENNReal.ofReal_le_ofReal
      have hN : (r : ℝ) ≤ 2^r := by
        exact_mod_cast (Nat.le_succ r).trans (by simpa using Nat.choose_succ_le_two_pow r 1)
      have hOne : (1 : ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
      rw [mul_pow (2 : ℝ)]
      calc
        _ = (5*r+8) * (‖z-z'‖ * θ^r) := by ring
        _ ≤ (13 * 2^r) * (‖z-z'‖ * θ^r) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have hMass : (∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        diff (.inr ⟨n,t,K⟩)) ≤ F * ∑' K, mass K := by
      calc
        _ ≤ ∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}, F * mass K.val :=
          ENNReal.tsum_le_tsum fun K =>
            contactDifference_le (K.val.trim dirs (nativePositionSourceDegree_le 1)) κ R a hκ hR ha
              K.val.colors (ν z K.val) (ν z' K.val) l
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)
    refine hMass.trans ((mul_le_mul' le_rfl hRaw).trans ?_)
    rw [show R^2 / R^1 = R by rw [pow_one]; field_simp, enorm_one, mul_one]
    change F * (ENNReal.ofReal R * ENNReal.ofReal θ^r *
      ENNReal.ofReal ((5*r+8)*‖z-z'‖) * ∏ k, e (nativePositionTupleSector 1 k) (t k)) ≤ _
    rw [hProd, ← mul_assoc F, ← mul_assoc F, ← mul_assoc F, hUnits, mul_assoc C (ENNReal.ofReal θ^r)]
    exact (mul_le_mul' (mul_le_mul' le_rfl hPrice) le_rfl).trans_eq (by ac_rfl)
  let Q (n : ℕ) (p : I 1) (q : Fin (n+1) → I 0) :=
    ∑' K, diff (.inr ⟨n,nativePositionRootedTuple p q,K⟩)
  have hTotal := (nativeSquareRootedConnected_mass_le_of_tupleRows
    (e 0) (fun _ => 0) (e 1) (fun _ => 0) (ENNReal.ofReal (2*θ)) (13*C*‖z-z'‖ₑ)
    (by simpa only [hE] using hsmall) Q (fun _ _ _ => 0)
    (fun n p q => (hW n p q).trans (calc
      _ ≤ 4 * (13*C*‖z-z'‖ₑ * ENNReal.ofReal (2*θ)^(n+1) * (e 1 p * ∏ k, e 0 (q k))) := by
        simpa only [one_mul] using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 4) le_rfl
      _ = _ := by ac_rfl)) (fun _ _ _ => zero_le)).1
  have hJoin : (∑' n, ∑' t, ∑' K, diff (.inr ⟨n,t,K⟩)) = ∑' n, ∑' p, ∑' q, Q n p q := by
    apply tsum_congr
    intro n
    rw [← (nativePositionRootedTupleEquiv (I := I) 1 (n+1)).tsum_eq
      (fun t => ∑' K, diff (.inr ⟨n,t,K⟩)), ENNReal.tsum_prod']
    rfl
  rw [hJoin]
  change _ ≤ 60*C*‖z-z'‖ₑ*M
  refine le_trans (add_le_add (b := 8*C*‖z-z'‖ₑ*M) (d := 52*C*‖z-z'‖ₑ*M) ?_ ?_) ?_
  · simpa only [ENNReal.tsum_mul_left, hM] using ENNReal.tsum_le_tsum hU
  · refine hTotal.trans ?_
    rw [hM, hE]
    calc
      _ = (13*C*‖z-z'‖ₑ) * (8 * (ENNReal.ofReal (2*θ) * E) * M) := by ac_rfl
      _ ≤ (13*C*‖z-z'‖ₑ) * (8 * (1/2) * M) :=
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hsmall) le_rfl)
      _ = 52*C*‖z-z'‖ₑ*M := by
        have hHalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
          norm_num [ENNReal.ofReal_div_of_pos]
        rw [show (8 : ℝ≥0∞) * (1/2) = 4 by
          rw [← hHalf, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num]
        calc
          _ = (13*4)*C*‖z-z'‖ₑ*M := by ac_rfl
          _ = _ := by norm_num
  · apply le_of_eq
    rw [← add_mul, ← add_mul, ← add_mul]
    norm_num

end TiltedIsing.Impl.Reference.Packet7R1
