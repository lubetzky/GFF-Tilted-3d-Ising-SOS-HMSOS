-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactSummability
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # Absolute mass of terminal carry, unary, and connected coefficients -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At the native covariance the absolute terminal contact mass is linear in
the marked input mass converted by the prescribed incoming divisor. -/
theorem selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_activity_atDivisor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (incoming : ℂ) (a A : ℝ), 0 < a → 0 < A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
        (∀ m l k, (labels.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        let d := incoming⁻¹
        let E := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0)
        let M := nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
          (fun l => d^(labels.degree 1 l/2) • U 1 l)
        ENNReal.ofReal θ * E ≤ 1/2 →
        ∀ l : NativePositionLocalLabel 1,
        (∑' τ, ‖nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryP D g j) incoming U l τ‖ₑ) ≤
          3 * ENNReal.ofReal ((a^2)⁻¹) * M := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionPlaneProperUnary_engineeringMass_of_inputMass P
  obtain ⟨B, Γc, κc, hB, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass P
  let θ := B/Γc
  let Γ := max Γu Γc
  have hθ : 0 < θ := div_pos hB (by linarith)
  refine ⟨θ, Γ, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j D R hz κ hκ hκcap I labels U incoming a A ha hA hReserve hGram hReserveC hDirs hWin
    d E M hsmall l
  have hR : 0 < R := by dsimp [R]; positivity
  let row := nativePositionPlaneMarkedContactRow labels
    (nativePositionShellGeometryP D g j) incoming U l
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let e (m : Fin 2) (p : I m) :=
    ENNReal.ofReal (A^(labels.degree m p) * (Real.sqrt R)^(labels.degree m p) *
      R^(ordinaryJetOrder (labels.directions m p) + m.val) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
      ∂(((if m = 0 then 1 else d)^(labels.degree m p/2)) • U m p).variation
  have hE' : (∑' p, e 0 p) = E := by simp [e, E, nativeJetPlaneFamilyMass]
  have hM' : (∑' p, e 1 p) = M := by simp [e, M, nativeJetPlaneFamilyMass]
  change (∑' τ, ‖row τ‖ₑ) ≤ 3 * C * M
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [ENNReal.tsum_sigma']
  have hThree : C*M + C*M + C*M = 3*C*M := by
    rw [← add_mul, ← add_mul]
    ring
  rw [← hThree]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hCarry (p : I 1) : ‖row (.inl (.inl p))‖ₑ ≤ C * e 1 p := by
      refine (nativePositionMarkedContactAmplitudeP_enorm_le_of_mass (nativePositionCarryTrim labels p)
        κ R a hκ hR ha (labels.colors 1 p) (d^(labels.degree 1 p/2) • U 1 p) l).trans ?_
      simp only [C, e, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      apply mul_le_mul' le_rfl
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have haa : a ≤ A := by linarith
      simpa using (show a^labels.degree 1 p * (Real.sqrt R)^labels.degree 1 p *
        R^(ordinaryJetOrder (labels.directions 1 p) + 1) / R^2 ≤
        A^labels.degree 1 p * (Real.sqrt R)^labels.degree 1 p *
        R^(ordinaryJetOrder (labels.directions 1 p) + 1) / R^2 by gcongr)
    simpa only [ENNReal.tsum_mul_left, hM'] using ENNReal.tsum_le_tsum hCarry
  · let F := C * ENNReal.ofReal (16*Γu/A^2)
    have hU (p : I 1) : (∑' K, ‖row (.inl (.inr ⟨p,K⟩))‖ₑ) ≤ F * e 1 p := by
      let dirs : Fin 1 → Fin (labels.degree 1 p) → List (Fin 2) := fun _ => labels.directions 1 p
      let ν (K : NativePositionProperUnarySubset (labels.colors 1 p)) :=
        K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          (fun k => ⟨0,k⟩) (fun _ => U 1 p) (fun _ => d) 1
      let mass (K : NativePositionProperUnarySubset (labels.colors 1 p)) :=
        ENNReal.ofReal ((a * Real.sqrt R)^K.val.degree *
          R^(ordinaryJetOrder (K.val.directions dirs))) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν K).variation
      have hUraw := (hUnary i g j hz κ hκ (hκcap.trans (min_le_left ..)) (labels.even 1 p)
        (labels.positive 1 p) (labels.colors 1 p) (labels.directions 1 p) (hDirs 1 p)
        (U 1 p) d a A ha.le hA hReserve ((le_max_left ..).trans hGram) (hWin 1 p)).2
      have hTerm (K : NativePositionProperUnarySubset (labels.colors 1 p)) :
          ‖row (.inl (.inr ⟨p,K⟩))‖ₑ ≤ (C * ENNReal.ofReal R⁻¹) * mass K := by
        refine (nativePositionMarkedContactAmplitudeP_enorm_le_of_mass
          (K.val.trim dirs (nativePositionSourceDegree_le 1)) κ R a hκ hR ha K.val.colors (ν K) l).trans_eq ?_
        unfold mass
        rw [mul_assoc C, ← mul_assoc (ENNReal.ofReal R⁻¹), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [mul_pow, pow_succ]
        field_simp
      refine (ENNReal.tsum_le_tsum hTerm).trans ?_
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul' le_rfl hUraw).trans_eq ?_
      let X := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 1 p).variation
      let h := labels.degree 1 p
      let k := ordinaryJetOrder (labels.directions 1 p)
      let u := ENNReal.ofReal (16*Γu/A^2)
      have hu : 0 ≤ 16*Γu/A^2 := by positivity
      have he : e 1 p = ENNReal.ofReal (A^h * (Real.sqrt R)^h * R^(k+1) / R^2) *
          (‖d^(h/2)‖ₑ * X) := by
        simp [e, h, k, X, VectorMeasure.variation_smul, lintegral_smul_measure,
          ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm]
      rw [he]
      change C * ENNReal.ofReal R⁻¹ * (X * ‖d^(h/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^h * R^k) *
        ENNReal.ofReal ((16*Γu/A^2)*A^h)) =
        C * u * (ENNReal.ofReal (A^h * (Real.sqrt R)^h * R^(k+1) / R^2) *
          (‖d^(h/2)‖ₑ * X))
      rw [show A^h * (Real.sqrt R)^h * R^(k+1) / R^2 =
          R⁻¹ * ((Real.sqrt R)^h * R^k) * A^h by rw [pow_succ]; field_simp]
      rw [ENNReal.ofReal_mul hu,
        ENNReal.ofReal_mul (show 0 ≤ R⁻¹ * ((Real.sqrt R)^h * R^k) by positivity),
        ENNReal.ofReal_mul (show 0 ≤ R⁻¹ by positivity)]
      change _ = C * ENNReal.ofReal (16*Γu/A^2) * _
      ac_rfl
    refine (ENNReal.tsum_le_tsum hU).trans ?_
    rw [ENNReal.tsum_mul_left, hM']
    have hFactor : ENNReal.ofReal (16*Γu/A^2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (by positivity)).2
      have hg := (le_max_left Γu Γc).trans hGram
      nlinarith
    exact mul_le_mul' (mul_le_of_le_one_right' hFactor) le_rfl
  · let F := C * ENNReal.ofReal R⁻¹
    let Mrow (n : ℕ) (p : I 1) (q : Fin (n+1) → I 0) :=
      ∑' K, ‖row (.inr ⟨n, nativePositionRootedTuple p q, K⟩)‖ₑ
    have hRow (n : ℕ) (p : I 1) (q : Fin (n+1) → I 0) :
        Mrow n p q ≤ F * ENNReal.ofReal (R/4) * ENNReal.ofReal θ^(n+1) *
          (e 1 p * ∏ k, e 0 (q k)) := by
      let r := n+1
      let t : NativePositionShellTuple I 1 r := nativePositionRootedTuple p q
      let f (k : Fin (r+1)) := labels.degree _ (t k)
      let dirs (k : Fin (r+1)) := labels.directions _ (t k)
      let β (k : Fin (r+1)) := labels.colors _ (t k)
      let Wn (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U _ (t k)).variation
      let scale (k : Fin (r+1)) : ℂ := if nativePositionTupleSector 1 k = 0 then 1 else d
      let ν (K : NativePositionRetainedSubset f β) :=
        K.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource
          (fun k => U _ (t k)) scale 1
      let mass (K : NativePositionRetainedSubset f β) :=
        ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^ordinaryJetOrder (K.directions dirs)) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν K).variation
      have hRes : a + 4*Real.sqrt Γc ≤ A :=
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γu Γc))
          (by norm_num : (0 : ℝ) ≤ 4))).trans hReserveC
      have hRaw := (hConnected i g j hz κ hκ (hκcap.trans (min_le_right ..)) β (Nat.succ_pos n)
        0 dirs (fun k => hDirs _ (t k)) (fun k => ⟨.inl ⟨0, labels.positive _ (t k)⟩⟩)
        nativePositionTupleSource (fun k => U _ (t k)) scale 1 a A ha.le hRes
        (fun k => hWin _ (t k))).2
      have hTerm (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) :
          ‖row (.inr ⟨n,t,K⟩)‖ₑ ≤ F * mass K.val := by
        refine (nativePositionMarkedContactAmplitudeP_enorm_le_of_mass
          (K.val.trim dirs (nativePositionSourceDegree_le 1)) κ R a hκ hR ha K.val.colors (ν K.val) l).trans_eq ?_
        unfold F mass
        rw [mul_assoc C, ← mul_assoc (ENNReal.ofReal R⁻¹), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [mul_pow, pow_succ]
        field_simp
      have hMass : (∑' K, ‖row (.inr ⟨n,t,K⟩)‖ₑ) ≤ F * ∑' K, mass K := by
        refine (ENNReal.tsum_le_tsum hTerm).trans ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)
      have hPrice :
          (∏ k, Wn k) * (‖(1 : ℂ) * (r.factorial : ℂ)⁻¹ *
            ∏ k, scale k^(f k/2)‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
              R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
            ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k)) ≤
          ENNReal.ofReal (R/4) * ENNReal.ofReal θ^r * (e 1 p * ∏ k, e 0 (q k)) := by
        have hProd : (∏ k, e (nativePositionTupleSector 1 k) (t k)) = e 1 p * ∏ k, e 0 (q k) := by
          rw [Fin.prod_univ_succ]
          rfl
        rw [← hProd]
        have hEprice (k : Fin (r+1)) :
            e (nativePositionTupleSector 1 k) (t k) =
              ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
                R^(ordinaryJetOrder (dirs k) + (nativePositionTupleSector 1 k).val) / R^2) *
              (‖scale k^(f k/2)‖ₑ * Wn k) := by
          dsimp only [e, f, dirs, scale, Wn]
          rw [VectorMeasure.variation_smul, lintegral_smul_measure,
            ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm]
        let P (k : Fin (r+1)) := A^(f k) * (Real.sqrt R)^(f k) *
          R^(ordinaryJetOrder (dirs k) + (nativePositionTupleSector 1 k).val) / R^2
        let Y := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)
        let Q := ((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k)
        have hSlots : ∑ k : Fin (r+1), (nativePositionTupleSector 1 k).val = 1 := by
          rw [Fin.sum_univ_succ]
          simp [nativePositionTupleSector]
        have hEng : R * (∏ k, P k) = A^(∑ k, f k) * Y := by
          simp only [P, Y, Finset.prod_div_distrib, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.sum_add_distrib, hSlots, Finset.sum_const_zero, Nat.add_zero,
            pow_succ R, ← pow_mul, Nat.mul_succ]
          field_simp <;> ring
        have hFac : ((r.factorial : ℕ) : ℝ)⁻¹ * (((r-1).factorial : ℝ) / 4^(r+1)) ≤ 1/4 := by
          have h₁ : ((r-1).factorial : ℝ) ≤ r.factorial := by
            exact_mod_cast Nat.factorial_le (Nat.sub_le r 1)
          have h₂ : (4 : ℝ) ≤ 4^(r+1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_le_succ (Nat.zero_le r))
          rw [mul_comm, ← div_eq_mul_inv]
          refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂)
            (by positivity)).trans ?_
          rw [div_div, div_le_iff₀ (by positivity)]
          linarith
        have hPriceReal : (r.factorial : ℝ)⁻¹ * Y * Q ≤ (R/4) * θ^r * ∏ k, P k := by
          calc
            _ = ((r.factorial : ℝ)⁻¹ * (((r-1).factorial : ℝ) / 4^(r+1))) *
                θ^r * (A^(∑ k, f k) * Y) := by dsimp [Q]; ring
            _ ≤ (1/4) * θ^r * (A^(∑ k, f k) * Y) := by
              have hY : 0 ≤ Y := by dsimp [Y]; positivity
              gcongr
            _ = _ := by rw [← hEng]; ring
        have hP (k : Fin (r+1)) : 0 ≤ P k := by dsimp [P]; positivity
        have hY : 0 ≤ Y := by dsimp [Y]; positivity
        have hQ : 0 ≤ Q := by dsimp [Q]; positivity
        have hFactor :
            ‖(1 : ℂ) * (r.factorial : ℂ)⁻¹ * ∏ k, scale k^(f k/2)‖ₑ =
              ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * ∏ k, ‖scale k^(f k/2)‖ₑ := by
          simp only [← ofReal_norm, one_mul, norm_mul, norm_inv, norm_prod, Complex.norm_natCast]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg]
          exact fun _ _ => norm_nonneg _
        change (∏ k, Wn k) * (‖_‖ₑ * ENNReal.ofReal Y) * ENNReal.ofReal Q ≤ _
        rw [hFactor]
        simp only [hEprice, ← ENNReal.ofReal_pow hθ.le]
        change _ ≤ ENNReal.ofReal (R/4) * ENNReal.ofReal (θ^r) *
          ∏ k, ENNReal.ofReal (P k) * (‖scale k^(f k/2)‖ₑ * Wn k)
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          ← ENNReal.ofReal_prod_of_nonneg (fun k _ => hP k)]
        calc
          _ = ENNReal.ofReal ((r.factorial : ℝ)⁻¹ * Y * Q) *
              ((∏ k, ‖scale k^(f k/2)‖ₑ) * ∏ k, Wn k) := by
            rw [ENNReal.ofReal_mul (show 0 ≤ (r.factorial : ℝ)⁻¹ * Y by positivity),
              ENNReal.ofReal_mul (show 0 ≤ (r.factorial : ℝ)⁻¹ by positivity)]
            ac_rfl
          _ ≤ ENNReal.ofReal ((R/4) * θ^r * ∏ k, P k) *
              ((∏ k, ‖scale k^(f k/2)‖ₑ) * ∏ k, Wn k) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hPriceReal) le_rfl
          _ = _ := by
            rw [ENNReal.ofReal_mul (show 0 ≤ (R/4) * θ^r by positivity),
              ENNReal.ofReal_mul (show 0 ≤ R/4 by positivity)]
            ac_rfl
      exact hMass.trans ((mul_le_mul' le_rfl (hRaw.trans hPrice)).trans_eq (by ac_rfl))
    have hTotal := (nativeSquareRootedConnected_mass_le_of_tupleRows
      (e 0) (fun _ => 0) (e 1) (fun _ => 0) (ENNReal.ofReal θ) (F * ENNReal.ofReal (R/4))
      (by simpa only [hE'] using hsmall) Mrow (fun _ _ _ => 0)
      (fun n p q => (hRow n p q).trans (calc
        _ ≤ 4 * (F * ENNReal.ofReal (R/4) * ENNReal.ofReal θ^(n+1) *
          (e 1 p * ∏ k, e 0 (q k))) := by
          simpa only [one_mul] using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 4) le_rfl
        _ = _ := by ac_rfl)) (fun _ _ _ => zero_le)).1
    calc
      _ = ∑' n, ∑' p, ∑' q, Mrow n p q := by
        apply tsum_congr
        intro n
        rw [← (nativePositionRootedTupleEquiv (I := I) 1 (n+1)).tsum_eq
          (fun t => ∑' K, ‖row (.inr ⟨n,t,K⟩)‖ₑ), ENNReal.tsum_prod']
        rfl
      _ ≤ F * ENNReal.ofReal (R/4) * (8 * ENNReal.ofReal θ * M * E) := by
        simpa only [hM', hE'] using hTotal
      _ = C * (ENNReal.ofReal (1/4 : ℝ) * 8) * (ENNReal.ofReal θ * E) * M := by
        have hRR : ENNReal.ofReal R⁻¹ * ENNReal.ofReal (R/4) = ENNReal.ofReal (1/4 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        unfold F
        rw [mul_assoc C, hRR]
        ac_rfl
      _ ≤ C * M := by
        calc
          _ ≤ C * (ENNReal.ofReal (1/4 : ℝ) * 8) * (1/2) * M :=
            mul_le_mul' (mul_le_mul' le_rfl hsmall) le_rfl
          _ = C * M := by
            rw [mul_assoc C, mul_assoc C]
            congr 1
            have hNum :
                ENNReal.ofReal (1/4 : ℝ) * 8 * (1/2) = (1 : ℝ≥0∞) := by
              have hHalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
                norm_num [ENNReal.ofReal_div_of_pos]
              rw [← hHalf, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
              norm_num
            rw [hNum, one_mul]

/-- The absolute mass of the terminal contact is linear in the converted
marked input mass on the small ordinary activity disc. -/
theorem selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a A : ℝ), 0 < a → 0 < A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
        (∀ m l k, (labels.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        let d := (nativeDivisor D g j)⁻¹
        let E := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0)
        let M := nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
          (fun l => d^(labels.degree 1 l/2) • U 1 l)
        ENNReal.ofReal θ * E ≤ 1/2 →
        ∀ l : NativePositionLocalLabel 1,
        (∑' τ, ‖nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryP D g j) (nativeDivisor D g j) U l τ‖ₑ) ≤
          3 * ENNReal.ofReal ((a^2)⁻¹) * M := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hBound⟩ :=
    selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_activity_atDivisor P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels U
  exact hBound i g j hz κ hκ hcap labels U (nativeDivisor D g j)

end TiltedIsing.Impl.Reference.Packet7R1
