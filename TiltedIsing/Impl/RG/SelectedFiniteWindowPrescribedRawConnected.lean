-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedRatioBudget
import TiltedIsing.Impl.Reference.PlanePrescribedVertexTelescope
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import Mathlib.Tactic

/-! # Untrimmed connected rows at the prescribed window ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The untrimmed connected cuts have a geometric engineering price at
the prescribed incoming ratio. This price can be spent on the signed
local read before using the outgoing field divisor. -/
theorem selectedPositionPlaneConnectedTuple_untrimmedMassAtRatio_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ),
        0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation) < ⊤) →
        let ν (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource U inputScale orderFactor
        (∑' K : NativePositionRetainedSubset f β,
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν K).variation) ≤
          14 * ENNReal.ofReal (R^2 / R^m) * ‖orderFactor‖ₑ * ENNReal.ofReal θ^r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
            (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
              ∂((inputScale k ^ (f k / 2)) • U k).variation) := by
  obtain ⟨B, Γg, κg, hB, hΓg, hκg, hGenerated⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass P
  obtain ⟨θd, Γd, κd, hθd, hΓd, hκd, hDifference⟩ :=
    selectedPositionPlaneConnectedTuple_untrimmedRatioDifference_of_inputMass P
  let θg := B / Γg
  have hθg : 0 < θg := div_pos hB (zero_lt_one.trans_le hΓg)
  let θ := 2 * max θg θd
  let Γ := max Γg Γd
  have hθ : 0 < θ := mul_pos (by norm_num) (hθg.trans_le (le_max_left ..))
  refine ⟨θ, Γ, min κg κd, hθ, hΓg.trans (le_max_left ..), lt_min hκg hκd, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r m f src β hr root dirs hDirs hSlots keepSource U
    inputScale orderFactor a A ha hReserve hWin ν
  let z₀ := nativeStepRatio D g j
  let row (z : ℂ) (K : NativePositionRetainedSubset f β) :=
    K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource U inputScale orderFactor
  let cost (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  let mass (V : ∀ K : NativePositionRetainedSubset f β,
      VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    ∑' K, cost K * ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V K).variation
  let X := ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
    R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
    ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂((inputScale k ^ (f k/2)) • U k).variation
  let C := ENNReal.ofReal (R^2 / R^m) * ‖orderFactor‖ₑ
  have hRes (G : ℝ) (hG : G ≤ Γ) : a + 4 * Real.sqrt G ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num))).trans hReserve
  have hGen : mass (row z₀) ≤ C * ENNReal.ofReal (2*θg)^r * X := by
    have hBound := (hGenerated i g j (hg.trans (by norm_num)) κ hκ
      (hcap.trans (min_le_left ..)) β hr root dirs hDirs hSlots keepSource U inputScale
      orderFactor a A ha (hRes Γg (le_max_left ..)) hWin).2
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    have hA : 0 ≤ A := (by positivity : 0 ≤ a + 4 * Real.sqrt Γg).trans (hRes Γg (le_max_left ..))
    have hSources : m = ∑ k, src k := by
      simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
    let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
    let w (k : Fin (r+1)) := ‖inputScale k ^ (f k/2)‖ₑ * Win k
    let E := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)
    let V := R^2 * ∏ k, (Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k) + src k) / R^2
    let Q := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θg^r * A^(∑ k, f k))
    let α := ENNReal.ofReal ((r.factorial : ℝ)⁻¹)
    have hFactor : (∏ k, Win k) *
        ‖orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k/2)‖ₑ =
        ‖orderFactor‖ₑ * α * ∏ k, w k := by
      have hα : ‖(r.factorial : ℂ)⁻¹‖ₑ = α := by
        rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
      have hProd : ‖∏ k, inputScale k ^ (f k/2)‖ₑ =
          ∏ k, ‖inputScale k ^ (f k/2)‖ₑ := by
        simp only [← ofReal_norm, norm_prod]
        exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)
      rw [enorm_mul, enorm_mul, hα, hProd]
      simp only [w, Finset.prod_mul_distrib]
      ac_rfl
    have hScale : E = (R^m)⁻¹ * V := by
      unfold V
      rw [← plane_tuple_engineering_scale f (fun k => ordinaryJetOrder (dirs k)) src R hR hSources]
      simp only [E]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
    have hPrice (k : Fin (r+1)) : w k =
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
          ∂((inputScale k ^ (f k/2)) • U k).variation := by
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm]
    refine hBound.trans ?_
    change (∏ k, Win k) * (‖orderFactor * (r.factorial : ℂ)⁻¹ *
      ∏ k, inputScale k ^ (f k/2)‖ₑ * ENNReal.ofReal E) * Q ≤ _
    rw [← mul_assoc (∏ k, Win k), hFactor, hScale, ENNReal.ofReal_mul (by positivity)]
    calc
      _ = (ENNReal.ofReal (R^m)⁻¹ * ‖orderFactor‖ₑ) *
          (α * ((∏ k, w k) * (ENNReal.ofReal V * Q))) := by ac_rfl
      _ ≤ (ENNReal.ofReal (R^m)⁻¹ * ‖orderFactor‖ₑ) *
          (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θg)^r * X) := by
        apply mul_le_mul' le_rfl
        simp only [X, ← hPrice]
        exact plane_order_geom hr f (fun k => ordinaryJetOrder (dirs k) + src k) R A θg hR hA hθg.le w
      _ = _ := by
        dsimp only [C]
        rw [div_eq_inv_mul (R^2), ENNReal.ofReal_mul (q := R^2) (by positivity)]
        ac_rfl
  have hDiff : mass (row z - row z₀) ≤
      C * ENNReal.ofReal θd^r * ENNReal.ofReal ((5*r+8) * ‖z-z₀‖) * X :=
    hDifference i g j z z₀ hg hz hg κ hκ (hcap.trans (min_le_right ..)) β hr root dirs
      hDirs hSlots keepSource U inputScale orderFactor a A ha (hRes Γd (le_max_right ..)) hWin
  have hOrder : ENNReal.ofReal θd^r * ENNReal.ofReal ((5*r+8)*‖z-z₀‖) ≤
      13 * ENNReal.ofReal θ^r := by
    rw [← ENNReal.ofReal_pow hθd.le, ← ENNReal.ofReal_mul (pow_nonneg hθd.le _),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow hθ.le,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (13 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have hRatio : ‖z-z₀‖ ≤ 1 := (norm_sub_le _ _).trans (by dsimp [z₀]; linarith)
    have hDegree : (r : ℝ) ≤ 2^r := by
      exact_mod_cast (Nat.le_succ r).trans (by simpa using Nat.choose_succ_le_two_pow r 1)
    have hOne : (1 : ℝ) ≤ 2^r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hBase : 2*θd ≤ θ := mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)
    calc
      _ ≤ θd^r * ((13*2^r)*1) := by gcongr <;> linarith
      _ = 13 * (2*θd)^r := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have hSplit : mass (row z) ≤ mass (row z-row z₀) + mass (row z₀) := by
    simp only [mass, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro K
    rw [← mul_add, ← lintegral_add_measure]
    apply mul_le_mul' le_rfl
    apply lintegral_mono' _ le_rfl
    rw [show row z K = (row z K - row z₀ K) + row z₀ K by abel]
    exact VectorMeasure.variation_add_le
  have hBase : 2*θg ≤ θ := mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)
  change mass (row z) ≤ 14 * _ * _ * _ * X
  calc
    _ ≤ mass (row z-row z₀) + mass (row z₀) := hSplit
    _ ≤ C * (13 * ENNReal.ofReal θ^r) * X + C * ENNReal.ofReal θ^r * X := by
      apply add_le_add
      · exact hDiff.trans (by rw [mul_assoc C]; exact mul_le_mul' (mul_le_mul' le_rfl hOrder) le_rfl)
      · exact hGen.trans (mul_le_mul' (mul_le_mul' le_rfl
          (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hBase) _)) le_rfl)
    _ = (13 + 1 : ℝ≥0∞) * C * ENNReal.ofReal θ^r * X := by ring
    _ = _ := by norm_num [C]; ring

/-- At one prescribed incoming ratio, the untrimmed difference charges one
changed signed vertex at a time on the same retained subsets. -/
theorem selectedPositionPlaneConnectedTuple_untrimmedInputDifferenceAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation] [∀ k, IsFiniteMeasure (V k).variation]
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ),
        0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
        (∀ k, Win k (U k) < ⊤) → (∀ k, Win k (V k) < ⊤) →
        let ν Y (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource Y inputScale orderFactor
        let price (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
            Win k ((inputScale k ^ (f k / 2)) • μ)
        (∑' K : NativePositionRetainedSubset f β,
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν U K - ν V K).variation) ≤
          (14 * ENNReal.ofReal (R^2 / R^m) * ‖orderFactor‖ₑ * ENNReal.ofReal θ^r) *
            ∑ t, ∏ k, if k = t then price k (U k - V k)
              else max (price k (U k)) (price k (V k)) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hRaw⟩ :=
    selectedPositionPlaneConnectedTuple_untrimmedMassAtRatio_of_inputMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r m f src β hr root dirs hDirs hSlots keepSource
    U V _ _ inputScale orderFactor a A ha hReserve Win hU hV ν price
  let X (t k : Fin (r+1)) := if k = t then U k - V k else if k < t then U k else V k
  let C := 14 * ENNReal.ofReal (R^2 / R^m) * ‖orderFactor‖ₑ * ENNReal.ofReal θ^r
  let cost (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  have hX (t k : Fin (r+1)) : Win k (X t k) < ⊤ := by
    unfold X
    split
    · refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨hU k, hV k⟩
    · split
      · exact hU k
      · exact hV k
  let paid (K : NativePositionRetainedSubset f β) (t : Fin (r+1)) :=
    cost K * ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν (X t) K).variation
  have hCut (K : NativePositionRetainedSubset f β) :
      cost K * (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν U K - ν V K).variation) ≤
        ∑ t, paid K t := by
    have hSigned : ν U K - ν V K = ∑ t, ν (X t) K :=
      selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum P i g j z hg hz K
        root dirs hDirs hSlots keepSource U V inputScale orderFactor κ hκ hU hV
    simp only [paid, ← Finset.mul_sum, hSigned]
    exact mul_le_mul' le_rfl (referenceUV_weightedVariation_finsetSum_le Finset.univ
      (fun t => ν (X t) K) (fun y => referencePlanar_steinerWeight κ (R • y)))
  have hPaid (t : Fin (r+1)) : (∑' K, paid K t) ≤
      C * ∏ k, if k = t then price k (U k - V k) else max (price k (U k)) (price k (V k)) := by
    refine (hRaw i g j z hg hz κ hκ hcap β hr root dirs hDirs hSlots keepSource
      (X t) inputScale orderFactor a A ha hReserve (hX t)).trans ?_
    change C * (∏ k, price k (X t k)) ≤ _
    apply mul_le_mul' le_rfl
    refine Finset.prod_le_prod fun k _ => ?_
    unfold X
    split
    · exact le_rfl
    · split
      · exact le_max_left ..
      · exact le_max_right ..
  calc
    _ ≤ ∑' K, ∑ t, paid K t := ENNReal.tsum_le_tsum hCut
    _ = ∑ t, ∑' K, paid K t := by
      simp only [← tsum_fintype (L := SummationFilter.unconditional (Fin (r+1)))]
      exact ENNReal.tsum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hPaid t

end TiltedIsing.Impl.Reference.Packet7R1
