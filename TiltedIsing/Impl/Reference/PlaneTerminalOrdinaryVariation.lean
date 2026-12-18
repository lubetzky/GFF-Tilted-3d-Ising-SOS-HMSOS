-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalVertexMass
import all TiltedIsing.Impl.Reference.PlaneMarkedContactLinear
import TiltedIsing.Impl.Reference.PositionPlaneHistoryTelescope
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # Absolute variation of terminal rows at fixed marked input -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a common native covariance and a common marked input, each terminal
difference charges one ordinary vertex. The carry and proper unary rows
agree and the positive-order Wick rows are summed in absolute value. -/
theorem selectedPositionPlaneMarkedContactRow_difference_enorm_tsum_le_of_commonMarked
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (L : NativePositionWordLabels I)
        (U V : NativePositionWords L) (incoming : ℂ) (a A : ℝ),
      0 < a → a + 4*Real.sqrt Γ ≤ A →
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m l).variation) < ⊤) →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V m l).variation) < ⊤) →
      U 1 = V 1 →
      let price (m : Fin 2) (p : I m) :=
        nativePositionPlaneLabelMass (m := m.val) κ A R (L.directions m p)
      let E := ∑' p : I 0, max (price 0 p (U 0 p)) (price 0 p (V 0 p))
      let Δ := ∑' p : I 0, price 0 p (U 0 p - V 0 p)
      let M := ∑' p : I 1, price 1 p (incoming⁻¹^(L.degree 1 p/2) • U 1 p)
      ENNReal.ofReal θ * E ≤ 1/2 →
      ∀ l : NativePositionLocalLabel 1,
      let row Y := nativePositionPlaneMarkedContactRow L
        (nativePositionShellGeometryP D g j) incoming Y l
      (∑' τ, ‖row U τ - row V τ‖ₑ) ≤
        ENNReal.ofReal ((a^2)⁻¹) * (32 * ENNReal.ofReal θ * M * Δ) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionPlaneMarkedTerminalTuple_enorm_sum_le_of_vertexMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I L U V incoming a A ha hReserve hDirs hU hV hMarked price E Δ M hSmall l row
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let e (p : I 0) := max (price 0 p (U 0 p)) (price 0 p (V 0 p))
  let δ (p : I 0) := price 0 p (U 0 p - V 0 p)
  let b (p : I 1) := price 1 p (incoming⁻¹^(L.degree 1 p/2) • U 1 p)
  let diff (τ : NativePositionPlaneMarkedContactIndex L) := ‖row U τ - row V τ‖ₑ
  let T (n : ℕ) (p : I 1) (q : Fin (n+1) → I 0) :=
    ∑' K, diff (.inr ⟨n, nativePositionRootedTuple p q, K⟩)
  have hDiff (n : ℕ) (p : I 1) (q : Fin (n+1) → I 0) :
      T n p q ≤ C * b p * ENNReal.ofReal θ^(n+1) *
        (∑ c : Fin (n+1), ∏ k, if k = c then δ (q k) else e (q k)) := by
    let r := n+1
    let t := nativePositionRootedTuple p q
    let f (k : Fin (r+1)) := L.degree _ (t k)
    let dirs (k : Fin (r+1)) := L.directions _ (t k)
    let β (k : Fin (r+1)) := L.colors _ (t k)
    let src (k : Fin (r+1)) := (nativePositionTupleSector 1 k).val
    let μ (Y : NativePositionWords L) (k : Fin (r+1)) := Y _ (t k)
    let scale (k : Fin (r+1)) : ℂ := if nativePositionTupleSector 1 k = 0 then 1 else incoming⁻¹
    let H (c k : Fin (r+1)) :=
      if k = c then μ U k - μ V k else if k < c then μ U k else μ V k
    let spatial (k : Fin (r+1)) (Y : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂Y.variation
    have hSlots (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin (src k)) :=
      ⟨.inl ⟨0, L.positive _ (t k)⟩⟩
    have hFinite (Y : NativePositionWords L)
        (hY : ∀ m p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y m p).variation) < ⊤)
        (k : Fin (r+1)) : IsFiniteMeasure (μ Y k).variation := by
      letI := hSlots k
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt (hY _ _)
    letI (k : Fin (r+1)) : IsFiniteMeasure (μ U k).variation := hFinite U hU k
    letI (k : Fin (r+1)) : IsFiniteMeasure (μ V k).variation := hFinite V hV k
    have hWin (c k : Fin (r+1)) : spatial k (H c k) < ⊤ := by
      unfold H
      split
      · unfold spatial
        refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
        rw [lintegral_add_measure]
        exact ENNReal.add_lt_top.mpr ⟨hU _ _, hV _ _⟩
      · split
        · exact hU _ _
        · exact hV _ _
    let KType := {K : NativePositionRetainedSubset f β // 0 < K.pairs}
    let coeff (K : KType) (Y : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
      K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource Y scale 1
    let read (K : KType) := nativePositionContactAmplitude
      (K.val.trim dirs (nativePositionSourceDegree_le 1)) nativePositionTrimGeometryP K.val.colors 1
    let term (c : Fin (r+1)) (K : KType) := ‖read K (coeff K (H c)) l‖ₑ
    have hTerm (K : KType) : diff (.inr ⟨n,t,K⟩) ≤ ∑ c, term c K := by
      let contact : VectorMeasure ((Fin K.val.degree ⊕ Fin 1) → ℝ × ℝ) ℂ →+ ℂ :=
        AddMonoidHom.ofMapSub (fun Y => read K Y l) (fun Y Z =>
          (nativePositionMarkedContactAmplitudeP_sub (K.val.trim dirs (nativePositionSourceDegree_le 1))
            K.val.colors Y Z l).symm)
      have hTel := selectedPositionPlaneRetainedSubset_coefficient_sub_eq_sum P i g j hz
        K.val 0 dirs (fun k => hDirs _ (t k)) hSlots nativePositionTupleSource (μ U) (μ V) scale 1
      change coeff K (μ U) - coeff K (μ V) = ∑ c, coeff K (H c) at hTel
      change ‖contact (coeff K (μ U)) - contact (coeff K (μ V))‖ₑ ≤ _
      rw [← map_sub, hTel, map_sum]
      exact enorm_sum_le _ _
    let priceAt (k : Fin (r+1))
        (Y : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
      price _ (t k) (scale k ^ (f k/2) • Y)
    have hPaid (c : Fin (r+1)) :
        (∑' K, term c K) ≤ C * ENNReal.ofReal θ^r * ∏ k, priceAt k (H c k) := by
      have h := hTuple i g j hz κ hκ hcap L (Nat.succ_pos n) t (fun k => hDirs _ (t k))
        (H c) scale a A ha hReserve (hWin c) l
      simpa only [term, coeff, read, C, priceAt, price, nativePositionPlaneLabelMass,
        VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm] using h
    let Eₖ : Fin (r+1) → ℝ≥0∞ := Fin.cons (b p) (fun k => e (q k))
    let Δₖ : Fin (r+1) → ℝ≥0∞ := Fin.cons 0 (fun k => δ (q k))
    have hE (k : Fin (r+1)) :
        max (priceAt k (μ U k)) (priceAt k (μ V k)) = Eₖ k := by
      refine Fin.cases ?_ (fun k => ?_) k
      · have h := congrFun hMarked p
        change max (b p) (price 1 p (incoming⁻¹ ^ (L.degree 1 p/2) • V 1 p)) = b p
        rw [← h]
        exact max_self _
      · change max (price 0 (q k) ((1 : ℂ) ^ (L.degree 0 (q k)/2) • U 0 (q k)))
          (price 0 (q k) ((1 : ℂ) ^ (L.degree 0 (q k)/2) • V 0 (q k))) = e (q k)
        simp only [one_pow, one_smul, e]
    have hΔ (k : Fin (r+1)) : priceAt k (μ U k - μ V k) = Δₖ k := by
      refine Fin.cases ?_ (fun k => ?_) k
      · have h := congrFun hMarked p
        change price 1 p (incoming⁻¹ ^ (L.degree 1 p/2) • (U 1 p - V 1 p)) = 0
        simp [h, price, nativePositionPlaneLabelMass]
      · change price 0 (q k) ((1 : ℂ) ^ (L.degree 0 (q k)/2) • (U 0 (q k) - V 0 (q k))) = δ (q k)
        simp only [one_pow, one_smul, δ]
    have hOne (c k : Fin (r+1)) :
        priceAt k (H c k) ≤ if k = c then Δₖ k else Eₖ k := by
      by_cases hk : k = c
      · simp only [H, hk, ite_true, hΔ]
        exact le_rfl
      · simp only [H, ite_eq_right hk, ← hE]
        split
        · exact le_max_left _ _
        · exact le_max_right _ _
    unfold T
    calc
      _ ≤ ∑' K : KType, ∑ c, term c K := ENNReal.tsum_le_tsum hTerm
      _ = ∑ c, ∑' K, term c K := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ ∑ c, (C * ENNReal.ofReal θ^r) * ∏ k, if k = c then Δₖ k else Eₖ k :=
        Finset.sum_le_sum fun c _ => (hPaid c).trans
          (mul_le_mul' le_rfl (Finset.prod_le_prod (fun k _ => hOne c k)))
      _ = _ := by
        rw [← Finset.mul_sum]
        dsimp only [Eₖ, Δₖ]
        rw [nativeSquareRooted_telescope_split, zero_mul, add_zero]
        dsimp only [r]
        ac_rfl
  have hTotal := (nativeSquareRootedConnected_mass_le_of_tupleRows e δ b (fun _ => 0)
    (ENNReal.ofReal θ) C hSmall (fun _ _ _ => 0) T (fun _ _ _ => zero_le) (fun n p q =>
      (hDiff n p q).trans (by
        simp only [mul_zero, zero_mul, add_zero]
        calc
          _ = 1 * (C * b p) * ENNReal.ofReal θ^(n+1) *
              (∑ c, ∏ k, if k = c then δ (q k) else e (q k)) := by rw [one_mul]
          _ ≤ _ := by gcongr; norm_num))).2
  change (∑' τ, diff τ) ≤ _
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [ENNReal.tsum_sigma']
  have hCarry (p : I 1) : diff (.inl (.inl p)) = 0 := by
    simp [diff, row, nativePositionPlaneMarkedContactRow, congrFun hMarked p]
  have hUnary (p : I 1) (K : NativePositionProperUnarySubset (L.colors 1 p)) :
      diff (.inl (.inr ⟨p,K⟩)) = 0 := by
    simp [diff, row, nativePositionPlaneMarkedContactRow, congrFun hMarked p]
  simp only [hCarry, hUnary, tsum_zero, add_zero, zero_add]
  simpa only [← (nativePositionRootedTupleEquiv (I := I) 1 _).tsum_eq, ENNReal.tsum_prod',
    mul_zero, tsum_zero, add_zero, T, C, M, Δ, b, δ, nativePositionRootedTupleEquiv,
    Equiv.coe_fn_mk] using hTotal

end TiltedIsing.Impl.Reference.Packet7R1
