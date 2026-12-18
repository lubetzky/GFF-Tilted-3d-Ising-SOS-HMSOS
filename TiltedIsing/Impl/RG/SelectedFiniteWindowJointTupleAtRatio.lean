-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSubsetEngineering
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import all TiltedIsing.Impl.Reference.PositionTorusConnectedBudget
import Mathlib.Tactic

/-! # Pretrim mass of proper contractions at a prescribed incoming ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3

/-- One set of shell constants bounds the whole retained-subset sum for
connected tuples and the proper unary sum. The latter excludes the
uncontracted carry and gains two powers of the degree weight. The
retained source positions enter both sums through the same coefficient.
The incoming ratio is supplied before the period. -/
theorem selectedFiniteWindowJointTuple_engineeringMass_of_inputMass_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := (packet7InitialRadius D / 2) * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ (a A : ℝ), 0 ≤ a →
      let sz {f m : ℕ} (U : VM f m) :=
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂U.variation
      let wt {f : ℕ} (dirs : Fin f → List (Fin 2)) :=
        ENNReal.ofReal ((a*Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
      (∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool),
        0 < r → a + 4*Real.sqrt Γ ≤ A →
        ∀ (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2))
          (keep : Fin m → Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k)) (factor : ℂ),
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) → (∀ k, sz (U k) < ⊤) →
          let ν (K : NativePositionRetainedSubset f β) :=
            K.coefficient (selectedTorusGeometryAtRatio D z j L)
              root dirs keep U (fun _ => 1) factor
          (∀ K, IsFiniteMeasure (ν K).variation) ∧
          (∑' K, wt (K.directions dirs) * sz (ν K)) ≤
            (∏ k, sz (U k)) * (‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
              ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
                R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
              ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k)))) ∧
      (∀ {f m : ℕ} (β : Fin f → Bool × Bool) (hf : Even f) (hpos : 0 < f),
        0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
        ∀ (dirs : Fin f → List (Fin 2)) (U : VM f m),
          (∀ l, (dirs l).length ≤ 2) → sz U < ⊤ →
          let ν (K : NativePositionProperUnarySubset β) :=
            K.val.coefficient (selectedTorusGeometryAtRatio D z j L) 0
              (fun _ => dirs) (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => 1) 1
          (∀ K, IsFiniteMeasure (ν K).variation) ∧
          (∑' K, wt (K.val.directions (fun _ => dirs)) * sz (ν K)) ≤
            (sz U * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))) *
              ENNReal.ofReal ((16*Γ/A^2)*A^f)) := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,hSubset⟩ := selectedFiniteWindowSubset_engineeringMass_of_inputMass_atRatio P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i z κ j L hL D R T hκ hc hz hside a A ha sz wt
  constructor
  · intro r m f src β hr hReserve root dirs keep U factor hDirs hf hFin ν
    let E := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
    have hEach (K : NativePositionRetainedSubset f β) :=
      hSubset i z κ j L hL hκ hc hz hside K root dirs hDirs keep U factor a ha hf hFin
    refine ⟨fun K => (hEach K).1, ?_⟩
    have h := positionSubsetSum_le_of_treeBound (β := β) hr B Γ a A hB.le hΓ ha hReserve
      (fun K => wt (K.directions dirs) * sz (ν K)) ((∏ k, sz (U k)) * E)
      (fun K => (hEach K).2.trans_eq (mul_assoc (∏ k, sz (U k)) E _).symm)
    exact h.trans_eq (mul_assoc _ _ _)
  · intro f m β hf hpos hA hReserve hGram dirs U hDirs hFin ν
    have hEach (K : NativePositionProperUnarySubset β) :=
      hSubset i z κ j L hL hκ hc hz hside K.val 0 (fun _ => dirs) (fun _ => hDirs)
        (fun l => ⟨0,l⟩) (fun _ => U) 1 a ha (fun _ => hpos) (fun _ => hFin)
    refine ⟨fun K => (hEach K).1, ?_⟩
    calc
      _ ≤ ∑' K : NativePositionProperUnarySubset β,
          (sz U * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees
              (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
              ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)) := by
        apply ENNReal.tsum_le_tsum
        intro K
        have h := (hEach K).2
        simp only [Nat.zero_add, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_succ,
          Fin.sum_univ_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
          inv_one, mul_one, enorm_one, one_mul, Nat.mul_zero, pow_zero, div_one, Nat.sub_zero] at h
        exact h.trans_eq (mul_assoc _ _ _).symm
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (planeUnary_reserve hf a A Γ hA ha
          (zero_le_one.trans hΓ) hReserve hGram)

/-- Before Taylor localization or the outgoing field division, the
actual finite-window retained tuple has a product mass bound. An
incoming degree reserve pays for its contracted pairs. -/
theorem selectedFiniteWindowConnectedTuple_pretrimMass_of_inputMass_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → 0 ≤ a → a + 4*Real.sqrt Γ ≤ A →
      ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool), 0 < r →
        ∀ (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2))
          (keep : Fin m ≃ Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k)) (factor : ℂ),
          (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) →
          (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
            ∂(U k).variation) < ⊤) →
          let ν (K : NativePositionRetainedSubset f β) :=
            K.coefficient (selectedTorusGeometryAtRatio D z j L)
              root dirs keep U (fun _ => 1) factor
          nativeJetFamilyMass (fun K : NativePositionRetainedSubset f β => K.degree)
            T κ a R R (fun K => K.directions dirs) ν ≤
              32 * ‖factor‖ₑ * ENNReal.ofReal θ ^ r * ∏ k, nativeJetMass T κ A R R (dirs k) (U k) := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,hJoint⟩ := selectedFiniteWindowJointTuple_engineeringMass_of_inputMass_atRatio P
  have hΓp : 0 < Γ := zero_lt_one.trans_le hΓ
  refine ⟨2*(B/Γ),Γ,κ₀,by positivity,hΓ,hκ₀,?_⟩
  intro i z κ a A j L hL D R T hκ hc ha hReserve hz hs r m f src β hr root dirs keep U factor hd hf hU ν
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 ≤ A := (add_nonneg ha (by positivity)).trans hReserve
  let ht : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let hrt : Fact (0 < R*T) := ⟨mul_pos hR ht.out⟩
  let Win (k : Fin (r+1)) :=
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation
  let Q := ENNReal.ofReal (R^m/R^2)
  let wt (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  let sz (K : NativePositionRetainedSubset f β) :=
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν K).variation
  have hEach (K : NativePositionRetainedSubset f β) :
      nativeJetMass T κ a R R (K.directions dirs) (ν K) = Q * (wt K * sz K) := by
    have hWeight :
        ENNReal.ofReal (a^K.degree * (Real.sqrt R)^K.degree *
          R^(ordinaryJetOrder (K.directions dirs)+m) / R^2) = Q * wt K := by
      unfold Q wt
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R^m/R^2)]
      congr 1
      rw [mul_pow, pow_add]
      ring
    change _ * sz K = Q * (wt K * sz K)
    rw [hWeight, mul_assoc]
  have hSrc : m = ∑ k, src k := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr keep
  have hQ : Q ≤ 8 * ENNReal.ofReal (4/R^2 * R^m) := by
    have hReal : R^m/R^2 ≤ 4/R^2 * R^m := by
      have h := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4)
        (show 0 ≤ R^m/R^2 by positivity)
      convert h using 1 <;> ring
    have h8 : (1 : ℝ≥0∞) ≤ 8 := by norm_num
    calc
      Q ≤ ENNReal.ofReal (4/R^2 * R^m) := ENNReal.ofReal_le_ofReal hReal
      _ = 1 * ENNReal.ofReal (4/R^2 * R^m) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' h8 le_rfl
  let F := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ
  let J := ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let K := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))
  have hBound : (∑' S, wt S * sz S) ≤ (∏ k, Win k) * (F * J * K) :=
    ((hJoint i z κ j L hL hκ hc hz hs a A ha).1 β hr hReserve
      root dirs keep U factor hd hf hU).2
  have hGeom := positionTorusTuple_geometricWeight_le hr f (fun k => ordinaryJetOrder (dirs k))
    src hSrc R A (B/Γ) hR hA (div_nonneg hB.le hΓp.le) (fun _ => 1) factor 1 Win
  simp only [one_pow, Finset.prod_const_one, mul_one, enorm_one, one_mul] at hGeom
  unfold nativeJetFamilyMass
  simp_rw [hEach, ENNReal.tsum_mul_left]
  calc
    _ ≤ Q * ((∏ k, Win k) * (F * J * K)) := mul_le_mul' le_rfl hBound
    _ ≤ (8 * ENNReal.ofReal (4/R^2 * R^m)) * ((∏ k, Win k) * (F * J * K)) :=
      mul_le_mul' hQ le_rfl
    _ = (∏ k, Win k) * (8 * (ENNReal.ofReal (4/R^2 * R^m) * (F * J * K))) := by ac_rfl
    _ ≤ _ := hGeom

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
