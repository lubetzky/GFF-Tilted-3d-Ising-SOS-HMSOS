-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnBareContact
public import TiltedIsing.Impl.Reference.PositionConnectedContactSeries
public import TiltedIsing.Impl.Reference.PositionTorusTupleMass
import TiltedIsing.Impl.Reference.PositionConnectedContactScale
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # Scale-independent connected contact budget for marked tuples -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A connected one-source tuple pays the inverse square degree weight
at a bare contact. The one-source engineering factor cancels the shell
radius in the pretrim contact estimate. -/
theorem selectedPositionTorusMarkedTupleContact_enorm_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) → (∀ i, Even (f i)) →
      ∀ (keep : Fin 1 ≃ Σ i, Fin (src i))
        (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
        [∀ i, IsFiniteMeasure (U i).variation]
        (d : Fin (r+1) → ℂ) (b₀ : ℂ) (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      ∀ l : NativePositionLocalLabel 1,
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let row (K : NativePositionRetainedSubset f β) :=
        K.coefficient (nativePositionShellGeometryT D g j L) root dirs keep U d b₀
      (∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        ‖nativePositionContactAmplitude (K.val.trim dirs (by decide : 1 ≤ 1))
          (nativePositionTrimGeometryT (T L) R hR) K.val.colors 1 (row K.val) l‖ₑ) ≤
        ENNReal.ofReal ((a^2)⁻¹) * ‖b₀‖ₑ * ENNReal.ofReal θ^r *
          ∏ k, nativeJetMass (T L) κ A R R (dirs k) (d k ^ (f k/2) • U k) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hBudget⟩ :=
    selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap r f src β hr root dirs hDirs hEven keep U _
    d b₀ a A ha hReserve l hR row
  let Win (k : Fin (r+1)) :=
    ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U k).variation
  let Wout (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^ordinaryJetOrder (K.directions dirs)) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(row K).variation
  let C := (‖b₀ * (r.factorial : ℂ)⁻¹ * ∏ k, d k ^ (f k/2)‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
      ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k))
  have hbudget : (∑' K, Wout K) ≤ (∏ k, Win k) * C :=
    ((hBudget i g j hz hL κ hκ.le hcap β hr root dirs hDirs hEven keep d b₀ a A
      ha.le hReserve).1 U).2
  have hsrc : 1 = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keep
  have hA : 0 ≤ A := (by positivity : 0 ≤ a + 4*Real.sqrt Γ).trans hReserve
  have hScale := nativePositionConnectedContact_engineeringScale_le hr f
    (fun i => ordinaryJetOrder (dirs i)) src hsrc R A θ hR hA hθ.le d b₀ Win
  have hmass (K : NativePositionRetainedSubset f β) :
      nativeJetMass (T L) κ a R R (K.directions dirs) (row K) = ENNReal.ofReal R⁻¹ * Wout K := by
    have hweight :
        a^K.degree * (Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)+1) / R^2 =
          R⁻¹ * ((a * Real.sqrt R)^K.degree * R^ordinaryJetOrder (K.directions dirs)) := by
      rw [pow_add, pow_one, mul_pow]
      field_simp
    dsimp only [Wout]
    rw [nativeJetMass, ← mul_assoc (ENNReal.ofReal R⁻¹),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ R⁻¹), hweight] <;> rfl
  calc
    _ ≤ ∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        ENNReal.ofReal ((a^2)⁻¹) * (ENNReal.ofReal R⁻¹ * Wout K.val) := by
      apply ENNReal.tsum_le_tsum
      intro K
      rw [← hmass]
      exact nativePositionMarkedContactAmplitudeT_enorm_le_of_mass
        (K.val.trim dirs (by decide : 1 ≤ 1)) (T L) κ R a hR hκ ha K.val.colors (row K.val) l
    _ ≤ ENNReal.ofReal ((a^2)⁻¹) * (ENNReal.ofReal R⁻¹ * ((∏ k, Win k) * C)) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
        ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective Wout).trans hbudget))
    _ ≤ ENNReal.ofReal ((a^2)⁻¹) * (ENNReal.ofReal R⁻¹ *
        (‖b₀‖ₑ * ENNReal.ofReal (R^2/R^1) * ENNReal.ofReal (2*θ)^r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k)+src k) / R^2) *
              (‖d k ^ (f k/2)‖ₑ * Win k))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hScale)
    _ = _ := by
      have hcancel : ENNReal.ofReal R⁻¹ * ENNReal.ofReal (R^2/R^1) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        field_simp
      let E := ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
        R^(ordinaryJetOrder (dirs k)+src k) / R^2) * (‖d k ^ (f k/2)‖ₑ * Win k)
      calc
        _ = ENNReal.ofReal ((a^2)⁻¹) * ‖b₀‖ₑ * ENNReal.ofReal (2*θ)^r *
            (ENNReal.ofReal R⁻¹ * ENNReal.ofReal (R^2/R^1)) * E := by dsimp only [E]; ac_rfl
        _ = _ := by
          rw [hcancel, mul_one]
          simp only [E, nativeJetMass, Win, VectorMeasure.variation_smul, lintegral_smul_measure,
            ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm] <;> rfl

/-- Sum the absolute connected bare-contact rows with the ordinary
activity at each unmarked vertex and the marked mass at the root. -/
theorem selectedPositionTorusMarkedConnectedContact_enorm_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels), (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      (∀ m l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U m l).variation) < ⊤) →
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let e (m : Fin 2) (l : I m) :=
        nativeJetMass (T L) κ A R R (labels.directions m l)
          (d m ^ (labels.degree m l/2) • U m l)
      ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
      ∀ l : NativePositionLocalLabel 1,
      (∑' n : ℕ, ∑' h : I 1, ∑' p : Fin (n+1) → I 0, ∑' K,
        ‖nativePositionConnectedContactRowT labels D g j L l U (nativePositionRootedTuple h p) K‖ₑ) ≤
        ENNReal.ofReal ((a^2)⁻¹) * (8 * ENNReal.ofReal θ * (∑' h, e 1 h) * ∑' l, e 0 l) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionTorusMarkedTupleContact_enorm_le_of_inputMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL hT hRT hHalf κ hκ hcap I labels U hDirs a A ha hReserve hWin d e hSmall l
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let M (n : ℕ) (h : I 1) (p : Fin (n+1) → I 0) :=
    ∑' K, ‖nativePositionConnectedContactRowT labels D g j L l U (nativePositionRootedTuple h p) K‖ₑ
  have hMass (n : ℕ) (h : I 1) (p : Fin (n+1) → I 0) :
      M n h p ≤ 4 * (C * e 1 h) * ENNReal.ofReal θ^(n+1) * ∏ k, e 0 (p k) := by
    let r := n+1
    let q : NativePositionShellTuple I 1 r := nativePositionRootedTuple h p
    let f (k : Fin (r+1)) := labels.degree _ (q k)
    let β (k : Fin (r+1)) := labels.colors _ (q k)
    let dirs (k : Fin (r+1)) := labels.directions _ (q k)
    let src (k : Fin (r+1)) := (nativePositionTupleSector (1 : Fin 2) k).val
    let keep : Fin 1 ≃ Σ k, Fin (src k) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective (1 : Fin 2) r)
    have hFinite (k : Fin (r+1)) : IsFiniteMeasure (U _ (q k)).variation := by
      constructor
      rw [← lintegral_one]
      haveI : Nonempty (Fin (f k) ⊕ Fin (src k)) := ⟨.inl ⟨0, labels.positive _ (q k)⟩⟩
      have hk := hWin (nativePositionTupleSector (1 : Fin 2) k) (q k)
      exact (lintegral_mono (fun x : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ =>
        referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le (R • x))).trans_lt hk
    have hTupleBound := @hTuple i g j hz L hL hT hRT hHalf κ hκ hcap r f src β (Nat.succ_pos n) 0 dirs
      (fun k b => hDirs _ _ b) (fun k => labels.even _ (q k)) keep (fun k => U _ (q k)) hFinite
      (fun k => d (nativePositionTupleSector (1 : Fin 2) k)) 1 a A ha hReserve l
    change M n h p ≤ C * ‖(1 : ℂ)‖ₑ * ENNReal.ofReal θ^r *
      ∏ k, e (nativePositionTupleSector (1 : Fin 2) k) (q k) at hTupleBound
    rw [enorm_one, mul_one, Fin.prod_univ_succ] at hTupleBound
    change M n h p ≤ C * ENNReal.ofReal θ^r * (e 1 h * ∏ k, e 0 (p k)) at hTupleBound
    refine hTupleBound.trans ?_
    calc
      _ = 1 * (C * e 1 h) * ENNReal.ofReal θ^(n+1) * ∏ k, e 0 (p k) := by
        dsimp only [r]
        rw [one_mul]
        ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (by norm_num) le_rfl) le_rfl) le_rfl
  exact (nativeSquareRootedConnected_mass_le_of_tupleRows (e 0) (fun _ => 0)
    (e 1) (fun _ => 0) (ENNReal.ofReal θ) C hSmall M (fun _ _ _ => 0) hMass
      (fun _ _ _ => zero_le)).1

end TiltedIsing.Impl.Reference.Packet7R1
