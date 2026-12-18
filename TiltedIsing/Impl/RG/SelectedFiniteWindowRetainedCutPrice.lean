-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSubsetEngineering
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import all TiltedIsing.Impl.Reference.PositionTorusConnectedBudget

/-! # Period-independent prices for individual signed retained cuts -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.RG.Packet3

/-- The Wick-tree count of this retained subset, with the output degree
and contraction weights at the incoming scale. -/
@[expose] noncomputable def finiteWindowRetainedCutFactor
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (a B Γ : ℝ) : ℝ≥0∞ :=
  (Nat.card (JetKernelOneStepAssignedWickTrees
    (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
    ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r))

/-- The retained-cut price takes incoming bounds on weighted variation.
The engineering scale and factorial are shared by every cut of the tuple.
The tree count depends on the cut and uses no period or cutoff data. -/
@[expose] noncomputable def finiteWindowRetainedCutPrice
    {r m : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (a B Γ R : ℝ) (factor : ℂ) (M : Fin (r+1) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (R^m/R^2) * (∏ k, M k) *
    (‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
        R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
    finiteWindowRetainedCutFactor K a B Γ

/-- A single price for each retained subset works for moving words,
ratios and periods. Its inputs are weighted variation bounds for the
signed incoming words, and its output is the mass before outgoing trim. -/
theorem selectedFiniteWindowRetainedCut_mass_le_of_variationPrice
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
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        ∀ (keep : Fin m → Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k))
          (factor : ℂ) (a : ℝ), 0 ≤ a →
        ∀ M : Fin (r+1) → ℝ≥0∞, (∀ k, 0 < f k) → (∀ k, M k < ⊤) →
        (∀ k, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation) ≤ M k) →
        let ν := K.coefficient (selectedTorusGeometryAtRatio D z j L)
          root dirs keep U (fun _ => 1) factor
        IsFiniteMeasure ν.variation ∧ nativeJetMass T κ a R R (K.directions dirs) ν ≤
          finiteWindowRetainedCutPrice (m := m) K dirs a B Γ R factor M := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := selectedFiniteWindowSubset_engineeringMass_of_inputMass_atRatio P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i z κ j L hL D R T hκ hc hz hside r m f src β K root dirs hd keep U factor a ha M hf hM hU ν
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hR : 0 < R := by dsimp only [R]; positivity
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  obtain ⟨hν,hMass⟩ := H i z κ j L hL hκ hc hz hside K root dirs hd keep U factor a ha hf
    (fun k => (hU k).trans_lt (hM k))
  refine ⟨hν,?_⟩
  let Q := ENNReal.ofReal (R^m/R^2)
  let E := ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  have hEngineering :
      ENNReal.ofReal (a^K.degree * (Real.sqrt R)^K.degree *
        R^(ordinaryJetOrder (K.directions dirs)+m) / R^2) = Q * E := by
    unfold Q E
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R^m/R^2)]
    congr 1
    rw [mul_pow, pow_add]
    ring
  change (_ * (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂ν.variation)) ≤ _
  rw [hEngineering, mul_assoc]
  let J := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
    ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let C := finiteWindowRetainedCutFactor K a B Γ
  change E * (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂ν.variation) ≤
    (∏ k, ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation) * (J * C)
    at hMass
  change _ ≤ Q * (∏ k, M k) * J * C
  exact ((mul_le_mul' le_rfl hMass).trans
    (mul_le_mul' le_rfl (mul_le_mul' (Finset.prod_le_prod fun k _ => hU k) le_rfl))).trans_eq
    (by rw [← mul_assoc (∏ k, M k), ← mul_assoc, ← mul_assoc])

/-- The connected cut prices sum to the geometric tuple price at the
reserved input degree weight. The scalar on a cut retains its own
Wick-tree count throughout this summation. -/
theorem finiteWindowRetainedCutPrice_tsum_le_of_connected
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
    (hr : 0 < r) (hSources : m = ∑ k, src k)
    (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (a A B Γ R : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hR : 0 < R)
    (hReserve : a + 4*Real.sqrt Γ ≤ A)
    (factor : ℂ) (M : Fin (r+1) → ℝ≥0∞) :
    (∑' K : NativePositionRetainedSubset f β, finiteWindowRetainedCutPrice (m := m) K dirs a B Γ R factor M) ≤
      32 * ‖factor‖ₑ * ENNReal.ofReal (2*(B/Γ))^r *
        ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
          R^(ordinaryJetOrder (dirs k)+src k) / R^2) * M k := by
  let Q := ENNReal.ofReal (R^m/R^2)
  let F := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ
  let J := ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let G := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))
  have hTrees :
      (∑' K : NativePositionRetainedSubset f β, finiteWindowRetainedCutFactor K a B Γ) ≤ G :=
    positionSubsetSum_le_of_treeBound hr B Γ a A hB hΓ ha hReserve
      (fun K => finiteWindowRetainedCutFactor K a B Γ) 1 (by simp [finiteWindowRetainedCutFactor])
    |>.trans_eq (one_mul _)
  have hQ : Q ≤ 8 * ENNReal.ofReal (4/R^2 * R^m) := by
    calc
      Q ≤ ENNReal.ofReal (4/R^2 * R^m) :=
        ENNReal.ofReal_le_ofReal (by
          change R^m/R^2 ≤ 4/R^2 * R^m
          have h := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4)
            (show 0 ≤ R^m/R^2 by positivity)
          convert h using 1 <;> ring)
      _ = 1 * ENNReal.ofReal (4/R^2 * R^m) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by norm_num) le_rfl
  have hA : 0 ≤ A := (add_nonneg ha (by positivity)).trans hReserve
  have hGeom := positionTorusTuple_geometricWeight_le hr f (fun k => ordinaryJetOrder (dirs k))
    src hSources R A (B/Γ) hR hA (div_nonneg hB (zero_le_one.trans hΓ)) (fun _ => 1) factor 1 M
  simp only [one_pow, Finset.prod_const_one, mul_one, enorm_one, one_mul] at hGeom
  change (∑' K : NativePositionRetainedSubset f β,
    Q * (∏ k, M k) * (F * J) * finiteWindowRetainedCutFactor K a B Γ) ≤ _
  rw [ENNReal.tsum_mul_left]
  calc
    _ ≤ (8 * ENNReal.ofReal (4/R^2 * R^m)) * (∏ k, M k) * (F * J) * G :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' hQ le_rfl) le_rfl) hTrees
    _ = (∏ k, M k) * (8 * (ENNReal.ofReal (4/R^2 * R^m) * (F * J * G))) := by ac_rfl
    _ ≤ _ := hGeom

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
