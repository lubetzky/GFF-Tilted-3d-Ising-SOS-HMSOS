-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedTrimSeries
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedConnectedCutBudget
public import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import TiltedIsing.Impl.Reference.LabelledContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactDivision
import TiltedIsing.Impl.RG.SelectedFiniteWindowJointTrimMass

/-! # Engineering mass of the full one-mark Taylor batch -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem restoredAtom_mass_le_at_effectiveWeight
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ R : ℝ) (hκ : 0 < κ) (hR : 0 < R)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    [Fact (0 < (R/2) * (packet7InitialRadius w.D / 2 * w.L))]
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs) (U : VM f 1) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let ζ := 1 + zAt w g (j+1)
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let row := finiteWindowOneMarkTrimBranch trim (nativePositionTrimGeometryT T R hR) ζ U (.inr ())
    nativeJetMass T κ ρ (R/2) (R/2) row.1 row.2 ≤ 2 * nativeJetMass T κ a R R dirs U := by
  intro T ζ a row
  have hOld := finiteWindowOneMarkTrim_restoredAtom_mass_le w g j κ ρ R hκ hR trim U
  cases trim with
  | keep h =>
    change nativeJetMass T κ ρ (R/2) (R/2) (fun _ => []) (VectorMeasure.dirac 0
      (ζ⁻¹ ^ (f/2) * 0)) ≤ _
    rw [nativeJetMass_dirac_contact ⟨.inr 0⟩, mul_zero, enorm_zero, mul_zero]
    exact bot_le
  | quadratic _ hm _ => cases hm
  | slope _ hm _ => cases hm
  | quartic _ hm _ => cases hm
  | marked hf _ hd =>
    subst f
    refine hOld.trans_eq ?_
    change ‖ζ⁻¹‖ₑ * nativeJetMass T κ ρ R R dirs U =
      2 * nativeJetMass T κ a R R dirs U
    have hEngineering (b : ℝ) :
        b^2 * (Real.sqrt R)^2 * R^(ordinaryJetOrder dirs + 1) / R^2 = b^2 := by
      rw [hd, zero_add, pow_one, Real.sq_sqrt hR.le]
      field_simp
    simp only [nativeJetMass, hEngineering, ← mul_assoc, ← ofReal_norm,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 2
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) (by norm_num))]
    ring

/-- Bound the branches and restored atoms of the same one-mark Taylor batch
by the raw price at the effective degree weight of the outgoing divisor. -/
theorem finiteWindowOneMarkBatch_mass_le_of_engineering
    (w : Window) (g κ ρ : ℝ) (j : ℕ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    {I : Type*} (f : I → ℕ) (hf : ∀ i, 0 < f i) (he : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (U : ∀ i, VM (f i) 1)
    (hU : ∀ i, IsFiniteMeasure (U i).variation) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
    let trim (i : I) := nativePositionTrimOfPositiveAtMostTwo (dirs i) (he i) (hf i) (show 1 ≤ 2 by decide)
    let ζ := 1 + zAt w g (j+1)
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let B := Σ i, (trim i).Branch ⊕ Unit
    let row (p : B) := finiteWindowOneMarkTrimBranch (trim p.1)
      (nativePositionTrimGeometryT T R hR) ζ (U p.1) p.2
    nativeJetFamilyMass (fun p => f p.1) T κ ρ (R/2) (R/2) (fun p => (row p).1) (fun p => (row p).2) ≤
      (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 2) * nativeJetFamilyMass f T κ a R R dirs U := by
  intro T R hR trim ζ a B row
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  let price (p : B) := nativeJetMass T κ ρ (R/2) (R/2) (row p).1 (row p).2
  have hSplit : (∑' p, price p) =
      (∑' p : NativePositionTrimFamilyLabel trim, price ⟨p.1,.inl p.2⟩) +
      ∑' i : I, price ⟨i,.inr ()⟩ := by
    rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma', ← ENNReal.tsum_add]
    exact tsum_congr fun i => by
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
      congr 1
      exact (tsum_fintype (fun b : Unit => price ⟨i,.inr b⟩)).trans (Fintype.sum_unique _)
  have hRaw :
      ENNReal.ofReal (4/R^2 * R^1) * (∑' i, ENNReal.ofReal
        ((a*Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U i).variation) =
      4 * nativeJetFamilyMass f T κ a R R dirs U := by
    unfold nativeJetFamilyMass
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    have hFactor : ENNReal.ofReal (4/R^2 * R^1) *
        ENNReal.ofReal ((a*Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) =
        4 * ENNReal.ofReal (a^(f i) * (Real.sqrt R)^(f i) *
          R^(ordinaryJetOrder (dirs i) + 1) / R^2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
      congr 1
      simp only [mul_pow, pow_add, div_eq_mul_inv]
      ring
    simp only [nativeJetMass, ← mul_assoc]
    rw [hFactor]
    rfl
  have hBranch := selectedFiniteWindowTrim_mass_le_of_engineering w g κ ρ j hκ hρ
    (show 1 ≤ 2 by decide) f hf he dirs U hU
  change (∑' p : NativePositionTrimFamilyLabel trim, price ⟨p.1,.inl p.2⟩) ≤
    8 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
      (ENNReal.ofReal (4/R^2 * R^1) * (∑' i, ENNReal.ofReal
        ((a*Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U i).variation)) at hBranch
  rw [hRaw] at hBranch
  have hAtoms : (∑' i : I, price ⟨i,.inr ()⟩) ≤ 2 * nativeJetFamilyMass f T κ a R R dirs U := by
    rw [nativeJetFamilyMass, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i =>
      restoredAtom_mass_le_at_effectiveWeight w g j κ ρ R hκ hR (trim i) (U i)
  change (∑' p, price p) ≤ _
  rw [hSplit, add_mul]
  refine add_le_add (hBranch.trans_eq ?_) hAtoms
  rw [show (32 : ℝ≥0∞) = 8 * 4 by norm_num]
  ac_rfl

/-- The full connected one-mark batch, including its restored contact
atoms, pays the quadratic activity price of the original ordered cuts. -/
theorem finiteWindowGroupedConnectedOneMarkBatch_mass_le_of_orderPrice :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
        (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (e : PlaneInputIndex → ℝ≥0∞) (t δ : ℝ≥0∞),
        let T := packet7InitialRadius w.D / 2*w.L
        let R := ((2 : ℝ)^j)⁻¹
        let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
        letI : Fact (0 < T) := ⟨hT⟩
        letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
        letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        let ζ := 1 + zAt w g (j+1)
        let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
        let I := Σ n : ℕ, (Fin 1 → Fin (n+2)) × FiniteWindowGroupedCutIndex (n+1)
        let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
        let d (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
        let ν (p : I) := finiteWindowGroupedCutMeasure w g j U col p.2.1 p.2.2.1 p.2.2.2
        let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (d p)
          (K p).degree_even (K p).degree_pos (show 1 ≤ 2 by decide)
        let B := Σ p : I, (trim p).Branch ⊕ Unit
        let row (p : B) := finiteWindowOneMarkTrimBranch (trim p.1)
          (nativePositionTrimGeometryT T R hR) ζ (ν p.1) p.2
        let E := ∑' p, e p
        (∀ p, IsFiniteMeasure (ν p).variation) → t * E ≤ (2 : ℝ≥0∞)⁻¹ →
        (∀ (n : ℕ) (alloc : Fin 1 → Fin (n+2)),
          δ * finiteWindowGroupedCutMass (r := n+1) w g j κ a R R U col alloc ≤
            ∑' p : Fin (n+2) → PlaneInputIndex, 32 * (t^(n+1) * ∏ k, e (p k))) →
        δ * nativeJetFamilyMass (fun p : B => (K p.1).degree) T κ ρ (R/2) (R/2)
          (fun p => (row p).1) (fun p => (row p).2) ≤
            (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 2) * (C * t * E^2) := by
  obtain ⟨C,hC,hSeries⟩ := finiteWindowGroupedConnectedCutSeries_mass_le_of_orderPrice
  refine ⟨C,hC,?_⟩
  intro w g j κ ρ hκ hρ U col e t δ T R hR hT ζ a I K d ν trim B row E hν hSmall hCut
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hMass : nativeJetFamilyMass (fun p => (K p).degree) T κ a R R d ν =
      ∑' n : ℕ, ∑' alloc : Fin 1 → Fin (n+2),
        finiteWindowGroupedCutMass (r := n+1) w g j κ a R R U col alloc := by
    rw [nativeJetFamilyMass, ENNReal.tsum_sigma']
    exact tsum_congr fun _ => ENNReal.tsum_prod'
  have hTrim := finiteWindowOneMarkBatch_mass_le_of_engineering w g κ ρ j hκ hρ
    (fun p => (K p).degree) (fun p => (K p).degree_pos) (fun p => (K p).degree_even) d ν hν
  change nativeJetFamilyMass (fun p : B => (K p.1).degree) T κ ρ (R/2) (R/2)
    (fun p => (row p).1) (fun p => (row p).2) ≤
      (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 2) *
        nativeJetFamilyMass (fun p => (K p).degree) T κ a R R d ν at hTrim
  rw [hMass] at hTrim
  have hRaw := hSeries (show 1 ≤ 2 by decide) w g j κ a R U col e t δ hSmall
    (fun n alloc => by simpa only [pow_one] using hCut n alloc)
  rw [pow_one] at hRaw
  refine (mul_le_mul' le_rfl hTrim).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl hRaw

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
