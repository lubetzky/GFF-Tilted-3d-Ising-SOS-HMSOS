-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Fixed-weight torus bounds for the shared Taylor branches -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The constants for the first-order, quadratic slope, and
second-order quadratic torus Taylor branches. -/
@[expose] noncomputable def nativePositionTorusTrimCost (κ : ℝ) : ℝ :=
  1 + 1440 / (κ/2)^6 * Real.exp (2*κ) + 2 / (κ/2)^2 + 24 / (κ/2)^4

private theorem positionFirstTorusBranch_mass {f m : ℕ}
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (b : Fin f × Fin 2) :
    let geometry := nativePositionTrimGeometryT T r hr
    nativeJetMass T κ ρ (r/2) (r/2) (nativeSquareFirstTrimDirs b)
      (nativePositionFirstTaylorRow (geometry.firstLift pin) (geometry.firstSigned pin U) b) ≤
      ENNReal.ofReal (1440 / (κ/2)^6 * Real.exp (2*κ)) *
        nativeJetMass T κ ρ (r/2) r (fun _ => []) U := by
  intro geometry
  obtain ⟨_, J, _, hRows, _, hBound, _, _⟩ :=
    exists_nativeJetSquareFirstTrimBranches 0 0 T r κ hr hκ pin
  have hRow : J U = nativePositionFirstTaylorRow (geometry.firstLift pin) (geometry.firstSigned pin U) :=
    (hRows U).2
  rw [← hRow]
  let C : ℝ := 2880 / (κ/2)^6 * Real.exp (2*κ)
  have h := nativeSquareFirstTrim_mass_le_of_spatial T r κ ρ hr hρ C (by dsimp [C]; positivity)
    b U (J U b) (hBound U b)
  have hC : C/2 = 1440 / (κ/2)^6 * Real.exp (2*κ) := by dsimp [C]; ring
  rwa [hC] at h

private theorem positionDirections_eq_nil_of_order_zero {f : ℕ}
    {dirs : Fin f → List (Fin 2)} (hOrder : ordinaryJetOrder dirs = 0) : dirs = fun _ => [] := by
  funext i
  have h := Finset.single_le_sum (f := fun l => (dirs l).length)
    (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
  change ∑ l, (dirs l).length = 0 at hOrder
  rw [hOrder] at h
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)

/-- Every actual branch of the shared torus trim is bounded in the
outgoing weight by the corresponding pretrim row. This estimate uses
the signed measures directly and permits arbitrary position support. -/
theorem nativePositionTorusTrimBranch_mass_le {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (b : trim.Branch) (hf : 0 < f)
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    nativeJetMass T κ ρ (r/2) (r/2) (trim.directions b)
      (trim.measure (nativePositionTrimGeometryT T r hr) U b) ≤
      ENNReal.ofReal (nativePositionTorusTrimCost κ) * nativeJetMass T κ ρ (r/2) r dirs U := by
  have hA : 0 ≤ 1440 / (κ/2)^6 * Real.exp (2*κ) := by positivity
  have hB : 0 ≤ 2 / (κ/2)^2 := by positivity
  have hC : 0 ≤ 24 / (κ/2)^4 := by positivity
  have absorb (a : ℝ) (ha : a ≤ nativePositionTorusTrimCost κ) (M : ℝ≥0∞) :
      ENNReal.ofReal a * M ≤ ENNReal.ofReal (nativePositionTorusTrimCost κ) * M :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal ha) le_rfl
  cases trim with
  | keep =>
    let : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
    change nativeJetMass T κ ρ (r/2) (r/2) dirs U ≤ _
    calc
      _ ≤ nativeJetMass T κ ρ (r/2) r dirs U := by
        unfold nativeJetMass
        exact mul_le_mul' le_rfl (lintegral_mono
          (referencePlanar_scaledTorusSteinerWeight_mono T (r/2) r κ Fact.out
            (half_pos hr) hr (by linarith) hκ.le))
      _ ≤ _ := by
        nth_rw 1 [← one_mul (nativeJetMass T κ ρ (r/2) r dirs U), ← ENNReal.ofReal_one]
        exact absorb 1 (by unfold nativePositionTorusTrimCost; linarith) _
  | quadratic hF hM hOrder =>
    subst f m
    have hdirs := positionDirections_eq_nil_of_order_zero hOrder
    change nativeJetMass T κ ρ (r/2) (r/2) (nativeSquareQuadraticDirs b)
      (nativeSquareQuadraticTrimRow T U b) ≤ _
    rw [hdirs]
    have h := (ENNReal.le_tsum b).trans (nativeSquareQuadraticTrimRow_mass T κ ρ r hr hκ
      0 0 (fun _ => (false,false)) U)
    rw [← nativeJetMass_zeroSources] at h
    exact h.trans (absorb _ (by unfold nativePositionTorusTrimCost; linarith) _)
  | slope hF hM _ =>
    subst f m
    have hdirs : ![dirs 0, dirs 1] = dirs := by funext l; fin_cases l <;> rfl
    change nativeJetMass T κ ρ (r/2) (r/2) (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b)
      (nativeSquareQuadraticSlopeTrimRow T U b) ≤ _
    have h := (ENNReal.le_tsum b).trans (nativeSquareQuadraticSlopeTrimRow_mass T κ ρ r hr hκ
      0 0 (fun _ => (false,false)) (dirs 0) (dirs 1) U)
    rw [← nativeJetMass_zeroSources, hdirs] at h
    exact h.trans (absorb _ (by unfold nativePositionTorusTrimCost; linarith) _)
  | quartic hF _ hOrder =>
    subst f
    have hdirs := positionDirections_eq_nil_of_order_zero hOrder
    let geom := nativePositionTrimGeometryT T r hr
    let pin : Fin 4 ⊕ Fin m := .inl 0
    change nativeJetMass T κ ρ (r/2) (r/2) (nativeSquareFirstTrimDirs b)
      (nativePositionFirstTaylorRow (geom.firstLift pin) (geom.firstSigned pin U) b) ≤ _
    rw [hdirs]
    exact (positionFirstTorusBranch_mass T κ ρ r hr hκ hρ pin U b).trans
      (absorb _ (by unfold nativePositionTorusTrimCost; linarith) _)
  | marked _ hM hOrder =>
    subst m
    have hdirs := positionDirections_eq_nil_of_order_zero hOrder
    let geom := nativePositionTrimGeometryT T r hr
    let pin : Fin f ⊕ Fin 1 := .inr 0
    change nativeJetMass T κ ρ (r/2) (r/2) (nativeSquareFirstTrimDirs b)
      (nativePositionFirstTaylorRow (geom.firstLift pin) (geom.firstSigned pin U) b) ≤ _
    rw [hdirs]
    exact (positionFirstTorusBranch_mass T κ ρ r hr hκ hρ pin U b).trans
      (absorb _ (by unfold nativePositionTorusTrimCost; linarith) _)

private theorem positionTorusTrim_branch_count {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) : Fintype.card trim.Branch ≤ 8 := by
  cases trim with
  | keep =>
    change Fintype.card Unit ≤ 8
    decide
  | quadratic =>
    change Fintype.card (Fin 2 × Fin 2) ≤ 8
    decide
  | slope =>
    change Fintype.card (Fin 2) ≤ 8
    decide
  | quartic h _ _ =>
    subst f
    change Fintype.card (Fin 4 × Fin 2) ≤ 8
    decide
  | marked h _ _ =>
    subst f
    change Fintype.card (Fin 2 × Fin 2) ≤ 8
    decide

/-- The common torus trim after normalization has a finite multiplier
in the same degree and spatial weights. -/
theorem nativePositionTrimFamily_torus_mass_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) (hf : ∀ i, 0 < f i)
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (ζ : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ i, IsFiniteMeasure (U i).variation) :
    nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
        T κ ρ (r/2) (r/2) (fun b => (trim b.1).directions b.2)
        (nativePositionTrimFamily trim (nativePositionTrimGeometryT T r hr) ζ U) ≤
      (8 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass f T κ ρ (r/2) r dirs (fun i => (ζ⁻¹^(f i/2)) • U i) := by
  classical
  let C := ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let geom := nativePositionTrimGeometryT T r hr
  let input (i : I) := nativeJetMass T κ ρ (r/2) r (dirs i) ((ζ⁻¹^(f i/2)) • U i)
  have hBranch (i : I) (b : (trim i).Branch) :
      nativeJetMass T κ ρ (r/2) (r/2) ((trim i).directions b)
        ((ζ⁻¹^(f i/2)) • (trim i).measure geom (U i) b) ≤ C * input i := by
    let := hU i
    unfold input
    rw [nativeJetMass_smul_eq, nativeJetMass_smul_eq, ← mul_left_comm]
    exact mul_le_mul' le_rfl (nativePositionTorusTrimBranch_mass_le (trim i) b (hf i)
      T κ ρ r hr hκ hρ (U i))
  unfold nativeJetFamilyMass
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : (trim i).Branch, C * input i := Finset.sum_le_sum fun b _ => hBranch i b
    _ = (Fintype.card (trim i).Branch : ℝ≥0∞) * (C * input i) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' (by exact_mod_cast positionTorusTrim_branch_count (trim i)) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
