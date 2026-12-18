-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticColumnPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceUncenteredColumnPairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingMarkedSplit
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedHomogeneity
import Mathlib.Tactic

/-! # Tests of the individual columns of the running branching block -/

public section

namespace TiltedIsing.Impl.RG

/-- Scalar multiplication in the marked slot commutes with the
normalized branching series. This identity holds coefficient by
coefficient and retains the connected factorial. -/
theorem sourceRGRawNormalizedBranching_mul
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ c : ℂ)
    (V U : SourceRGRawKernel) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V (fun m b y => c * U m b y)) n α x =
      c * sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V U) n α x := by
  simp only [sourceRGRawNormalize, sourceRGRawPositiveBranching, sourceRGRawColorContraction_update_mul]
  simp_rw [← Finset.mul_sum, mul_left_comm _ c, tsum_mul_left]
  exact mul_left_comm _ _ _

/-- Multiplying two represented kernels by the same scalar
preserves the tested pairing. -/
theorem HmsosSampledSourceCenteredPairingAt.mul
    {D : AdaptedInfraredCutoffData} {j : ℕ} {U W : SourceRGRawKernel}
    (h : HmsosSampledSourceCenteredPairingAt D j U W) (c : ℂ) :
    HmsosSampledSourceCenteredPairingAt D j
      (fun n α x => c * U n α x) (fun n α x => c * W n α x) := by
  intro k R φ hR hφ ψ
  obtain ⟨hrow, he⟩ := h k φ hR hφ
  simp only [mul_assoc]
  refine ⟨fun α => ⟨((hrow α).1.mul_left c), ((hrow α).2.mul_left c)⟩, ?_⟩
  simp only [tsum_mul_left, ← Finset.mul_sum]
  exact congrArg (c * ·) he

private theorem sourceRG_outgoing_branch_term_mul
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ c : ℂ)
    (κ ρ s : ℝ) (V U : SourceRGRawKernel)
    (z : Σ t : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber t) :
    hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V (fun n α x => c * U n α x) z =
      c * hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V U z := by
  unfold hmsosSampledSourceUncenteredBranchSeriesTerm
  split
  · simp only [hmsosSampledSourceUncenteredBranchTerm, sourceRGRawNormalize, sourceRGRawColorContraction_update_mul]
    ring
  · rw [mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The two kinds of branch columns in the bounded operator have
representatives on the adapted successor tests. The coefficient
of the incoming marked coordinate multiplies both the raw field
and the selected representative (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosSampledOneSourceOutgoingRemainderColumn_pairing_of_countedMass
    (D : AdaptedInfraredCutoffData) (j : ℕ) (g : JetKernelOneStepPairingData D.shell.p) (ζ : ℂ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hcut : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (V W : SourceRGRawKernel) (v : SourceRGRawSourceSpace) (hW : SourceRGRawExteriorField W)
    (i : SourceRGRawSourceIndex) (column : SourceRGRawSourceSpace) :
    let s := infraredScale D.shell j
    let P := sourceRGRawWeightedCoordinateKernel κ ρ s i
    let L : SourceRGRawKernel := fun n α x => v i * sourceRGRawMarginalRemainder P n α x
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    (∀ k, v k = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s k : ℂ) *
      W (2 * k.1 + 2) k.2.1 k.2.2) →
    (i.1 + jetWordOrder i.2.1 ≠ 0 → HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V P column) →
    (i.1 = 0 → jetWordOrder i.2.1 = 0 → i.2.2 ≠ 0 →
      HmsosSampledSourceQuadraticBranchColumn D j g ζ κ ρ V P column) →
    Summable (fun z => ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V L z‖) →
    ∃ R : SourceRGRawKernel,
      HmsosSampledSourceCenteredPairingAt D (j + 1)
        (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V L)) R ∧
      ∀ k, (v i • column) k = (w k : ℂ) * R (2 * k.1 + 2) k.2.1 k.2.2 := by
  intro s P L w hv hfull hquad hmass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  by_cases hvi : v i = 0
  · refine ⟨0, ?_, fun k => ?_⟩
    · intro k T φ hT hφ
      have hz (n : ℕ) (α : Fin n → JetLeg) x :
          sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V L) n α x = 0 := by
        change sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V
          (fun m b y => v i * sourceRGRawMarginalRemainder P m b y)) n α x = 0
        rw [sourceRGRawNormalizedBranching_mul, hvi, zero_mul]
      simp only [hz, Pi.zero_apply, zero_mul, tsum_zero,
        Finset.sum_const_zero, summable_zero, implies_true, and_self]
    · simp only [hvi, zero_smul, ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero]
  have hmass' : Summable (fun z =>
      ‖hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V (sourceRGRawMarginalRemainder P) z‖) := by
    refine (hmass.mul_left ‖(v i)⁻¹‖).congr fun z => ?_
    simp only [L, sourceRG_outgoing_branch_term_mul, norm_mul, ← mul_assoc, ← norm_mul,
      inv_mul_cancel₀ hvi, norm_one, one_mul]
  have hW' : (∑ l, jetKernelOneStepColorCharge (i.2.1 l)) = 0 := by
    by_contra hf
    exact hvi (by rw [hv i, hW.2 _ _ _ hf, mul_zero])
  obtain ⟨R, hTest, hCoord⟩ : ∃ R : SourceRGRawKernel,
      HmsosSampledSourceCenteredPairingAt D (j + 1)
        (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V (sourceRGRawMarginalRemainder P))) R ∧
      ∀ k, column k = (w k : ℂ) * R (2 * k.1 + 2) k.2.1 k.2.2 := by
    by_cases hi : i.1 + jetWordOrder i.2.1 = 0
    · have hk : i.1 = 0 := by omega
      have hα : jetWordOrder i.2.1 = 0 := Nat.eq_zero_of_add_eq_zero_left hi
      have hx : i.2.2 ≠ 0 := by
        intro hx
        have hw₀ : sourceRGRawAnchoredRemainderWeight 0 κ ρ s i = 0 := by
          simp [sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight, hi, hx, rgIntegerDisplacement]
        exact hvi (by rw [hv i, hw₀, Complex.ofReal_zero, zero_mul])
      have hd (n : ℕ) (hn : n ≠ 2) (α : Fin n → JetLeg) x : P n α x = 0 :=
        sourceRGRawWeightedCoordinateKernel_degree κ ρ s i (by simpa only [hk, mul_zero, zero_add] using hn) α x
      exact hmsosSampledOneSourceQuadraticColumn_pairing_of_countedMass D j g ζ hκ hρ hcut
        V P column hd (sourceRGRawWeightedCoordinateKernel_charge κ ρ s i hW') (hquad hk hα hx) hmass'
    · let B := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V P)
      have hC := hmsosSampledOneSourceUncenteredColumn_coordinate_of_countedMass
        g ζ hρ hs V P column (hfull hi)
      have hp := sourceRGRawMarginalRemainder_coordinate_of_nonmarginal κ ρ s i hi
      change sourceRGRawMarginalRemainder P = P at hp
      rw [hp]
      refine ⟨B, ?_, hC⟩
      intro k T φ _ _
      obtain ⟨hrow, -⟩ := sourceRGRawOutgoingLowTest_pairing_of_weightedCoordinates hκ hρ (half_pos hs)
        B B column hC hC k φ
      exact ⟨hrow, rfl⟩
  refine ⟨fun n α x => v i * R n α x, ?_, fun k => ?_⟩
  · have he : sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V L) =
        fun n α x => v i *
          sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V (sourceRGRawMarginalRemainder P)) n α x := by
      funext n α x
      exact sourceRGRawNormalizedBranching_mul g ζ (v i) V (sourceRGRawMarginalRemainder P) n α x
    rw [he]
    exact HmsosSampledSourceCenteredPairingAt.mul hTest (v i)
  · change v i * column k = _
    rw [hCoord k, mul_left_comm]

end TiltedIsing.Impl.RG
