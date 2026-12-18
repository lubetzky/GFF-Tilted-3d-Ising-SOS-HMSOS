-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorRestartMemory
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorResizeBudget
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import Mathlib.Tactic

/-! # Uniform removal of the radial matching seed over physical resizes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51
open scoped ENNReal

/-- Removing the radial matching seed in the Taylor recursion costs
quadratic activity times short memory in the complete raw local readout,
uniformly on the eligible resizes. Both outputs use the same prescribed
quartic history and incoming ratios (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioTaylorRestartReadoutV2_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r g C : ℝ, 0 < S ∧ 0 < r ∧ 0 < g ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let E := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val),
            let D := criticalResizeCutoff E cut hcut
            ∀ (u z : ℕ → ℝ) (η : ℝ) (j : ℕ),
              0 ≤ η → η ≤ r → z 0 = 0 →
              (∀ k ≤ 1 + j, |u k| ≤ η) → (∀ k ≤ 1 + j, |z k| ≤ g) →
              let t : ℕ → ℝ := fun k => |D.A.toLinearEquiv.toLinearMap.det| * u k
              let s := infraredScale D.shell (1 + j + 1)
              ‖jetFlowLocalEncode ((criticalCanonicalReferenceUnrescaled D t z (1 + j)).localReadout s) -
                jetFlowLocalEncode ((printedFixedRatioTaylorZeroSeedV2 D u z j).localReadout s)‖ ≤
                C * η ^ 2 * jetFlowDecay ^ j := by
  obtain ⟨S₁, _, B, hS₁, _, hBounds, Hshell⟩ :=
    printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  obtain ⟨S₂, _, M, hS₂, _, hM, Hdet⟩ := printedPhysicalQuartic_detBounds_on_resizes support hsupport
  let branch := B.c₁ / B.cΓ
  let L := B.ρ ^ 4 * M
  let A := B.cR * (2 * branch * L ^ 2)
  let U := A / (3 * B.cS)
  let r := min 1 (min (B.ε₀ / M) (min (1 / (branch * L)) (B.ε₀ / U)))
  let g := min B.ε₀ (1 / 96)
  have hρ : 0 < B.ρ := zero_lt_one.trans_le B.rho_ge_one
  have hL : 0 < L := by dsimp only [L]; positivity
  have hbranch : 0 < branch := div_pos B.c₁_pos B.cΓ_pos
  have hR : 0 < B.cR := zero_lt_one.trans_le
    (@JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler B hBounds)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity [B.cS_pos]
  have hr : 0 < r := lt_min one_pos (lt_min (div_pos B.epsilon_pos hM)
    (lt_min (one_div_pos.mpr (mul_pos hbranch hL)) (div_pos B.epsilon_pos hU)))
  have hMconst : 0 ≤ B.calculusMemoryConstant :=
    (jetFlowConstants_calculusMemoryConstant_bounds B).1.le
  refine ⟨min S₁ S₂, r, g, 1 + B.calculusMemoryConstant * U, lt_min hS₁ hS₂, hr,
    lt_min B.epsilon_pos (by norm_num), by positivity, ?_⟩
  intro W s b P hS i y E cut hcut D u z η j hη hηr hz₀ hu hz t σ
  have hη₁ : η ≤ 1 := hηr.trans (min_le_left _ _)
  have hηM : η ≤ B.ε₀ / M := hηr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηL : η ≤ 1 / (branch * L) := hηr.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηU : η ≤ B.ε₀ / U := hηr.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hΔ := (Hdet W s b P (hS.trans (min_le_right _ _)) i y cut hcut).2
  have ht (k : ℕ) (hk : k ≤ 1 + j) : |t k| ≤ M * η := by
    change abs (|D.A.toLinearEquiv.toLinearMap.det| * u k) ≤ _
    rw [abs_mul, abs_of_nonneg (abs_nonneg _)]
    exact mul_le_mul hΔ (hu k hk) (abs_nonneg _) hM.le
  have hS' (k : ℕ) (hk : k ≤ 1 + j) :
      Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing D z k)
        B.κ (infraredScale D.shell k) B.c₁ B.cΓ) := by
    have hguard : ‖(z k : ℂ)‖ ≤ 1 / 96 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (hz k hk).trans (min_le_right _ _)
    have h := (Hshell W s b P (hS.trans (min_le_left _ _)) i y cut hcut).2 (z k : ℂ) hguard k
    have hg : criticalComplexShells D (fun i => (z i : ℂ)) true k =
        criticalComplexShells D (fun _ => (z k : ℂ)) true k := by
      funext w q
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
    rw [criticalCanonicalReferencePairing_eq_complex D z hz₀, hg]
    exact h
  classical
  let T (k : ℕ) (hk : k ≤ 1 + j) := (hS' k hk).some
  have hsmall : branch * (B.ρ ^ 4 * |t 0|) ≤ 1 := by
    calc
      _ ≤ branch * (B.ρ ^ 4 * (M * η)) := by gcongr; exact ht 0 (Nat.zero_le _)
      _ = η * (branch * L) := by dsimp only [L]; ring
      _ ≤ 1 := (le_div_iff₀ (mul_pos hbranch hL)).mp hηL
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let K := ((criticalCanonicalReferenceUnrescaled D t z 0).normalize (1 + (z 1 : ℂ))).trim D.shell 1
  let δ := U * η ^ 2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hη₁)]
  have hδ : δ ≤ B.ε₀ := by
    dsimp only [δ]
    exact (mul_le_mul_of_nonneg_left hηsq hU.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ hU).mp hηU)
  obtain ⟨_, hmass, hsum, _⟩ := printedFixedRatioTaylorSeed_hasSum_of_shellControl B hBounds D t z hz₀
    ((hz 1 (by omega)).trans (min_le_right _ _)) (T 0 (Nat.zero_le _)) hsmall
  have hK : K.normAt B.κ B.ρ (infraredScale D.shell 1) ≤ ENNReal.ofReal (3 * B.cS * δ) := by
    have he : JetKernel.tsum (printedFixedRatioTaylorSeedTerm D t z) = K := hsum
    rw [← he]
    refine (JetKernel.tsum_normAt_le _ _ _ _).trans (hmass.trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      _ ≤ B.cR * (2 * branch * (B.ρ ^ 4 * (M * η)) ^ 2) := by gcongr; exact ht 0 (Nat.zero_le _)
      _ = 3 * B.cS * δ := by
        dsimp only [δ, U, A, L]
        field_simp [B.cS_pos.ne']
  have hread := printedFixedRatioTaylorRestartReadoutV2_le_of_shellControl B hBounds D u z j
    (δ := δ) (by dsimp only [δ]; positivity) hδ hK
    (fun k hk => (ht k hk).trans (by rw [mul_comm]; exact (le_div_iff₀ hM).mp hηM))
    (fun k hk => (hz k hk).trans (min_le_left _ _)) T
  refine hread.trans ?_
  rw [show B.calculusMemoryConstant * δ = (B.calculusMemoryConstant * U) * η ^ 2 by dsimp only [δ]; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)

end TiltedIsing.Impl.Reference.GMT17Printed
