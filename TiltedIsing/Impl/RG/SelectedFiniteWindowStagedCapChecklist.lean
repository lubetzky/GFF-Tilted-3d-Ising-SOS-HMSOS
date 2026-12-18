-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedBaseOrdinary

/-! # Proof obligations for the uniform staged ordinary cap -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The weighted variation of the signed difference of the two aligned tables
at the physical period, including the restored ordinary contacts. -/
@[expose] noncomputable def stagedOrdinaryInputDefect (w : Window) (κ ρ : ℝ)
    (u v : ℕ → ∀ y : SectorWord 0, VM y.1 0) (j : ℕ) : ℝ≥0∞ :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := stagedScale j
  letI : Fact (0 < R*T) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ R R
    (fun y => selectedPlaneDirections ∘ y.2.1) (u j - v j)

/-- The winding price of the compensated seed on the two tables used by the
positive-depth comparison. -/
@[expose] noncomputable def StagedOrdinarySeedWinding (w : Window) (g κ ρ B c : ℝ)
    (u v : ℕ → ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  stagedOrdinaryInputDefect w κ ρ u v 0 ≤ ENNReal.ofReal
    (B * |g| * Real.exp (-c * Real.sqrt (packet7InitialRadius w.D/2*w.L)))

/-- The propagated defect bound at each successor strictly before the stop. -/
@[expose] noncomputable def StagedOrdinaryWindingStep (w : Window) (g κ ρ B Q c : ℝ)
    (u v : ℕ → ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  ∀ j, j+1 < jointStop w →
    stagedOrdinaryInputDefect w κ ρ u v (j+1) ≤
      ENNReal.ofReal Q * stagedOrdinaryInputDefect w κ ρ u v j +
      ENNReal.ofReal
        (B * |g| * Real.exp (-c * Real.sqrt (stagedScale j * (packet7InitialRadius w.D/2*w.L))))

/-- The plane table has finite weighted mass and vanishing scalar rows at
every receiving depth strictly before the stop. -/
@[expose] noncomputable def StagedOrdinaryPlaneBudget (w : Window) (g κ ρ A : ℝ)
    (v : ℕ → ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  ∀ j < jointStop w, (∀ p, p.1 = 0 → v j p = 0) ∧
    nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
      (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1) (v j) ≤
        ENNReal.ofReal (A * |g|)

/-- The signed transfer of the finite-variation rows recovers all physical
prepared coordinates, including the ones outside the receiving mask. -/
@[expose] noncomputable def StagedOrdinaryFullTransfer (w : Window) (g : ℝ)
    (u : ℕ → ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  ∀ j < jointStop w,
    (∀ p : SelectedScalarInputWord,
      IsFiniteMeasure (u j ⟨p.1.val,p.2,Fin.elim0⟩).variation) ∧
    ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
      (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (u j ⟨p.1.val,p.2,Fin.elim0⟩)))
      ((basis _).coord k (gmt20NativeShellInput (packet7C3Parameters w.D)
        (packet7InitialRadius w.D) w.L (zAt w g j) (ordinary w g j w.L)))

/-- Assemble a single staged ordinary cap on the selected disc from the
aligned stopped tables. The defect amplification and the disc are chosen
before the selected chart, coupling, window and depth. -/
theorem selectedFiniteWindow_stagedOrdinaryCap_of_checklist
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (H κ ρ Q c A B : ℝ) (hH : 0 ≤ H) (hHρ : H ≤ ρ) (hκ : 0 ≤ κ)
    (hQ : 0 ≤ Q) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ d > 0, ∃ C ≥ 0,
      ∀ (u v : Window → ℝ → ℕ → ∀ y : SectorWord 0, VM y.1 0)
        (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinarySeedWinding w g κ ρ B c (u w g) (v w g)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinaryWindingStep w g κ ρ B Q c (u w g) (v w g)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinaryPlaneBudget w g κ ρ A (v w g)) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          StagedOrdinaryFullTransfer w g (u w g)) →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ∀ {m : ℕ} (F : Fourier m) (j : ℕ), j < jointStop w →
            stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
              ENNReal.ofReal (C * |g|) := by
  obtain ⟨d, hd, hBase⟩ := selectedFiniteWindow_preparedBase_eq_ordinary_on_disc P ε hε hsmall
  obtain ⟨D, hD, hAssemble⟩ := finiteWindow_stagedCap_and_sum_defect_of_windingRecurrence Q c hQ hc
  refine ⟨d, hd, A + D*B, add_nonneg hA (mul_nonneg hD.le hB), ?_⟩
  intro u v i g hg hSeed hStep hPlane hTransfer
  filter_upwards [hSeed, hStep, hPlane, hTransfer, hBase i g hg]
    with L hSeedL hStepL hPlaneL hTransferL hBaseL
  intro hL
  filter_upwards [hSeedL hL, hStepL hL, hPlaneL hL, hTransferL hL, hBaseL hL]
    with M hSeedM hStepM hPlaneM hTransferM hBaseM
  intro w m F j hj
  rw [hBaseM F j hj]
  exact (hAssemble w H κ ρ hH hHρ hκ g A B hA hB (jointStop w) le_rfl (u w g) (v w g)
    hSeedM hStepM hPlaneM
    (fun k hk => (hTransferM k hk).1) (fun k hk => (hTransferM k hk).2)).2 j hj

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
