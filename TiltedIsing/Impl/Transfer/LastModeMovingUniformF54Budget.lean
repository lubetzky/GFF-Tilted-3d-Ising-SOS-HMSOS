-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonCausalShells
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
public import TiltedIsing.Impl.Transfer.LastModeCausalNormalization
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.Transfer.LastModeMovingBareShellBounds
import TiltedIsing.Impl.Transfer.LastModeMovingF54ShellReserve
import TiltedIsing.Impl.Transfer.LastModeMovingF54DegreeReserve
import Mathlib.Tactic

/-! # Common constants for the actual stopped shell family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped InnerProductSpace Topology

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The sampled and lifted shell estimates at the shared constants.
The planar estimate includes the full calculus exponent and applies beyond
the physical stopping scale. The quotient estimates use the actual
shifted momenta at half that exponent, leaving a spatial reserve for
winding (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeF54ShellBudgetAt
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (H cstar : ℝ) (C : JetFlowConstants) : Prop :=
  let D := M.infrared
  let Z := M.bulk.referenceNormalization
  let z j := if j = 0 then 0 else Z j / Z (j - 1) - 1
  let g := criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false
  (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) ∧
  (∀ j, let ζ := (Z (j + 1) : ℂ) / (Z j : ℂ)
    ‖ζ - 1‖ ≤ C.ε₀ ∧
    (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 ∧
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt C.cΓ / C.ρ)) ≤ 1) ∧
  ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
  ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
  ∀ J : ℕ,
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ))
  cstar ≤ (T.scale : ℝ) * infraredScale D.shell J →
  ∀ j ≤ J,
  let s := infraredScale D.shell j
  let P := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (C.cΓ * s)
  let G := finiteVolumeBBFLiftedUnitPairing D τ (g j) s C.cΓ
  ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi ∧
  SourceRGShellBounds D j (C.κ / 2) C.c₁ C.cΓ (g j) ∧
  (∀ l m, Summable (fun x => ‖G (l, x) (m, 0)‖ *
    jetKernelOneStepLineWeight C.κ s x) ∧
    (∑' x, ‖G (l, x) (m, 0)‖ * jetKernelOneStepLineWeight C.κ s x) ≤
      (C.c₁ / C.cΓ) / s ^ 2) ∧
  (∀ l m, (∑' x, ‖P (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ (C.κ / 2) s x) ≤
    (C.c₁ / C.cΓ) / s ^ 2) ∧
  ∃ A B : JetLeg × Q[Γ] → E,
    (∀ l m, P l m = ⟪A l, B m⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1)

set_option backward.isDefEq.respectTransparency false in
/-- A common adapted inverse bound and planar shell constants determine the
enlarged-degree calculi before the matched member is selected. The
same shells supply the quotient Gram vectors at every admissible stop
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_uniformF54ShellBudget_of_planarBounds
    (H cstar I κ₀ c₁ cPlanar κMax : ℝ)
    (hH : 0 < H) (hstar : 0 < cstar) (hI : 1 ≤ I)
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cPlanar) (hκMax : 0 < κMax) :
    letI := lastMode_commonF54SamplingKernel
    ∃ (ε : ℝ) (C Cvac : JetFlowConstants),
      0 < ε ∧ JetFlowCalculusBounds C ∧
      C.cΓ = lastMode_physicalShellGramCost H I cstar C.c₁ cPlanar ∧
      C.κ ≤ κMax ∧ Cvac.κ = C.κ ∧ Cvac.c₁ = C.c₁ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      JetFlowCalculusBounds Cvac ∧
      ∀ {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), ‖jetAdaptedMomentumInverse M.infrared‖ ≤ I →
      (∀ j, |M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1| ≤ ε) →
      let D := M.infrared
      let Z := M.bulk.referenceNormalization
      let z j := if j = 0 then 0 else Z j / Z (j - 1) - 1
      let g := criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false
      (∀ j, SourceRGShellBounds D j κ₀ c₁ cPlanar (g j)) →
      LastModeF54ShellBudgetAt M H cstar C ∧
        (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) ∧
        ∀ j, ‖(Z (j + 1) : ℂ) / Z j - 1‖ ≤ Cvac.ε₀ ∧
          SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j) := by
  letI := lastMode_commonF54SamplingKernel
  let cΓ := cPlanar
  obtain ⟨cGram, Λ, _, hcost, _, hGram, hΛ, hgrid⟩ := lastMode_physicalShellBudget_of_reservedBounds
    H I cstar c₁ cΓ hH hI hstar hc₁ hcΓ
  obtain ⟨k, hk, choose⟩ :=
    lastMode_f54Calculi_with_degreeReserve (5 / 4) (by norm_num)
  let κ : {x : ℝ // 0 < x} := ⟨min k (min κ₀ κMax), lt_min hk (lt_min hκ₀ hκMax)⟩
  obtain ⟨C, Cvac, hCκ, hC₁, hCΓ, hcalc, hVκ, hV₁, hVΓ, hVρ, hVcalc⟩ :=
    choose κ (min_le_left _ _) c₁ cGram hc₁ (hcΓ.trans_le hcost)
  let κq := κ.val / 2
  have hκq : 0 < κq := half_pos κ.property
  have hsplit : κq + κq = κ.val := by dsimp [κq]; ring
  let e := min C.ε₀ Cvac.ε₀
  refine ⟨e, C, Cvac, lt_min C.epsilon_pos Cvac.epsilon_pos, hcalc,
    by rw [hCΓ, hC₁, hGram], hCκ.trans_le
      ((min_le_right _ _).trans (min_le_right _ _)), hVκ.trans hCκ.symm, hV₁.trans hC₁.symm, hVρ, hVcalc, ?_⟩
  intro β δ w Dk M hInv ratios D Z z g hshell
  have hplanar (j : ℕ) : SourceRGShellBounds D j κ.val c₁ cΓ (g j) :=
    lastMode_sourceShellBounds_weakenWeight κ.property.le
      ((min_le_right _ _).trans (min_le_left _ _))
      (hshell j)
  have hratio {u : ℝ} (hu : e ≤ u) (j : ℕ) :
      ‖(Z (j + 1) : ℂ) / Z j - 1‖ ≤ u := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact (ratios j).trans hu
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · intro j
    rw [hCκ, hC₁]
    exact hplanar j
  · intro j
    refine ⟨hratio (min_le_right _ _) j, ?_⟩
    rw [hVκ, hV₁]
    exact lastMode_sourceShellBounds_raiseGram (hcost.trans hVΓ) (hplanar j)
  change (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [hCκ, hC₁, hCΓ]
    exact lastMode_sourceShellBounds_raiseGram hcost (hplanar j)
  · intro j ζ
    have hz : ‖ζ - 1‖ ≤ C.ε₀ :=
      hratio (min_le_left _ _) j
    exact ⟨hz, lastMode_sampledShell_degreeReserve_of_f54 C le_rfl ζ (hz.trans hcalc.radius_le)⟩
  · intro T hT θ hθ J Γ τ E hstop j hj s P G
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hscale : infraredScale D.shell J ≤ s := by
      unfold s infraredScale
      exact div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hj)
    have hst : cstar ≤ (T.scale : ℝ) * s :=
      hstop.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
    have houter : s ≤ infraredScale D.shell 0 := by
      simpa [s, infraredScale] using infraredScale_le_dStar D.shell j
    have hm : ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi :=
      (mul_le_mul_of_nonneg_left (by linarith only [houter]) (norm_nonneg _)).trans_lt
        M.bareShellBounds.1
    have hrad : jetWickAdaptedRadius D j < Real.pi := by
      unfold jetWickAdaptedRadius
      exact (mul_le_mul_of_nonneg_left (by linarith only [hs.le]) (norm_nonneg _)).trans_lt hm
    have ht (ν : Fin 2) (x : ℤ × ℤ) : ‖τ ν x‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
      rw [norm_mul, hθ, mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    obtain ⟨hl, hq, A, B, hgram, hA, hB⟩ :=
      hgrid T hT D hInv j κq κq hκq.le (g j) hrad (hsplit ▸ hplanar j) τ ht hst
    refine ⟨hm, ?_, ?_, ?_, A, B, ?_, hA, hB⟩
    · rw [hCκ, hC₁, hCΓ]
      exact lastMode_sourceShellBounds_raiseGram hcost (lastMode_sourceShellBounds_weakenWeight
        hκq.le (by linarith only [κ.property]) (hplanar j))
    · simpa only [G, s, hCκ, hC₁, hCΓ, hΛ, hsplit] using hl
    · simpa only [P, Γ, s, hCκ, hC₁, hCΓ, hΛ, κq] using hq
    · simpa only [P, Γ, s, hCΓ] using hgram

set_option backward.isDefEq.respectTransparency false in
/-- The common winding constants are chosen with a second planar calculus at
the same spatial exponent, below a prescribed positive cap. Its degree weight pays the vacuum reserve while
its shell estimates use the same matched covariance (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_uniformF54ShellBudgetWithVacuumReserve_of_smallRatios_and_spatialCap
    (F : DressedDispersionSourceExactZeroFamily)
    (H cstar : ℝ) (hH : 0 < H) (hstar : 0 < cstar)
    (κMax : ℝ) (hκMax : 0 < κMax) :
    letI := lastMode_commonF54SamplingKernel
    ∃ (ε : ℝ) (C Cvac : JetFlowConstants) (I cPlanar : ℝ),
      0 < ε ∧ JetFlowCalculusBounds C ∧ 1 ≤ I ∧ 0 < cPlanar ∧
      C.cΓ = lastMode_physicalShellGramCost H I cstar C.c₁ cPlanar ∧
      C.κ ≤ κMax ∧ Cvac.κ = C.κ ∧ Cvac.c₁ = C.c₁ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      JetFlowCalculusBounds Cvac ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      (∀ j, |M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1| ≤ ε) →
      LastModeF54ShellBudgetAt M H cstar C ∧ ‖jetAdaptedMomentumInverse M.infrared‖ ≤ I ∧
        (∀ j, SourceRGShellBounds M.infrared j C.κ C.c₁ cPlanar
          (criticalCausalShells (criticalHalfCutoff M.infrared)
            (criticalMatchingShell (criticalHalfCutoff M.infrared)
              (adaptedInfraredCutoff M.infrared 0) false)
            (fun k => if k = 0 then 0 else M.bulk.referenceNormalization k /
              M.bulk.referenceNormalization (k - 1) - 1) M.bulk.referenceNormalization false j)) ∧
        ∀ j,
          ‖(M.bulk.referenceNormalization (j + 1) : ℂ) /
            M.bulk.referenceNormalization j - 1‖ ≤ Cvac.ε₀ ∧
          SourceRGShellBounds M.infrared j Cvac.κ Cvac.c₁ Cvac.cΓ
            (criticalCausalShells (criticalHalfCutoff M.infrared)
              (criticalMatchingShell (criticalHalfCutoff M.infrared)
                (adaptedInfraredCutoff M.infrared 0) false)
              (fun k => if k = 0 then 0 else M.bulk.referenceNormalization k /
                M.bulk.referenceNormalization (k - 1) - 1) M.bulk.referenceNormalization false j) := by
  letI := lastMode_commonF54SamplingKernel
  obtain ⟨I, e₀, κ₀, c₁, cΓ, hI, he₀, hκ₀, hc₁, hcΓ, hbulk⟩ :=
    lastMode_uniformMatchedCausalShellBounds_of_smallRatios F
  obtain ⟨e, C, Cvac, he, hcalc, hGram, hcap, hκ, h₁, hρ, hcalcVac, hshell⟩ :=
    lastMode_uniformF54ShellBudget_of_planarBounds H cstar I κ₀ c₁ cΓ κMax
      hH hstar hI hκ₀ hc₁ hcΓ hκMax
  refine ⟨min e₀ e, C, Cvac, I, cΓ, lt_min he₀ he, hcalc, hI, hcΓ,
    hGram, hcap, hκ, h₁, hρ, hcalcVac, ?_⟩
  intro a β δ w Dk M hP hχ ratios
  obtain ⟨hInv, hplanar⟩ := hbulk a M hP hχ
  obtain ⟨hbudget, hshell, hvac⟩ := hshell M hInv (fun j => (ratios j).trans (min_le_right _ _))
    (fun j => hplanar j (fun i _ => (ratios i).trans (min_le_left _ _)))
  exact ⟨hbudget, hInv, hshell, hvac⟩

/-- The common winding constants are chosen with a second planar calculus at
the same spatial exponent. Its degree weight pays the vacuum reserve while
its shell estimates use the same matched covariance (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_uniformF54ShellBudgetWithVacuumReserve_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily)
    (H cstar : ℝ) (hH : 0 < H) (hstar : 0 < cstar) :
    letI := lastMode_commonF54SamplingKernel
    ∃ (ε : ℝ) (C Cvac : JetFlowConstants) (I cPlanar : ℝ),
      0 < ε ∧ JetFlowCalculusBounds C ∧ 1 ≤ I ∧ 0 < cPlanar ∧
      C.cΓ = lastMode_physicalShellGramCost H I cstar C.c₁ cPlanar ∧
      Cvac.κ = C.κ ∧ Cvac.c₁ = C.c₁ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      JetFlowCalculusBounds Cvac ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      (∀ j, |M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1| ≤ ε) →
      LastModeF54ShellBudgetAt M H cstar C ∧ ‖jetAdaptedMomentumInverse M.infrared‖ ≤ I ∧
        (∀ j, SourceRGShellBounds M.infrared j C.κ C.c₁ cPlanar
          (criticalCausalShells (criticalHalfCutoff M.infrared)
            (criticalMatchingShell (criticalHalfCutoff M.infrared)
              (adaptedInfraredCutoff M.infrared 0) false)
            (fun k => if k = 0 then 0 else M.bulk.referenceNormalization k /
              M.bulk.referenceNormalization (k - 1) - 1) M.bulk.referenceNormalization false j)) ∧
        ∀ j,
          ‖(M.bulk.referenceNormalization (j + 1) : ℂ) /
            M.bulk.referenceNormalization j - 1‖ ≤ Cvac.ε₀ ∧
          SourceRGShellBounds M.infrared j Cvac.κ Cvac.c₁ Cvac.cΓ
            (criticalCausalShells (criticalHalfCutoff M.infrared)
              (criticalMatchingShell (criticalHalfCutoff M.infrared)
                (adaptedInfraredCutoff M.infrared 0) false)
              (fun k => if k = 0 then 0 else M.bulk.referenceNormalization k /
                M.bulk.referenceNormalization (k - 1) - 1) M.bulk.referenceNormalization false j) := by
  obtain ⟨ε, C, Cvac, I, cPlanar, hε, hC, hI, hPlanar, hGram, _, hκ, h₁, hρ, hV, h⟩ :=
    lastMode_uniformF54ShellBudgetWithVacuumReserve_of_smallRatios_and_spatialCap F H cstar hH hstar 1 one_pos
  exact ⟨ε, C, Cvac, I, cPlanar, hε, hC, hI, hPlanar, hGram, hκ, h₁, hρ, hV, h⟩

/-- Project the common winding budget and its planar Gram constant. -/
theorem lastMode_uniformF54ShellBudgetWithPlanar_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily)
    (H cstar : ℝ) (hH : 0 < H) (hstar : 0 < cstar) :
    letI := lastMode_commonF54SamplingKernel
    ∃ (ε : ℝ) (C : JetFlowConstants) (I cPlanar : ℝ),
      0 < ε ∧ JetFlowCalculusBounds C ∧ 1 ≤ I ∧ 0 < cPlanar ∧
      C.cΓ = lastMode_physicalShellGramCost H I cstar C.c₁ cPlanar ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      (∀ j, |M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1| ≤ ε) →
      LastModeF54ShellBudgetAt M H cstar C ∧ ‖jetAdaptedMomentumInverse M.infrared‖ ≤ I ∧
        ∀ j, SourceRGShellBounds M.infrared j C.κ C.c₁ cPlanar
          (criticalCausalShells (criticalHalfCutoff M.infrared)
            (criticalMatchingShell (criticalHalfCutoff M.infrared)
              (adaptedInfraredCutoff M.infrared 0) false)
            (fun k => if k = 0 then 0 else M.bulk.referenceNormalization k /
              M.bulk.referenceNormalization (k - 1) - 1) M.bulk.referenceNormalization false j) := by
  obtain ⟨ε, C, _, I, cPlanar, hε, hC, hI, hPlanar, hGram, _, _, _, _, h⟩ :=
    lastMode_uniformF54ShellBudgetWithVacuumReserve_of_smallRatios F H cstar hH hstar
  refine ⟨ε, C, I, cPlanar, hε, hC, hI, hPlanar, hGram, ?_⟩
  intro a β δ w Dk M hP hχ ratios
  obtain ⟨hshell, hInv, hplanar, _⟩ := h a M hP hχ ratios
  exact ⟨hshell, hInv, hplanar⟩

/-- The common shell budget, projected from the simultaneous planar and grid bounds. -/
theorem lastMode_uniformF54ShellBudget_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily)
    (H cstar : ℝ) (hH : 0 < H) (hstar : 0 < cstar) :
    letI := lastMode_commonF54SamplingKernel
    ∃ (ε : ℝ) (C : JetFlowConstants), 0 < ε ∧ JetFlowCalculusBounds C ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      (∀ j, |M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1| ≤ ε) →
      LastModeF54ShellBudgetAt M H cstar C := by
  obtain ⟨ε, C, _, _, hε, hC, _, _, _, h⟩ :=
    lastMode_uniformF54ShellBudgetWithPlanar_of_smallRatios F H cstar hH hstar
  refine ⟨ε, C, hε, hC, ?_⟩
  intro a β δ w Dk M hP hχ hr
  exact (h a M hP hχ hr).1

/-- The actual causal normalization places the selected history in the
common interval for all sufficiently large temperatures. The
dispersion and cutoff identifications are those of the matched setup
(Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_uniformF54ShellBudget_of_causalNormalization
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (F : DressedDispersionSourceExactZeroFamily) (cstar : ℝ) (hstar : 0 < cstar)
    (hPhys : ∀ β (hβ : β ∈ D.betaRange) ξ (hξ : ξ ∈ D.parameterRange) w (hw : w ∈ K),
      let M := matched β hβ ξ hξ w hw
      ∃ a : DressedSourceParameter F.s₀.1 F.bStar,
        M.physical = F.physicalSetup a ∧ M.infrared.shell.chi = M.physical.chi)
    (hcausal : LastModeCausalNormalization matched)
    (hdecay : Tendsto dBeta atTop (𝓝 0)) :
    letI := lastMode_commonF54SamplingKernel
    ∃ C : JetFlowConstants, JetFlowCalculusBounds C ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
          LastModeF54ShellBudgetAt (matched β hβ ξ hξ w hw) D.shapeConstant cstar C := by
  obtain ⟨ε, C, hε, hC, hshell⟩ :=
    lastMode_uniformF54ShellBudget_of_smallRatios F D.shapeConstant cstar D.shapeConstant_pos hstar
  refine ⟨C, hC, ?_⟩
  filter_upwards [lastMode_smallRatios_of_causalNormalization hcausal hdecay hε]
    with β hβ hmem ξ hξ w hw
  obtain ⟨a, hP, hχ⟩ := hPhys β hmem ξ hξ w hw
  exact hshell a (matched β hmem ξ hξ w hw) hP hχ (hβ hmem ξ hξ w hw)

end TiltedIsing.Impl.Transfer
