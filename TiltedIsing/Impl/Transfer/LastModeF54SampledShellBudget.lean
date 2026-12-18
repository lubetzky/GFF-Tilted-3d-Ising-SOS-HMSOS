-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonCausalShells
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.Transfer.LastModeMovingBareShellBounds
import TiltedIsing.Impl.Transfer.LastModeMovingF54ShellReserve
import TiltedIsing.Impl.Transfer.LastModeMovingF54DegreeReserve
import Mathlib.Tactic

/-! # Common constants for the sampled stopped shell family -/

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
@[expose] def LastModeSampledF54ShellBudget
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (ζ : ℕ → ℂ)
    (H cstar : ℝ) (C : JetFlowConstants) : Prop :=
  (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) ∧
  (∀ j, let ζ := ζ j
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
theorem lastMode_sampledF54ShellBudget_of_planarBounds
    (H cstar I κ₀ c₁ cPlanar κMax : ℝ)
    (hH : 0 < H) (hstar : 0 < cstar) (hI : 1 ≤ I)
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cPlanar) (hκMax : 0 < κMax) :
    letI := lastMode_commonF54SamplingKernel
    ∃ (ε : ℝ) (C Cvac : JetFlowConstants),
      0 < ε ∧ JetFlowCalculusBounds C ∧
      C.cΓ = lastMode_physicalShellGramCost H I cstar C.c₁ cPlanar ∧
      C.κ ≤ κMax ∧ Cvac.κ = C.κ ∧ Cvac.c₁ = C.c₁ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      JetFlowCalculusBounds Cvac ∧
      ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (ζ : ℕ → ℂ),
      ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell 0) < Real.pi →
      (∀ j, ‖ζ j - 1‖ ≤ ε) →
      (∀ j, SourceRGShellBounds D j κ₀ c₁ cPlanar (g j)) →
      LastModeSampledF54ShellBudget D g ζ H cstar C ∧
        (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) ∧
        ∀ j, ‖ζ j - 1‖ ≤ Cvac.ε₀ ∧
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
  intro D g ζ hInv hMargin ratios hshell
  have hplanar (j : ℕ) : SourceRGShellBounds D j κ.val c₁ cΓ (g j) :=
    lastMode_sourceShellBounds_weakenWeight κ.property.le
      ((min_le_right _ _).trans (min_le_left _ _))
      (hshell j)
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · intro j
    rw [hCκ, hC₁]
    exact hplanar j
  · intro j
    refine ⟨(ratios j).trans (min_le_right _ _), ?_⟩
    rw [hVκ, hV₁]
    exact lastMode_sourceShellBounds_raiseGram (hcost.trans hVΓ) (hplanar j)
  change (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [hCκ, hC₁, hCΓ]
    exact lastMode_sourceShellBounds_raiseGram hcost (hplanar j)
  · intro j
    have hz : ‖ζ j - 1‖ ≤ C.ε₀ := (ratios j).trans (min_le_left _ _)
    exact ⟨hz, lastMode_sampledShell_degreeReserve_of_f54 C le_rfl (ζ j) (hz.trans hcalc.radius_le)⟩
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
        hMargin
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

end TiltedIsing.Impl.Transfer
