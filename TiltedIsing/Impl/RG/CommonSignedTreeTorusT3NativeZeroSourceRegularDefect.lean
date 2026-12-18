-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.Transfer.LastModeMovingSampledOutgoingWinding
import Mathlib.Tactic

/-! # One-shell winding on the native source-free input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51

noncomputable section

/-- The native prepared input and normalized raw output are the planar
representatives compared by the one-shell winding theorem. The common
Gram cost is the one used in the regular vacuum comparison. -/
theorem physicalT3_nativeRegularDefect_of_planarBounds
    (κ H lo I c₁ cΓ cap : ℝ)
    (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) (hI : 1 ≤ I)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hcap : 0 < cap) :
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let Λ := c₁ / cGram
    ∃ C c rate : ℝ, 0 < C ∧ 0 < c ∧ c ≤ cap ∧ 0 < rate ∧
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p),
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T),
    rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
    ∀ (j : ℕ) (ρ R : ℝ) (hρ : 0 < ρ),
    let input := PhysicalT2BulkHistory.input A V j
    let s := infraredScale D.shell j
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let ζ := PhysicalT2BulkHistory.divisor A V j
    let Γ := torusFirstStepModePeriodLattice T
    let τ := G.flavorTwist D
    lo ≤ (T.scale : ℝ) * s →
    SourceRGShellBounds D j (κ + c) c₁ cΓ (g j) →
    0 ≤ R → (c₁ / cΓ) * R ≤ 1 →
    ∀ (hWide : input.FiniteAt (κ + c) ρ s) (hInput : input.FiniteAt κ ρ s),
    (input.normAt (κ + c) ρ s).toReal ≤ R →
    ‖ζ - 1‖ ≤ 1 / 96 →
    (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1 →
    ∀ hτ : ∀ w x, ‖τ w x‖ = 1,
    let U := G.periodize D hκ.le hρ j input hInput
    let N := PhysicalT2BulkHistory.normalized A V (j+1)
    ∃ hN : N.FiniteAt κ ρ (infraredScale D.shell (j+1)),
      ‖witnessGridChartAlternating Γ τ hτ κ ρ (s/2) hρ (half_pos hs)
          (∑' r, finiteVolumeBBFGridOrderChart Γ G.modes τ (g j) κ ρ s cGram hρ hs ζ U r) -
        G.periodize D hκ.le hρ (j+1) N hN‖ ≤
        C * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * infraredScale D.shell (j+1))) := by
  intro cGram Λ
  obtain ⟨C, c, rate, hC, hc, hccap, hRate, hStep⟩ :=
    lastMode_physicalSampledShell_sub_bulkStep_winding_le κ H lo I Λ hκ hH hlo hI cap hcap
  obtain ⟨Gcost, Lcost, hGcost, hBase, hLcost, hG, hL, hGrid⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ hH hI hlo hc₁ hcΓ
  change Gcost = cGram at hG
  subst Gcost
  change Lcost = Λ at hL
  subst Lcost
  refine ⟨C, c, rate, hC, hc, hccap, hRate, ?_⟩
  intro A V D g hD T G hShape hSize j ρ R hρ input s hs ζ Γ τ hStop hShell
    hR hSmall hWide hInput hNorm hNear hPlanar hReserve hτ U N
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let phase n (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) :=
    finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1
  have hphase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) (γ : Γ) :
      ‖phase n a i γ‖ = 1 := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one
    Γ D.shell.p θ hθ (a i.succ).1 γ
  have hRadius : jetWickAdaptedRadius D j < Real.pi := by
    unfold jetWickAdaptedRadius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (lastMode_outerShell_chartRadius_lt_pi D j)
    change 2 * s ≤ 4 * s
    linarith only [hs]
  obtain ⟨hLift, hLine, P, Q, hPair, hP, hQ⟩ :=
    hGrid T hShape D hD j κ c hc.le (g j)
      hRadius hShell τ hτ hStop
  have hWeak := lastMode_sourceShellBounds_weakenWeight hκ.le (le_add_of_nonneg_right hc.le) hShell
  obtain ⟨S⟩ := hWeak.1.2
  have hs₁ : s ≤ 1 := by
    have hRadius := D.shell.chart_radius
    have hScale := infraredScale_le_dStar D.shell j
    linarith [Real.pi_lt_four]
  have hNorm' : (input.normAt κ ρ s).toReal ≤ R :=
    (ENNReal.toReal_mono hWide.ne (input.normAt_le_of_spatialWeight_le hs.le
      (le_add_of_nonneg_right hc.le))).trans hNorm
  have hΛSmall : Λ * R ≤ 1 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc₁.le hcΓ hBase) hR).trans hSmall
  have hSmall' : (c₁ / cΓ) * (input.normAt κ ρ s).toReal ≤ 1 :=
    (mul_le_mul_of_nonneg_left hNorm' (div_nonneg hc₁.le hcΓ.le)).trans hSmall
  obtain ⟨hNext, hBound⟩ := hStep D hD T hShape hSize θ hθ g j c₁ cΓ cGram
    (lastMode_outerShell_chartRadius_lt_pi D j) hWeak hBase le_rfl hStop P Q hs₁ hPair hP hQ
    Λ hLcost (fun l m => (hLift l m).1) (fun l m => (hLift l m).2) hLine
    input ζ ρ hρ hs hGcost S hWide R hR hNorm hΛSmall hNear hPlanar hSmall' hReserve hτ hphase hInput
  have hScale : infraredScale D.shell j / 2 = infraredScale D.shell (j+1) := (infraredScale_succ D.shell j).symm
  have hOut : (sourceRGGaussianStep D g j input).normalize ζ = N := by
    change (sourceRGGaussianStep D g j input).normalize ζ =
      (PhysicalT2BulkHistory.raw A V j).normalize ζ
    rw [PhysicalT2BulkHistory.raw_eq] <;> rfl
  have hN : N.FiniteAt κ ρ (infraredScale D.shell (j+1)) := by
    change @JetKernel.FiniteAt D.shell.p N κ ρ (infraredScale D.shell (j+1))
    simp only [hScale, hOut] at hNext
    exact hNext
  refine ⟨hN, ?_⟩
  have h := hBound G.grid
  simp only [hScale, hOut] at h
  have hτeq : G.flavorTwist D = finiteVolumeBBFFlavorTwist D.shell.p θ := rfl
  simp only [CoefficientRgSampledPhysicalGrid.periodize, finiteVolumeBBFGridRowPhase,
    U, s, Γ, τ, hτeq, hScale]
  exact h

end

end TiltedIsing.Impl.RG.Packet3
