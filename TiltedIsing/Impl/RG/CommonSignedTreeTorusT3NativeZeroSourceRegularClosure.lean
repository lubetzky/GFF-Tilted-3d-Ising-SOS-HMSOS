-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularCharts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularComparison
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # Regular scalar comparison and terminal input from the native UV seed -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped ENNReal InnerProductSpace

noncomputable section

/-- A source-free native UV chart with the winding estimate seeds the
whole regular comparison on the stopped history. The only regular
inputs are the common planar shell bounds, incoming planar norm and
ratio reserves. The resulting terminal input is the same chart whose
regular prefixes supply the signed vacuum comparison. -/
theorem physicalT3_nativeRegularVacuum_of_uvSeed_and_planarBounds
    (κ H lo hi I c₁ cΓ cap M Buv rateUV : ℝ)
    (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hcap : 0 < cap) (hM : 0 ≤ M) (hBuv : 0 ≤ Buv)
    (hRateUV : 0 < rateUV) (ρ : ℝ) (hρ : 0 < ρ) :
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ Cterm Cvac Cbulk ε : ℝ, 0 < Cterm ∧ 0 < Cvac ∧ 0 ≤ Cbulk ∧ 0 < ε ∧
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    PhysicalT3ReferenceHistory A V u →
    let D := physicalNativeShellChart A
    let input := PhysicalT2BulkHistory.input A V
    let g := PhysicalT2BulkHistory.shells A V
    let s := infraredScale D.shell
    let ζ := PhysicalT2BulkHistory.divisor A V
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
    (∀ j, SourceRGShellBounds D j (κ + cap) c₁ cΓ (g j)) →
    (∀ j, (input j).normAt (κ + cap) ((5/4) * ρ) (s j) ≤ ENNReal.ofReal (M * δ)) →
    (∀ j, ‖ζ j - 1‖ ≤ 1 / 96) →
    (∀ j, (2 * ‖ζ j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (∀ j, (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1) →
    let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (UV : Algebra G.modes), GrassmannEven UV →
    ∀ uv : ℂ, grassmannScalarPart G.modes UV = Complex.exp uv →
    ∀ (J : ℕ) (selected : Fin 2 → Fin G.modes),
    PhysicalT3TerminalGeometry G A u selected J lo hi →
    rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
    let P j := ExteriorAlgebra.map (G.projection D j)
    ∀ (h₀ : (input 0).FiniteAt κ ρ (s 0))
      (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
    WitnessGridChartBalanced U₀ →
    P 0 (physicalT3NativeRegularPrepared G A u UV 0) = P 0 (G.read D κ ρ 0 U₀) →
    ‖U₀ - G.periodize D hκ.le hρ 0 (input 0) h₀‖ ≤
      Buv * δ * Real.exp (-rateUV * Real.sqrt ((T.scale : ℝ) * s 0)) →
    (∀ j < J, Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) ∧
    ‖Δvac‖ ≤ Cbulk * δ ∧
    ‖(∑ j ∈ Finset.range J, ∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r) -
      (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ ∧
    ∃ U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T),
      WitnessGridChartBalanced U ∧ ‖U‖ ≤ Cterm * δ ∧
      P J (physicalT3NativeRegularPrepared G A u UV J) = P J (G.read D κ ρ J U) := by
  intro cGram
  let Λ := c₁ / cGram
  obtain ⟨Cterm, E, rate, ε₀, hCterm, hE, hRate, hε₀, hCharts⟩ :=
    physicalT3_nativeRegularCharts_of_uvSeed_and_planarBounds κ H lo hi I c₁ cΓ cap M Buv rateUV
      hκ hH hlo hI hc₁ hcΓ hcap hM hBuv hRateUV ρ hρ
  obtain ⟨cvac, cvGram, hcvac, hcvacCap, hGram, hcvGram, hCompare⟩ :=
    physicalT3_nativeRegularComparison_of_chartBounds κ H lo hi I c₁ cΓ M E cap
      hκ hH hlo hhi hI hc₁ hcΓ hM hE hcap
  change cvGram = cGram at hcvGram
  subst cvGram
  obtain ⟨Cvac, Cbulk, hCvac, hCbulk, hCompare⟩ := hCompare rate hRate
  let b := 1 + Λ * (M+E)
  have hΛ : 0 < Λ := div_pos hc₁ hGram
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨Cterm, Cvac, Cbulk, min ε₀ b⁻¹, hCterm, hCvac, hCbulk,
    lt_min hε₀ (inv_pos.mpr hb), ?_⟩
  intro A V u hHist D input g s ζ hInv δ hδ hδε hShell hMass hNear hPlanar hReserve Δvac
    T G UV hEven uv hUV J selected hGeo hShape hSize P h₀ U₀ hBal₀ hRead₀ hInit
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hBudget : Λ * ((M+E) * δ) ≤ 1 := by
    have hδb : δ ≤ 1 / b := by simpa only [one_div] using hδε.trans (min_le_right _ _)
    have h := (le_div_iff₀ hb).mp hδb
    calc
      _ = δ * (Λ * (M+E)) := by ring
      _ ≤ δ * b := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ
      _ ≤ 1 := h
  have hMδ : 0 ≤ M * δ := mul_nonneg hM hδ
  have hΛM : Λ * (M*δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) hδ) hΛ.le).trans hBudget
  have hNorm (d r : ℝ) (hd : d ≤ cap) (hr : 0 ≤ r) (hr' : r ≤ (5/4) * ρ) (j : ℕ) :
      (input j).normAt (κ + d) r (s j) ≤ ENNReal.ofReal (M*δ) := by
    have hWeight : κ + d ≤ κ + cap := by linarith
    have hSpace := JetKernel.normAt_le_of_spatialWeight_le (input j)
      (ρ := r) (s := s j) (hs j).le hWeight
    have hDegree := JetKernel.normAt_le_of_degreeWeight_le (input j)
      (κ := κ + cap) (s := s j) (hs j).le hr hr'
    exact (hSpace.trans hDegree).trans (hMass j)
  have hρ' : ρ ≤ (5/4) * ρ := by linarith
  have hFin (d r : ℝ) (hd : d ≤ cap) (hr : 0 ≤ r) (hr' : r ≤ (5/4) * ρ) (j : ℕ) :
      (input j).FiniteAt (κ+d) r (s j) := (hNorm d r hd hr hr' j).trans_lt ENNReal.ofReal_lt_top
  have hShellVac (j : ℕ) : SourceRGShellBounds D j (κ+cvac) c₁ cΓ (g j) :=
    lastMode_sourceShellBounds_weakenWeight (add_nonneg hκ.le hcvac.le)
      (by linarith only [hcvacCap]) (hShell j)
  have hDegree : 4 * ((5/4) * Real.sqrt cGram / ρ) ≤ 1 := by
    have h := hReserve 0
    rw [mul_div_assoc]
    linarith only [h, show 0 ≤ (5/4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ 0‖)) by positivity]
  obtain ⟨hf, U, hUJ, hU, _⟩ := hCharts A V u hHist hInv δ hδ (hδε.trans (min_le_left _ _))
    hShell (hNorm cap ρ le_rfl hρ.le hρ') hNear hPlanar hReserve G UV hEven uv hUV
    J selected hGeo hShape hSize h₀ U₀ hBal₀ hRead₀ hInit
  obtain ⟨hSum, hBulk, hErr⟩ := hCompare A V u hHist hInv Λ ρ ((M+E)*δ) δ hρ le_rfl hδ
    hΛM hBudget hDegree hShellVac (hFin cvac ρ hcvacCap hρ.le hρ')
    (fun j => ENNReal.toReal_le_of_le_ofReal hMδ (hNorm cvac ρ hcvacCap hρ.le hρ' j))
    G UV J selected hGeo hShape hSize U (fun j _ => hf j)
    (fun j _ => hFin cvac ((5/4)*ρ) hcvacCap (by positivity) le_rfl j)
    (fun j _ => ENNReal.toReal_le_of_le_ofReal hMδ (hNorm cvac ((5/4)*ρ) hcvacCap (by positivity) le_rfl j))
    (fun j _ => by
      have he : Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s j)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate.le) (Real.sqrt_nonneg _))
      have hh := ENNReal.toReal_le_of_le_ofReal hMδ (hNorm cvac ρ hcvacCap hρ.le hρ' j)
      exact (add_le_add hh (mul_le_of_le_one_right (mul_nonneg hE hδ) he)).trans_eq (add_mul M E δ).symm)
    (fun j hj => (hU j hj.le).1) (fun j hj => (hU j hj.le).2.1) (fun j hj => (hU j hj.le).2.2)
  exact ⟨hSum, hBulk, hErr, U J, (hU J le_rfl).1, hUJ, (hU J le_rfl).2.2⟩

end

end TiltedIsing.Impl.RG.Packet3
