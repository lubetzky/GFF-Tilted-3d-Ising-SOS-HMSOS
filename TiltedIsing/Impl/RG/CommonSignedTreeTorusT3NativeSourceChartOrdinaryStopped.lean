-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularWinding
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularDefect
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import Mathlib.Tactic

/-! # The native regular charts from planar bounds and a UV seed -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Construct the complete native prepared quotient chart prefix from
the physical UV seed and planar budgets through the regular stop.
The signed vacuum orders and the terminal norm use the same chart sequence. -/
theorem physicalT3_nativeRegularCharts_of_uvSeed_and_stoppedShellBounds
    (κ H lo hi I c₁ cΓ cap M Buv rateUV : ℝ)
    (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) (hI : 1 ≤ I)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hcap : 0 < cap) (hM : 0 ≤ M) (hBuv : 0 ≤ Buv)
    (hRateUV : 0 < rateUV) (ρ : ℝ) (hρ : 0 < ρ) :
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ Cterm E rate ε : ℝ, 0 < Cterm ∧ 0 ≤ E ∧ 0 < rate ∧ 0 < ε ∧
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    PhysicalT3ReferenceHistory A V u →
    let D := physicalNativeShellChart A
    let input := PhysicalT2BulkHistory.input A V
    let g := PhysicalT2BulkHistory.shells A V
    let s := infraredScale D.shell
    let ζ := PhysicalT2BulkHistory.divisor A V
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (J : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ ε →
    (∀ j < J, SourceRGShellBounds D j (κ + cap) c₁ cΓ (g j)) →
    (∀ j, (input j).normAt (κ + cap) ρ (s j) ≤ ENNReal.ofReal (M * δ)) →
    (∀ j < J, ‖ζ j - 1‖ ≤ 1 / 96) →
    (∀ j < J, (2 * ‖ζ j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (∀ j < J, (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1) →
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (UV : Algebra G.modes), GrassmannEven UV →
    ∀ uv : ℂ, grassmannScalarPart G.modes UV = Complex.exp uv →
    ∀ (selected : Fin 2 → Fin G.modes),
    PhysicalT3TerminalGeometry G A u selected J lo hi →
    rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
    let P j := ExteriorAlgebra.map (G.projection D j)
    ∀ (h₀ : (input 0).FiniteAt κ ρ (s 0))
      (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
    WitnessGridChartBalanced U₀ →
    P 0 (physicalT3NativeRegularPrepared G A u UV 0) = P 0 (G.read D κ ρ 0 U₀) →
    ‖U₀ - G.periodize D hκ.le hρ 0 (input 0) h₀‖ ≤
      Buv * δ * Real.exp (-rateUV * Real.sqrt ((T.scale : ℝ) * s 0)) →
    ∃ (hf : ∀ j, (input j).FiniteAt κ ρ (s j))
      (U : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      ‖U J‖ ≤ Cterm * δ ∧
      (∀ j ≤ J, WitnessGridChartBalanced (U j) ∧
        ‖U j - G.periodize D hκ.le hρ j (input j) (hf j)‖ ≤
          E * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s j)) ∧
        P j (physicalT3NativeRegularPrepared G A u UV j) = P j (G.read D κ ρ j (U j))) ∧
      (∀ j < J, Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) := by
  intro cGram
  let Λ := c₁ / cGram
  obtain ⟨Gcost, Lcost, hGcost, hCost, hLcost, hG, hL, hGrid⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ hH hI hlo hc₁ hcΓ
  change Gcost = cGram at hG
  subst Gcost
  change Lcost = Λ at hL
  subst Lcost
  obtain ⟨Cdef, cdef, rateDef, hCdef, hcdef, hcdefCap, hRateDef, hDefect⟩ :=
    physicalT3_nativeRegularDefect_of_planarBounds κ H lo I c₁ cΓ cap hκ hH hlo hI hc₁ hcΓ hcap
  let c := min rateUV rateDef
  have hc : 0 < c := lt_min hRateUV hRateDef
  let B := Buv + Cdef * M
  have hB : 0 ≤ B := add_nonneg hBuv (mul_nonneg hCdef.le hM)
  obtain ⟨Cterm, E, ε₀, hCterm, hE, hε₀, hWinding⟩ :=
    physicalT3_nativeRegularWinding_of_uvSeed_and_shellDefect lo c (c/2) κ ρ cGram Λ M B
      hlo (half_pos hc) (half_lt_self hc) hκ hρ hGcost hLcost hM hB
  let b := 1 + (c₁ / cΓ) * M
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨Cterm, E, c/2, min ε₀ b⁻¹, hCterm, hE, half_pos hc, lt_min hε₀ (inv_pos.mpr hb), ?_⟩
  intro A V u hHist D input g s ζ hInv J δ hδ hδε hShell hMass hNear hPlanar hReserve
    T G UV hEven uv hUV selected hGeo hShape hSize P h₀ U₀ hBal₀ hRead₀ hInit
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hBudget : (c₁ / cΓ) * (M * δ) ≤ 1 := by
    have hδb : δ ≤ 1 / b := by simpa only [one_div] using hδε.trans (min_le_right _ _)
    have h := (le_div_iff₀ hb).mp hδb
    calc
      _ = δ * ((c₁ / cΓ) * M) := by ring
      _ ≤ δ * b := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ
      _ ≤ 1 := h
  have hNorm (d : ℝ) (hd : d ≤ cap) (j : ℕ) :
      (input j).normAt (κ + d) ρ (s j) ≤ ENNReal.ofReal (M*δ) := by
    have hWeight : κ + d ≤ κ + cap := by linarith
    have hMono := JetKernel.normAt_le_of_spatialWeight_le (input j)
      (ρ := ρ) (s := s j) (hs j).le hWeight
    exact hMono.trans (hMass j)
  have hFin (d : ℝ) (hd : d ≤ cap) (j : ℕ) :
      (input j).FiniteAt (κ+d) ρ (s j) := (hNorm d hd j).trans_lt ENNReal.ofReal_lt_top
  have hf (j : ℕ) : (input j).FiniteAt κ ρ (s j) := by
    simpa only [add_zero] using hFin 0 hcap.le j
  have hFloor (j : ℕ) (hj : j ≤ J) : lo ≤ (T.scale : ℝ) * s j := by
    refine hGeo.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold s infraredScale
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (pow_pos zero_lt_two j)
      (pow_le_pow_right₀ one_le_two hj)
  let Γ := torusFirstStepModePeriodLattice T
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let τ := G.flavorTwist D
  have hτ : ∀ w x, ‖τ w x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  let phase n (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) :=
    finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1
  have hphase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) (γ : Γ) :
      ‖phase n a i γ‖ = 1 := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one
    Γ D.shell.p θ hθ (a i.succ).1 γ
  let sample j := G.periodize D hκ.le hρ j (input j) (hf j)
  have hSample (j : ℕ) (_hj : j ≤ J) : ‖sample j‖ ≤ M*δ := by
    have hPer : ENNReal.ofReal ‖sample j‖ ≤ (input j).normAt κ ρ (s j) :=
      ((input j).periodizedChart_norm_le Γ phase hphase κ ρ (s j) hκ.le hρ (hs j) (hf j)).2
    have hBound : (input j).normAt κ ρ (s j) ≤ ENNReal.ofReal (M*δ) := by
      simpa only [add_zero] using hNorm 0 hcap.le j
    have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM hδ) (hPer.trans hBound)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  have hShellDef (j : ℕ) (hj : j < J) : SourceRGShellBounds D j (κ+cdef) c₁ cΓ (g j) :=
    lastMode_sourceShellBounds_weakenWeight (add_nonneg hκ.le hcdef.le)
      (by linarith only [hcdefCap]) (hShell j hj)
  have hDef (j : ℕ) (hj : j < J) :=
    hDefect A V hInv G hShape hSize j ρ (M*δ) hρ (hFloor j hj.le) (hShellDef j hj) (mul_nonneg hM hδ)
      hBudget (hFin cdef hcdefCap j) (hf j)
      (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM hδ) (hNorm cdef hcdefCap j))
      (hNear j hj) (hPlanar j hj) (hReserve j hj) hτ
  let hRaw (j : ℕ) (hj : j < J) := Classical.choose (hDef j hj)
  have hRatio (j : ℕ) : 1 + KernelChart.z (u (j+1)).1 = ζ j := by
    rw [hHist.eq_state (j+1)] <;> rfl
  have hNZ (j : ℕ) (hj : j < J) : ζ j ≠ 0 := by
    intro h
    have hh := hNear j hj
    rw [h] at hh
    norm_num at hh
  have hRadius (j : ℕ) : jetWickAdaptedRadius D j < Real.pi := by
    unfold jetWickAdaptedRadius
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (lastMode_outerShell_chartRadius_lt_pi D j)
    change 2 * s j ≤ 4 * s j
    linarith only [hs j]
  have hGridAt (j : Fin J) := hGrid T hShape D hInv j.val κ cdef hcdef.le (g j.val)
    (hRadius j.val) (hShellDef j.val j.isLt) τ hτ (hFloor j.val j.isLt.le)
  choose L R hPair hL hR using fun j : Fin J => (hGridAt j).2.2
  let L' j := if hj : j < J then L ⟨j,hj⟩ else 0
  let R' j := if hj : j < J then R ⟨j,hj⟩ else 0
  have hExp (r : ℝ) (hr : c ≤ r) (x : ℝ) :
      Real.exp (-r * Real.sqrt x) ≤ Real.exp (-c * Real.sqrt x) :=
    Real.exp_le_exp.mpr (by gcongr)
  have hInitial : ‖U₀ - sample 0‖ ≤ B * δ * Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s 0)) :=
    hInit.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hCdef.le hM)) hδ)
      (hExp _ (min_le_left _ _) _) (Real.exp_pos _).le (mul_nonneg hB hδ))
  have hStep (j : ℕ) (hj : j < J) :
      ‖witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j))
        (∑' r, finiteVolumeBBFGridOrderChart Γ G.modes τ (g j) κ ρ (s j) cGram hρ (hs j)
          (ζ j) (sample j) r) -
        G.periodize D hκ.le hρ (j+1) (PhysicalT2BulkHistory.normalized A V (j+1)) (hRaw j hj)‖ ≤
          B*δ * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s (j+1))) := by
    refine (Classical.choose_spec (hDef j hj)).trans ?_
    rw [← mul_assoc Cdef M δ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBuv) hδ)
      (hExp _ (min_le_right _ _) _) (Real.exp_pos _).le (mul_nonneg hB hδ)
  have hw := hWinding G A V u hHist UV hEven uv hUV J δ hδ (hδε.trans (min_le_left _ _))
    hFloor (fun j hj => by
      change 1 + KernelChart.z (u (j+1)).1 ≠ 0
      exact (hRatio j).symm ▸ hNZ j hj)
    (fun j hj => by
      change (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖1 + KernelChart.z (u (j+1)).1‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1
      rw [hRatio j]
      exact hReserve j hj) L' R'
    (fun j hj l m => by simpa only [L', R', dite_eq_left hj] using hPair ⟨j,hj⟩ l m)
    (fun j hj l => by simpa only [L', dite_eq_left hj] using hL ⟨j,hj⟩ l)
    (fun j hj m => by simpa only [R', dite_eq_left hj] using hR ⟨j,hj⟩ m)
    (fun j hj => (hGridAt ⟨j,hj⟩).2.1) hf hRaw hτ U₀ hBal₀ hRead₀ hSample hInitial
  obtain ⟨U, hU, hUJ, hOrders⟩ :=
    hw (fun j hj => by simpa only [dite_eq_left hj, hRatio] using hStep j hj)
  exact ⟨hf, U, hUJ, fun j hj => ⟨(hU j hj).1, (hU j hj).2.1, (hU j hj).2.2.1⟩,
    fun j hj => (hOrders j hj).2⟩

end

end TiltedIsing.Impl.RG.Packet3
