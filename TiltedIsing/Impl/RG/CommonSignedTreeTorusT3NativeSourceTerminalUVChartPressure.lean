-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartChargedActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale

/-! # A common small activity and Taylor radius for the full shell-zero chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge
open scoped Classical Topology ENNReal

/-- The interaction pressure and the assigned positive source charge fit
one branching budget. Both are chosen before the volume, the source
support, the order and the member within the pressure margin. -/
theorem physicalT3_uvSourcedChartPressure_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p η M L : ℝ} (hp : 0 < p) (hη : 0 < η) (hηp : η ≤ p/16) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    let v := p/16
    let σ := p/4
    ∃ a δ : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < δ ∧
      4 * (ENNReal.ofReal L * ENNReal.ofReal δ / ENNReal.ofReal v) ≤ (1/4 : ℝ≥0∞) ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
          ∃ chart₀ : ∀ q : TorusFirstTreesInput T ∅, Bool →
              TorusFirstTreesInputChart (torusFirstTreesInputPattern q),
            ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
            ∀ (J : Finset (RGTorusEdgeOrbit T)),
              let chart := uvSourcedPatchChart (J := J) chart₀
              (∀ q tag, vacuumTorusEndpointSplitMass Q hT w y tag q ≠ 0 →
                ‖((chart q tag).patchMatrix w y).det‖ ≠ 0) ∧
              ∀ (t κ s : ℝ), 4 * κ * Real.sqrt s + 2 * (t*(4*Real.exp 4)) ≤ σ →
              ∀ x, (∑' q : TorusFirstTreesInput T J, if x ∈ torusFirstTreesInputSupport q then
                (ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport q).card)) *
                  (ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) *
                    (physicalTorusOuterWords (fun _ : Fin 1 => q) 0).length)) *
                  ENNReal.ofReal ((if q.isRight then a else 1) *
                    uvUnaryTorusPatchActivity Q hT w y η M chart q))) *
                  TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport q)
                else 0) ≤ ENNReal.ofReal δ := by
  intro v σ
  have hv : 0 < v := by dsimp [v]; positivity
  let δ := v / (16*(L+1))
  let B := Real.exp (σ+2*v) * (Real.exp η * (1 + (4*(1+Real.sqrt M)/η)*(3*Real.sqrt M)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let a := min 1 (δ / (2*(3*B)))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have hbranch : 4 * (L*δ/v) ≤ 1/4 := by
    have hL' : 0 < L+1 := by positivity
    dsimp only [δ]
    calc
      _ = L/(4*(L+1)) := by field_simp <;> ring
      _ ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hBranch := ENNReal.ofReal_le_ofReal hbranch
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hL,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] at hBranch
  obtain ⟨Kt,Kf,hKt,hKf,hcold⟩ := uvUnaryTorusPatchActivity_rooted_decay_of_externalInputs
    F hexistence hparity hp hη hηp hM (show 0 ≤ σ by dsimp [σ]; positivity) le_rfl
  let cd := min F.c₀ ((3*p/32)*F.c₀)
  have hcd : 0 < cd := lt_min F.c₀_pos (by positivity [F.c₀_pos])
  have hlim : Tendsto (fun β : ℝ => (Kt+Kf) * coefficientRgMovingScale 1 cd β) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hcd)
    simpa only [coefficientRgMovingScale, one_mul, Function.comp_def, neg_mul, mul_zero, Real.rpow_eq_pow]
      using h.const_mul (Kt+Kf)
  refine ⟨a,δ,ha,min_le_left _ _,hδ,hBranch,?_⟩
  filter_upwards [hcold, (tendsto_order.mp hlim).2 (δ/2) (by positivity), eventually_ge_atTop (1 : ℝ)] with β hc hβ hβ₁
  intro D hDom
  obtain ⟨N,hN⟩ := hc hDom
  refine ⟨N,?_⟩
  intro ξ hξ Q T hT hSize w hw
  obtain ⟨chart₀,hchart⟩ := hN ξ hξ Q hT hSize w hw
  refine ⟨chart₀,?_⟩
  intro y hy₀ hy₁ hy₂ J chart
  obtain ⟨hdet,hint⟩ := hchart y hy₀ hy₁ hy₂
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  refine ⟨uvSourcedPatchChart_det_ne_zero_of_empty Q hT w y chart₀ hdet,?_⟩
  intro t κ s hσ x
  have hdecay := uvPrincipal_rootedDecay_le_movingScale F hKt.le hKf.le hp
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ)) (min_le_left _ _) (min_le_right _ _) hDom hβ₁
  simp only [div_one] at hdecay
  have hroot := (hint x).trans (ENNReal.ofReal_le_ofReal (hdecay.trans hβ.le))
  have h := physicalT3_uvSourcedChartActivity_le_of_empty Q hT (J := J) w y hy chart₀
    ha.le hη hM hv.le hσ x (ENNReal.ofReal (δ/2)) hroot
  refine h.trans ?_
  let c := 4 * κ * Real.sqrt s + 2 * (t*(4*Real.exp 4)) + 2 * v
  have hFree : 3 * (Real.exp c * (a * (Real.exp η *
        (1 + (4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))))) ≤ δ/2 := by
    have hc : c ≤ σ+2*v := add_le_add_left hσ _
    calc
      _ ≤ 3 * (Real.exp (σ+2*v) * (a * (Real.exp η *
          (1 + (4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))))) := by gcongr
      _ = a * (3*B) := by dsimp only [B]; ring
      _ ≤ δ/2 := by
        have hab := (le_div_iff₀ (by positivity : 0 < 2*(3*B))).mp (min_le_right (1 : ℝ) (δ / (2*(3*B))))
        change a * (2 * (3*B)) ≤ δ at hab
        linarith
  change ENNReal.ofReal (δ/2) + 3 * ENNReal.ofReal (Real.exp c * _) ≤ ENNReal.ofReal δ
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  refine (add_le_add_right (ENNReal.ofReal_le_ofReal hFree) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ δ/2) (by positivity : 0 ≤ δ/2)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
