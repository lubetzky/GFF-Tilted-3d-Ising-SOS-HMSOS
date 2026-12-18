-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedProducer
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapFromGroupedPlane

/-! # The ordinary prepared-shell cap from the constructed stopped run -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The selected flat-beta bound suffices for the staged ordinary cap
through the joint stop, on the physical windows of the same member. -/
theorem selectedStagedOrdinaryCap_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) (H : ℝ) (hH : 0 ≤ H)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 ≤ C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∀ {m : ℕ} (F : Fourier m) (j : ℕ), j < jointStop w →
          stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
            ENNReal.ofReal (C*|g|) := by
  obtain ⟨κ',hκ',HP⟩ := selectedStagedStoppedProducer_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  let ηmax := κ'/2
  have hηmax : 0 < ηmax := half_pos hκ'
  obtain ⟨ΓW,κW,ηW,_,hκW,hηW,hηWcap,HW⟩ :=
    selectedFiniteWindow_stagedOrdinaryWindingStep_of_seed_and_groupedPlaneBudget P ηmax hηmax
  obtain ⟨ΓF,κF,ηF,_,hκF,_,hηFcap,HF⟩ :=
    selectedFiniteWindow_stagedOrdinaryFullTransfer_of_winding_and_groupedFibres P ηmax hηmax
  let ρfloor := max H (16*Real.sqrt (max ΓW ΓF))
  obtain ⟨_,ρ,_,A,K,_,dP,_,_,_,hρ,hFloor,_,hA,_,_,hdP,HP⟩ := HP 1 ρfloor one_pos
  have hHρ : H ≤ ρ := (le_max_left ..).trans hFloor
  have hWeight (Γ : ℝ) (hΓ : Γ ≤ max ΓW ΓF) : 16*Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ) (by norm_num)).trans ((le_max_right ..).trans hFloor)
  obtain ⟨κSeed,hκSeed,HSeed⟩ := selectedFiniteWindow_stagedOrdinaryFullSeedPair_withSpatialReserve P
  obtain ⟨κ,_,Bseed,cseed,dSeed,hκ,hκcap,_,_,hBseed,hcseed,hdSeed,HSeed⟩ :=
    HSeed ρ (min κW (min κF ηmax)) hρ (lt_min hκW (lt_min hκF hηmax))
  have hκη : κ ≤ ηmax := hκcap.trans ((min_le_right ..).trans (min_le_right ..))
  have hSpatial (η : ℝ) (hη : η ≤ ηmax) : κ+η ≤ κ' :=
    (add_le_add hκη hη).trans_eq (by dsimp [ηmax]; ring)
  obtain ⟨B,Q,c,dW,CW,hB,_,_,hdW,hCW,HW⟩ :=
    HW κ A Bseed cseed hκ (hκcap.trans (min_le_left ..)) hA hBseed.le hcseed
  obtain ⟨dF,hdF,HF⟩ := HF κ A (CW*B) hκ
    (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) hA (mul_nonneg hCW.le hB)
  obtain ⟨dB,hdB,HB⟩ := selectedFiniteWindow_preparedBase_eq_ordinary_on_disc P ε hε hsmall
  let d := min dP (min (min dSeed dW) (min dF dB))
  refine ⟨κ,d,A+CW*B,hκ,lt_min hdP (lt_min (lt_min hdSeed hdW) (lt_min hdF hdB)),by positivity,?_⟩
  intro i g hg
  have hgB := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  rcases eq_or_ne g 0 with rfl | hgNe
  · filter_upwards [HB i 0 hgB] with L hBase
    intro hL
    filter_upwards [hBase hL] with M hBase
    intro w m F j hj
    rw [hBase F j hj,stagedOrdinaryNuExt_preparedOrdinary_zero]
    exact zero_le
  have hgSeed := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hgW := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hgF := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgPos := abs_pos.mpr hgNe
  filter_upwards [HSeed i g hgSeed,HP i g hgPos (hg.trans_le (min_le_left ..)),HB i g hgB,
    eventually_ge_atTop (1 : ℝ)] with L hSeed hGroup hBase hLarge
  intro hL
  filter_upwards [hSeed hL,hGroup hL,hBase hL] with M hSeed hGroup hBase
  intro w m F j hj
  obtain ⟨uZero,vZero,_,hPlaneSeed,_,_,hSeedWind,hSeedFin,hSeedRead⟩ := hSeed
  obtain ⟨v,_,hV,hPlane,_⟩ := hGroup
  have hv0 : v 0 = vZero := by
    funext p
    ext S hS
    exact (hV p S hS).unique (hPlaneSeed p S hS)
  have hSeed' : StagedOrdinarySeedWinding w g κ ρ Bseed cseed (fun _ => uZero) v := by
    unfold StagedOrdinarySeedWinding stagedOrdinaryInputDefect
    rw [hv0]
    exact hSeedWind
  have hPlaneW := groupedPlaneBudget_mono_spatial (hSpatial ηW hηWcap) hPlane
  have hPlaneF := groupedPlaneBudget_mono_spatial (hSpatial ηF hηFcap) hPlane
  obtain ⟨u,hu,_,hSum,hFibres⟩ := HW i g ρ L hL M uZero v K
    (hWeight ΓW (le_max_left ..)) hgPos hgW hSeed' hPlaneW
  have hTransfer := HF i g ρ L hL M u v K hLarge (hWeight ΓF (le_max_right ..)) hgPos hgF hPlaneF
    hSum hFibres (by rw [hu]; exact hSeedFin) (by simp only [hu]; exact hSeedRead)
  have hPoint := (Finset.single_le_sum (f := stagedOrdinaryInputDefect w κ ρ u v) (fun _ _ => bot_le)
    (Finset.mem_range.mpr hj)).trans hSum
  obtain ⟨hZero,hMass⟩ := (hPlane.to_planeBudget (hκη.trans (half_lt_self hκ').le)) j hj
  rw [hBase F j hj]
  exact stagedOrdinaryNuExt_le_of_planeRows_and_inputDefect w H κ ρ hH hHρ hκ.le j g A (CW*B)
    hA.le (mul_nonneg hCW.le hB) (u j) (v j) _ (hTransfer j hj).1 (hTransfer j hj).2 hZero hPoint hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
