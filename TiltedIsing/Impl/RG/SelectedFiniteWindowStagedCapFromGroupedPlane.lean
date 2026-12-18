-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPhysicalTransfer
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedWinding

/-! # Staged ordinary cap from the grouped plane producer -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem groupedPlaneBudget_mono_spatial
    {w : Window} {g κ κ' ρ A Kq : ℝ} {v : ℕ → ∀ q : SectorWord 0, VM q.1 0}
    (hκ : κ ≤ κ') (h : StagedOrdinaryGroupedPlaneBudget w g κ' ρ A Kq v) :
    StagedOrdinaryGroupedPlaneBudget w g κ ρ A Kq v := by
  have hActual := h.to_planeBudget hκ
  obtain ⟨_,q,pure,hPure,hRest⟩ := h
  refine ⟨hActual,q,pure,?_,hRest⟩
  intro j hj
  obtain ⟨hZero,hMass⟩ := hPure j hj
  refine ⟨hZero,(ENNReal.tsum_le_tsum fun p => ?_).trans hMass⟩
  by_cases hp : p.1 = 0
  · simp [hZero p hp,nativeJetPlaneFamilyMass]
  · have : Nonempty (Fin p.1 ⊕ Fin 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hp⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ' κ hκ (stagedScale j • x))

/-- The staged ordinary cap follows from the grouped plane producer on
the compensated seed. The physical signed rows and their vacuum-log
guards are constructed on the same stopped trajectory. -/
theorem selectedFiniteWindow_stagedOrdinaryCap_of_groupedPlaneTables
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κ ρ κ' Amin : ℝ, 0 < κ ∧ H ≤ ρ ∧ κ < κ' ∧ 0 < Amin ∧
      ∀ (A Kq : ℝ), Amin ≤ A →
        ∃ d > (0 : ℝ), ∃ C ≥ (0 : ℝ),
          ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
            (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
              let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
              ∃ v, FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
                StagedOrdinaryGroupedPlaneBudget w g κ' ρ A Kq v) →
            ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
              let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
              ∀ {m : ℕ} (F : Fourier m) (j : ℕ), j < jointStop w →
                stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
                  ENNReal.ofReal (C*|g|) := by
  obtain ⟨κSeed,hκSeed,Hseed⟩ := selectedFiniteWindow_stagedOrdinaryFullSeedPair_withSpatialReserve P
  let ηmax := κSeed/2
  have hηmax : 0 < ηmax := half_pos hκSeed
  obtain ⟨ΓW,κW,ηW,_,hκW,hηW,hηWcap,HW⟩ :=
    selectedFiniteWindow_stagedOrdinaryWindingStep_of_seed_and_groupedPlaneBudget P ηmax hηmax
  obtain ⟨ΓF,κF,ηF,_,hκF,_,hηFcap,HF⟩ :=
    selectedFiniteWindow_stagedOrdinaryFullTransfer_of_winding_and_groupedFibres P ηmax hηmax
  let ρ := max 1 (max H (16*Real.sqrt (max ΓW ΓF)))
  have hHρ : H ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have hρ : 1 ≤ ρ := le_max_left ..
  have hWeight (Γ : ℝ) (hΓ : Γ ≤ max ΓW ΓF) : 16*Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ) (by norm_num)).trans
      ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨κ,Amin,Bseed,cseed,dSeed,hκ,hκcap,_,hAmin,hBseed,hcseed,hdSeed,Hseed⟩ :=
    Hseed ρ (min κW (min κF ηmax)) hρ (lt_min hκW (lt_min hκF hηmax))
  let κ' := κ+ηmax
  refine ⟨κ,ρ,κ',Amin,hκ,hHρ,lt_add_of_pos_right κ hηmax,hAmin,?_⟩
  intro A Kq hAmin'
  have hA := hAmin.trans_le hAmin'
  obtain ⟨B,Q,c,dW,CW,hB,_,_,hdW,hCW,HW⟩ :=
    HW κ A Bseed cseed hκ (hκcap.trans (min_le_left ..)) hA hBseed.le hcseed
  obtain ⟨dF,hdF,HF⟩ := HF κ A (CW*B) hκ
    (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) hA (mul_nonneg hCW.le hB)
  obtain ⟨dB,hdB,HB⟩ := selectedFiniteWindow_preparedBase_eq_ordinary_on_disc P ε hε hsmall
  let d := min (min dSeed dW) (min dF dB)
  refine ⟨d,lt_min (lt_min hdSeed hdW) (lt_min hdF hdB),A+CW*B,by positivity,?_⟩
  intro i g hg hGrouped
  have hgB := hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  rcases eq_or_ne g 0 with rfl | hgNe
  · filter_upwards [HB i 0 hgB] with L hBase
    intro hL
    filter_upwards [hBase hL] with M hBase
    intro w m F j hj
    rw [hBase F j hj, stagedOrdinaryNuExt_preparedOrdinary_zero]
    exact zero_le
  have hgSeed := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgW := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgF := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgPos : 0 < |g| := abs_pos.mpr hgNe
  filter_upwards [Hseed i g hgSeed,hGrouped,HB i g hgB,eventually_ge_atTop (1 : ℝ)]
    with L hSeed hGroup hBase hLarge
  intro hL
  filter_upwards [hSeed hL,hGroup hL,hBase hL] with M hSeed hGroup hBase
  intro w m F j hj
  obtain ⟨uZero,vZero,_,hPlaneSeed,_,_,hSeedWind,hSeedFin,hSeedRead⟩ := hSeed
  obtain ⟨v,hV,hPlane⟩ := hGroup
  have hv0 : v 0 = vZero := by
    funext p
    ext S hS
    exact (hV p S hS).unique (hPlaneSeed p S hS)
  have hSeed' : StagedOrdinarySeedWinding w g κ ρ Bseed cseed (fun _ => uZero) v := by
    unfold StagedOrdinarySeedWinding stagedOrdinaryInputDefect
    rw [hv0]
    exact hSeedWind
  have hPlaneW := groupedPlaneBudget_mono_spatial (show κ+ηW ≤ κ' by linarith) hPlane
  have hPlaneF := groupedPlaneBudget_mono_spatial (show κ+ηF ≤ κ' by linarith) hPlane
  obtain ⟨u,hu,_,hSum,hFibres⟩ := HW i g ρ L hL M uZero v Kq
    (hWeight ΓW (le_max_left ..)) hgPos hgW hSeed' hPlaneW
  have hTransfer := HF i g ρ L hL M u v Kq hLarge (hWeight ΓF (le_max_right ..)) hgPos hgF hPlaneF
    hSum hFibres (by rw [hu]; exact hSeedFin) (by simp only [hu]; exact hSeedRead)
  have hPoint := (Finset.single_le_sum (f := stagedOrdinaryInputDefect w κ ρ u v) (fun _ _ => bot_le)
    (Finset.mem_range.mpr hj)).trans hSum
  obtain ⟨hZero,hMass⟩ := hPlane.to_planeBudget (show κ ≤ κ' by linarith) j hj
  rw [hBase F j hj]
  exact stagedOrdinaryNuExt_le_of_planeRows_and_inputDefect w H κ ρ hH hHρ hκ.le j g A (CW*B)
    hA.le (mul_nonneg hCW.le hB) (u j) (v j) _ (hTransfer j hj).1 (hTransfer j hj).2 hZero hPoint hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
