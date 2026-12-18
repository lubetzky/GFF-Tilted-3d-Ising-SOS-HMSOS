-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedDifferenceBudget
public import TiltedIsing.Impl.RG.RouteBProjectedCurvaturePreselection
public import TiltedIsing.Impl.RG.RouteBProjectedHistoryOn
import TiltedIsing.Impl.RG.RouteBProjectedRatioDisc
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # The projected difference budget on the stopped Route B trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem curvatureBounds_at_prices_preselection
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ₀ c₁₀ cΓ₀ κ c₁ cΓ : ℝ}
    {f : Fin 2 → ℝ × ℝ → ℂ} (h : SourceRGShellBounds D j κ₀ c₁₀ cΓ₀ f)
    (hκ : 0 ≤ κ) (hRate : κ ≤ κ₀) (hLine : c₁₀ ≤ c₁) (hGram : cΓ₀ ≤ cΓ) :
    SourceRGShellBounds D j κ c₁ cΓ f := by
  obtain ⟨⟨hSupport, ⟨G⟩⟩, hSmooth⟩ := sourceRGShellBounds_kappa_mono h hκ hRate
  exact ⟨⟨hSupport, ⟨G.monoConst hLine hGram⟩⟩, hSmooth⟩

/-- On the capped stopped trace, the reference and projected physical
admissibilities give the signed difference budget at common prices.
The curvature controls determine an upper spatial price and lower
line and Gram prices before the cold cutoff. -/
theorem packet8RouteBProjected_differenceOn_at_preselectionPrices_of_admissible
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMark : Packet8C3OrdinaryHistoryMarkOn P)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (hInner : P.hRun.selection.s.val ≤ (packet7C3SelectedR0WithIncrementRate_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2.choose)
    (hCurvCap : P.hRun.selection.s.val ≤ (packet8RouteBCurvatureScaleCap P.hRun.support).val)
    (C : ℝ) (u q i g : P188.Pos) :
    let prices := packet8RouteBItem5PricesAt P.hRun.support u q i g
    ∃ κ₀ c₁₀ cΓ₀ : ℝ, κ₀ = prices.2.2.val ∧ c₁₀ = prices.1.val ∧ cΓ₀ = prices.2.1.val ∧ 0 < κ₀ ∧ 0 < c₁₀ ∧ 0 < cΓ₀ ∧
      Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
        let T := A.trajectory
        let R := packet8_stoppedReference_of_packet5On P
        let g := J.inverse T.quarticLimit
        ∀ (S : Packet8NativeSelectedDensityAt A.matched
            (packet7C3ReferenceDensityHistory T.native J.inverse _ R.radius_pos J.field_pos) C)
          (bWide : ℝ) (V : RouteBReferenceOrders) hfin
          (ell κ b ρ Cend Cz Cs c₁ cΓ δ : ℝ),
          let X := (routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
            (routeBOrientedTaylorRun (movingNativeChart T.outer) bWide g S.c V hfin)).routeBScale ell
          let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
          0 ≤ ell → 0 ≤ κ → κ ≤ κ₀ → 0 ≤ b → 0 ≤ δ → 0 ≤ Cend → 0 ≤ Cs →
          c₁₀ ≤ c₁ → cΓ₀ ≤ cΓ →
          X.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
          Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
          ∃ K, Packet8RouteBDifferenceAt X Y c₁ cΓ ρ κ b K := by
  intro prices
  obtain ⟨a, ha, ha₁, hCurv⟩ :=
    packet8RouteBProjected_curvatureOn_at_preselectionPrices P hCaps u q i g
  obtain ⟨H, hH, hHist⟩ :=
    packet8RouteBProjected_historyDifferenceOn_of_innerR0 P hPrinted hQuartic hMark hCaps hInner
  have hRatio := packet8RouteBProjected_ratioDiscOn_of_innerR0
    P hPrinted hQuartic hMark hCaps hInner ha
  have hCoupling := routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic
    (packet8_stoppedReference_of_packet5On P).radius_pos
  obtain ⟨CF, BF, MF, KF, GF, PF, _, _, _, _, _, _, hAlong⟩ := hCaps
  obtain ⟨βflow, hFlow⟩ := along_stopped P.hRun hAlong
  refine ⟨prices.2.2.val, prices.1.val, prices.2.1.val, rfl, rfl, rfl,
    prices.2.2.property, prices.1.property, prices.2.1.property, ?_⟩
  filter_upwards [hCurv hCurvCap, hHist, hRatio, hCoupling, eventually_ge_atTop βflow]
    with β₀ hC hHAt hR hG hβf
  intro hbase β hβ hb x y hx T R g S bWide V hfin ell κ b ρ Cend Cz Cs c₁ cΓ δ X Y
    hEll hκ hRate hb₀ hδ hEnd hCs hLine hGram hX hY
  obtain ⟨hT, hCapsAt⟩ := hFlow β₀ hβf β hβ hb x y hx
  have hd : 0 ≤ P.nativeScale β ⟨(x, y), hx⟩ := by
    obtain ⟨_, _, O, _, _, _, hO, _, _⟩ := hCapsAt.1
    exact O.dBeta_pos.le.trans hO
  have hg : |g| < R.ρ := by simpa only [Real.norm_eq_abs] using hG hbase β hβ hb x y hx
  let z := fun j => (T.normalization.z j : ℂ)
  let μ := fun j => ‖(infraredScale T.native.shell j : ℂ) /
    criticalComplexCumulativeNormalization z (j - 1)‖
  obtain ⟨_, hShell, hCurvAt⟩ := hC hbase β hβ hb x y hx
  refine packet8RouteBProjected_differenceAt_of_admissible_and_curvature hT R.radius_pos S hg
    bWide V hfin hEll hb₀ hδ hEnd hCs (prices.1.property.le.trans hLine) (prices.2.1.property.le.trans hGram)
    ha ha₁ (mul_nonneg hH.le hd) μ
    (fun j _ => ⟨(hCurvAt j).1, (hCurvAt j).2.1⟩) hX hY
    (hHAt hbase β hβ hb x y hx bWide S.c V hfin ell)
    (fun j _ v hv => curvatureBounds_at_prices_preselection (hShell j v hv) hκ hRate hLine hGram)
    (fun j _ => hR hbase β hβ hb x y hx bWide S.c V hfin ell j) ?_
  intro j _
  have hz : (Y.history j).2 = z j := T.nativeState_ratio_eq hT j
  rw [hz]
  exact curvatureBounds_at_prices_preselection (hCurvAt j).2.2 hκ hRate hLine hGram

end TiltedIsing.Impl.RG.Weak51
