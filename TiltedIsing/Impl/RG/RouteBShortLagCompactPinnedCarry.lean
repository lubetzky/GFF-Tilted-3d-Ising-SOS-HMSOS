-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagSelectedReceiverWords
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.RG.RouteBReferenceCompactMatchedSeed
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.RG.RouteBReferenceSelectedNativeGuards
import TiltedIsing.Impl.RG.RouteBReferenceSelectedLeafIdentity
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

/-! # The compact singleton carry on the pinned family -/

public section

open Set TiltedIsing.Impl.Reference GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem seedCarry_of_pinned_eq
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (V F : RouteBReferenceOrders) (hV) (hF)
    (hEq : V = F)
    (hCarry : ∀ e i, (routeBOrientedTaylorRun A band g cL F hF).toPrimitive.sourceCarry 0 e i i =
      cL e.2 i) :
    ∀ e i, (routeBOrientedTaylorRun A band g cL V hV).toPrimitive.sourceCarry 0 e i i =
      cL e.2 i := by
  subst V
  exact hCarry

/-- On the selected coupling disc, the pinned UV family carries the 
singleton calibration and the nonvanishing density divisors. -/
theorem routeB_shortLagPinnedCarry_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2 * band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (V : RouteBReferenceOrders) hfin (cL : Fin 3 → Fin 2 → ℂ), V.PinnedViaUV D →
          (∀ ω, packet9InitialDensity D g ω ≠ 0) ∧
          ∀ e t, (routeBOrientedTaylorRun A band g cL V hfin).toPrimitive.sourceCarry 0 e t t =
            cL e.2 t := by
  classical
  obtain ⟨S, hS, hNative⟩ := routeB_selectedNativeGuards_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs band hb hbπ
  obtain ⟨d₁, hd₁, hRun⟩ := hNative P hs
  let width := s.val / (4 * (1 + b*s.val))
  let K := Icc width (1/2)
  have hWidth : 0 < width := by dsimp [width]; positivity [P.hb, s.property]
  have hPos : K ⊆ Ioi 0 := fun _ hx => hWidth.trans_le hx.1
  obtain ⟨d₂, hd₂, F, hCompact⟩ := routeBSelectedOrientedMatchedSeed_withAllUV_on_compactWidths
    P K isCompact_Icc hPos 1 (s.val^2) band one_pos (pow_pos s.property 2) hb hbπ
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro i g hg A D V hfin cL hPin
  obtain ⟨⟨L₀, hVac⟩, hRatio, hDensity, hGuard⟩ := hRun i g (hg.trans_le (min_le_left ..))
  refine ⟨fun ω => ?_, ?_⟩
  · simpa only [packet9InitialDensity, packet7C3ComplexOutgoingDensity_real] using hDensity ω
  have hi : packet7InitialRadius D / 2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let F₀ := F ⟨_, hi⟩
  have hF : F₀.PinnedViaUV D := (hCompact i hi).1
  have hEq : V = F₀ := RouteBReferenceOrders.PinnedViaUV.unique hPin hF
  have hDet := packet7W4_selectedChart_discriminant_ge P i
  have hAt := (hCompact i hi).2 hDet g (hg.trans_le (min_le_right ..)) L₀ hVac (hGuard 0).1 hRatio cL
  exact seedCarry_of_pinned_eq A band g cL V F₀ hfin hAt.choose hEq hAt.choose_spec.2.2.2.1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
