-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrderedSourceMass
public import TiltedIsing.Impl.RG.RouteBReferenceSourceExteriorMass

/-! # Transfer ordered source mass to the actual Item 5 endpoint -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem routeB_jointSectorMass_le_of_norm_le (U V : SourceWord → Raw) (κ b s : ℝ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (n m : ℕ)
    (h : ∀ e a x, ‖U e n a x‖ ≤ ‖V e n a x‖) :
    jointSectorMass U κ b s n m ≤ jointSectorMass V κ b s n m := by
  unfold jointSectorMass
  refine iSup_mono fun u => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
  apply ENNReal.ofReal_le_ofReal
  gcongr
  exact h (List.ofFn e.val) a x

/-- The actual Taylor input pays the exterior average, the source
factorial, and the UV field divisor from its ordered endpoint mass. -/
theorem routeBPhaseZeroTaylorRun_initialMass_le_of_ordered
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (κ d ρ : ℝ) (hd : 0 ≤ d)
    (hq : ‖(1 + nativeStepRatio (physicalNativeShellChart A) g 0)⁻¹‖ ≤ 2) :
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    let U := routeBSourceEndpoint 1 (routeBReferencePhaseZeroOrderedSource G b g c W)
    let X := packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin
    item5EndpointMass (Item5Expansion.positiveWords X.initial) κ d s ρ ≤
      item5EndpointMass (Item5Expansion.positiveWords U) κ (2*d) s ρ := by
  classical
  intro G s W U X
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  let q := 1 + nativeStepRatio G g 0
  let F := Item5Expansion.positiveWords U
  unfold item5EndpointMass
  refine ENNReal.tsum_le_tsum fun m => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
  refine (routeB_jointSectorMass_le_of_norm_le _ (fun e =>
    sourceRGRawNormalize q (jetAntisymmetrize (F e))) κ d s hd hs.le n m ?_).trans
    ((routeB_jointSectorMass_normalize_le _ κ d s hd hs.le n m q hq).trans
      (routeB_jointSectorMass_antisymmetrize_le F κ (2*d) s (by positivity) hs.le n m))
  intro e a x
  cases e with
  | nil =>
    simp [F, Item5Expansion.positiveWords, jetAntisymmetrize, sourceRGRawNormalize]
  | cons e es =>
    have hFact : ‖(((e :: es).length.factorial : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (e :: es).length)
    simp only [F, U, X, packet8RouteBReferencePhaseZeroTaylorRun, routeBTaylorSeed,
      packet8RouteBReferencePhaseZeroRun, Item5Expansion.positiveWords]
    have hProject : routeBReferencePhaseZeroSource G b g c W (e,es) =
        jetAntisymmetrize (routeBSourceEndpoint 1
          (routeBReferencePhaseZeroOrderedSource G b g c W) (e,es)) := by
      funext f l y
      by_cases he : es.length ≤ 1 <;>
        simp [routeBReferencePhaseZeroSource, routeBSourceEndpoint, he, jetAntisymmetrize]
    rw [hProject, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hFact

end TiltedIsing.Impl.RG.Packet3
