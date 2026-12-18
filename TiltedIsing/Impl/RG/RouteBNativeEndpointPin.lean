-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBEndpointPin
public import TiltedIsing.Impl.RG.RouteBNativeEndpointLaws
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly

/-! # The actual native corrected endpoint at the two Route B pins -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

/-- The actual corrected source descends to Item 5's simultaneous
translation law, including words with repeated edge occurrences. -/
theorem routeB_correctedSource_translation
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    SourceTranslation T.outer.shell.p (fun e => T.correctedSource (e.1 :: e.2)) :=
  T.routeB_correctedSource_translation_of_covariant
    (fun t e n a z => packet8NativeCorrectedSource_translate_intrinsic T e n a z t)

/-- The wide native endpoint mass is exactly the one- and two-source
coefficient sums at the origin with their original radius factors. -/
theorem routeB_correctedSource_mass_eq_first_two_origin
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (ell : ℂ)
    (κ : ℝ) {b s : ℝ} (hb₀ : 0 ≤ b) (hs : 0 < s) (ρ : ℝ) :
    let U := routeBSourceEndpoint ell (fun e => T.correctedSource (e.1 :: e.2))
    item5EndpointMass (Item5Expansion.positiveWords U) κ b s ρ =
      ∑ m ∈ Finset.range 2, ENNReal.ofReal (ρ ^ (m + 1)) *
        ∑' i : SourceJointIndex m 0,
          ENNReal.ofReal ‖sourceJointCoefficient κ b s (Item5Expansion.positiveWords U) i‖ :=
  routeBSourceEndpoint_mass_eq_first_two_origin_of_translation
    (D := physicalKernelChart T.outer false) T.routeB_correctedSource_translation ell κ hb₀ hs ρ

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
