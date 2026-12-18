-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicUVRadiusFromSelectedScalarsOn
import TiltedIsing.Impl.RG.AtomicStoppedCouplingDiscOn

/-! # Cold containment for the UV radius on the native-response selection -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open scoped NNReal SchwartzMap

/-- The stopped quartic estimate on the witness puts its exact reference
coupling inside the common UV scalar disc. -/
theorem packet8_atomicUVRadiusSupply_of_p217SelectedScalars
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOn
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hScalars : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        (∀ J₁ J₂, (J₁, J₂) ∈ packet9FourierSupportedPairs cap →
          ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9UVScalarFun D g
            (packet9FourProfiles J₁ J₂) L) 0) ∧
        ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
          Packet9FourierSupportedIn cap J → Packet9PlaneUVLimit D g J) →
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) := by
  intro hSelected I hCaps hScalars
  apply packet8_atomicUVRadiusSupply_of_p217SelectedScalars_and_coupling hBulk hL hksw hPrinted _ hScalars
  intro F hF R hR
  have hQuartic : Packet8AtomicQuarticOn (I F hF) :=
    (hSelected F hF).choose_spec.2.2.2.2.1
  exact (packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn
    (I F hF) hQuartic hR (zero_lt_one : (0 : ℝ) < 1)).mono
    fun _ h hbase _ hβ hb _ _ hx => (h hbase _ hβ hb _ _ hx).1

end TiltedIsing.Impl.RG.Weak51
