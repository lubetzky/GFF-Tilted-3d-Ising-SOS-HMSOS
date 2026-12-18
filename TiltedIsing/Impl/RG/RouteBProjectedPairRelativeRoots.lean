-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairRootSmearing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumDistinctFieldEnvelope

/-! # Absolute relative roots of the ordered pair field -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Filter
open scoped Topology

/-- Extract the full relative-anchor sum at a fixed receiving jet word
from the relative field-root bound. The subgroup is the entire displacement
lattice, so the estimate includes all positions of the second label. -/
theorem packet8RouteB_orderedPair_relativeRoots_of_inputReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ t x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1 / 8) (ht : 0 < t) (hsmall : 2 * (Ci / Cg) * x < 1)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (hAs : Summable A) (hAx : (∑' k, A k) ≤ x)
    (U : SourceWord → Raw)
    (hCov : PhysicalT2SourceCovariant p U)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow U typ κ ρ s))
    (hInput : ∀ {m : ℕ} (typ : Fin m → Fin 3) k,
      let child := correctionRelativeSourceMass U (0 : Fin (k + 2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s) ^ (k + 2) / s ^ 2) * (∑' z, child z) ≤ t⁻¹ ^ m * A k)
    (c : Fin 2 → Fin 3) (k : ℕ) (a : Fin (k + 2) → JetLeg) :
    Summable (fun z : Pt × (OrderedFieldRoot × (Fin (k + 2) → Pt)) =>
      ‖orderedFieldRoot g U [(0,c 0),(z.1,c 1)] z.2.1 (k + 2) a z.2.2‖) := by
  have hTranslate (v : Pt) w n a z :
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j + v)‖ =
        ‖U w n a z‖ :=
    hCov.norm_translate v w n a z
  have hRoots := (allWord_relativeFieldRoots_mass_le_of_inputReserve G hCi hCg hρ hτ ht hsmall
    A hA hAs hAx U hTranslate hInput c k).1
  let e : CoefficientRgEdge := (0,c 0)
  let f : CoefficientRgEdge := (0,c 1)
  let Γ : AddSubgroup Pt := ⊤
  have hTypes : (![e.2, f.2] : Fin 2 → Fin 3) = c := by
    funext i
    fin_cases i <;> rfl
  have hMajor := (twoSourceEmitted_relativeRoots_mass_le g U hTranslate (0 : Fin (k + 2)) a
    Γ e f hκ G.scale_pos (by simpa only [hTypes] using hRoots)).2.1
  let Y := {y : CoefficientRgEdge // y.2 = f.2 ∧ anchor y - anchor f ∈ Γ}
  let J := (OrderedFieldRoot × Y) × (Fin (k + 2) → Pt)
  let pack (z : Pt × (OrderedFieldRoot × (Fin (k + 2) → Pt))) : J :=
    ((z.2.1, ⟨(z.1,c 1),rfl,AddSubgroup.mem_top _⟩),z.2.2)
  have hPack : Function.Injective pack := by
    intro u v h
    exact Prod.ext (congrArg (fun z : J => z.1.2.val.1) h)
      (Prod.ext (congrArg (fun z : J => z.1.1) h) (congrArg (fun z : J => z.2) h))
  refine (hMajor.comp_injective hPack).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro z
  change ‖orderedFieldRoot g U [(0,c 0),(z.1,c 1)] z.2.1 (k + 2) a z.2.2‖ ≤
    vacuumPlanarCorrectionRootEnvelope g U [(0,c 0),(z.1,c 1)] (k + 2) a z.2.2 z.2.1
  exact (allWord_orderedFieldRoot_limit_of_relativeSectors G hρ
    (l := pure ()) (fun _ => U) U U hTranslate hSector (fun _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => tendsto_const_nhds)
    _ _ a z.2.2 z.2.1).1 ()

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
