-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRegularDisc
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledRegularConvergence
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledReservedRoots
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceChartBudget
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceFreeActivity
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceMarks
import Mathlib.Tactic

/-! # Uniform physical constants for the regular ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- Choose the patch packing, spatial rate, and source radius before
temperature and the individual weight. For the physical regular rows, the
two external inputs and a common pressure floor supply the interaction chart
budget. The free edge uses its two-slot cost, and the source geometry fixes
a torus threshold for each support. The regular torus series converges by
the rooted comparison and planar absolute summability (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularDisc_le_of_externalInputs_and_planarSummable
    [LinearOrder FieldOccurrence] (F : RGAdmissible (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀) :
    let a := min F.cstar (18 * F.shapeConstant)⁻¹
    ∃ (L : ℕ+) (packing : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching)
      (c κ η r : ℝ) (N : Finset CoefficientRgEdge → ℕ),
      0 < c ∧ 0 < κ ∧ 0 < η ∧ 0 < r ∧
      ∀ᶠ β in atTop,
      ∀ (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (T : RGTorusShape) (hT : T ∈ F.tori)
        (cut : TorusFirstStepCutoff), pressure ≤ freeDimerPressure cut.cutoff.weights →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (fast : DressedDispersionSourceFastFamily), LastModeMovingFastBounds fast a₀ C₀ Cfast →
      ∀ (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar),
        (sourceFastSetup fast z).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (D : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) C),
        D.weights = cut.cutoff.weights →
        (∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement fast z x) →
      ∀ (sites : ℕ ≃ HexCoord) (E : Finset CoefficientRgEdge), N E ≤ (T.scale : ℕ) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r →
        let w := cut.cutoff.weights
        let regular := hmsosSampledUVRegularTorusSet T E a
        let torus (A : CoefficientRgFiniteSource E) (i : HmsosSampledUVTorusTuple T E) :=
          (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
            hmsosSampledUVTupleSource i.2 0) *
            hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅
        let plane (A : CoefficientRgFiniteSource E)
            (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :=
          hmsosMovingFirstStepSourceSummand Q D L (packing w) sites z E A ∅ i
        (∀ A, ‖A‖ ≤ ρ → Summable (fun i => ‖plane A i‖)) →
        ∀ A, ‖A‖ ≤ ρ →
          Summable (fun i : regular => ‖torus A i.val‖) ∧
          Summable (fun i => ‖plane A i‖) ∧
          ‖(∑' i : regular, torus A i.val) -
            ∑' i : {j : hmsosSampledUVEmbeddedPlanarSet T E // j.val ∈ hmsosSampledUVSmallPlanarSet T E a},
              plane A i.val.val‖ ≤ κ * (((E.card : ℝ) / η + 2) * E.card) *
                Real.exp (-c * Real.sqrt (T.scale : ℝ)) := by
  intro a
  let c₀ := Real.sqrt (pressure / 16)
  let B₀ := max 1 (max (3 * C.ordinaryMass) (3 * (Cfast + 1)) / c₀)
  let s := min a₀ (min (C.rowExponent / 2) (pressure / 128))
  let η := pressure / 64
  let κ := C₀ * (2 / η ^ 2) + 1
  let c := s / Real.sqrt (6 * F.shapeConstant)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hs : 0 < s := lt_min ha₀ (lt_min (by positivity [C.rowExponent_pos]) (by positivity))
  have hsa : s ≤ a₀ := min_le_left _ _
  have hsexp : 2 * s ≤ C.rowExponent := by
    linarith only [(min_le_right a₀ (min (C.rowExponent / 2) (pressure / 128))).trans (min_le_left _ _)]
  have hsp : s ≤ pressure / 128 := (min_le_right _ _).trans (min_le_right _ _)
  have hc : 0 < c := div_pos hs (by positivity [F.shapeConstant_pos])
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  obtain ⟨L, K₀, _, packing, hinteraction⟩ :=
    lastModeUV_regularInteractionBudget_uniform_of_pressureFloor F hexistence hparity pressure hp
      B₀ (le_max_left _ _)
  obtain ⟨Rfree, hRfree, hfree⟩ :=
    lastModeUV_freeEdgeBudget_le_saturated c₀ B₀ (2 * s + η) (le_max_left _ _)
  obtain ⟨r₀, hr₀, hroot⟩ := lastModeUV_regularReservedRoots_of_rowMass F K₀ pressure a
    C.rowMass Rfree hp (min_le_left _ _) C.rowMass_pos hRfree
  let r := min r₀ (pressure / 64)
  let planarEdges (E : Finset CoefficientRgEdge) :=
    E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
  choose Nmark hmark using fun E : Finset CoefficientRgEdge => lastModeUVSourceMarks_cutoff F (planarEdges E)
  obtain ⟨Nshape, hNshape⟩ := exists_nat_gt (18 * F.shapeConstant)
  let N (E : Finset CoefficientRgEdge) := max Nshape (Nmark E)
  refine ⟨L, packing, c, κ, η, r, N, hc, hκ, hη, lt_min hr₀ (by positivity), ?_⟩
  filter_upwards [hinteraction, hroot] with β hinteraction hroot
  intro hβ ξ hξ Q T hT cut hpw y hy₀ hy₁ hy₂ fast hfast z hbare D hw hkernel sites E hN ρ hρ hρr
    w regular torus plane hplane
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · change ‖y 0‖ = 1
      rw [hy₀, norm_one]
    · exact hy₁
    · exact hy₂
  have hN' : 18 * F.shapeConstant < (T.scale : ℝ) :=
    hNshape.trans_le (by exact_mod_cast (le_max_left Nshape (Nmark E)).trans hN)
  obtain ⟨hdist, hproj⟩ := hmark E T hT ((le_max_right _ _).trans hN)
  have hreserve : 2 * s + η + ρ ≤ pressure / 16 := by
    have hρp := hρr.trans (min_le_right r₀ (pressure / 64))
    dsimp only [η] at *
    linarith only [hsp, hρp, hp]
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let base := lastModeUV_regularInteractionActivity Q hT K₀ pressure a (min_le_left _ _)
  let activity := torusFirstTreesCombinedActivity (F := S) w y (fun _ => (ρ : ℂ))
    (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))‖ * base P)
    (ENNReal.ofReal (Rfree ^ 2))
  let mode := lastModeUVModeSupportEquiv T
  let edge x u := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T) (mode x) (mode u)
  have hroot' := hroot hβ ξ hξ Q T hT S w y hy ρ hρ (hρr.trans (min_le_left _ _)) D le_rfl
  have hlocal :=
    hmsosSampledUVRegularFibreMass_of_reservedCanonicalActivities Q hT cut y hy₀ hy₁ hy₂ fast z hbare hfast
      D hw hkernel L (packing w) sites E ρ a s c₀ η hρ le_rfl hN' hs hsa hsexp hc₀ hη K₀ pressure Rfree
      hdist hproj hplane
      (fun P hi hsize => hinteraction hβ ξ hξ Q w hpw hT P hi hsize y hy₀ hy₁ hy₂ (2 * s + η) ρ hreserve)
      (fun e hi u hu => hfree F hT hN' L (packing w) e hi w y hy₀ hy₁ hy₂ u ρ hu)
  have h := hmsosSampledUVRegularDisc_le_of_planarSummable_and_fibreMass
    Q hT w y fast z D L (packing w) sites E ρ a c κ 1 η hη hκ.le zero_le_one activity edge
    (fun x u => congrArg (2 * ·) ((lastMode_movingVacuumSupportEdge_bounds D _).1 (mode x) (mode u)))
    (by simpa only [ENNReal.ofReal_one] using hroot') hplane hlocal
  simpa only [one_mul] using h

end TiltedIsing.Impl.Transfer

end
