-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardCenteredGrouping
import TiltedIsing.Impl.RG.DensityWardGroupedOrdinaryLimit
import TiltedIsing.Impl.Reference.PlanePureScalarReadout

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock
open Weak51.WardMerger

/-- On the retained selection the signed ordinary plane table has a
spatial reserve. Its moving torus table both reads the exact masked
ordinary input and converges in the receiving mass on the same disc. -/
theorem selectedWardGroupedOrdinaryLimit_of_retainedCaps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hR0 : s.val ≤
      (packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted).choose_spec.2.choose)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (θ ε κCap ρMin : ℝ) (hθ : 0 < θ) (hε : 0 < ε) (hκCap : 0 < κCap) :
    ∃ d κ ρ η B : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ κCap ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ 0 < η ∧ 0 < B ∧
      ∀ i, let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T (L : ℝ) := c/2*L
        let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
        let dirs (q : SectorWord 0) := selectedPlaneDirections ∘ q.2.1
        let a := (2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ
        ∃ E : SelectedScalarInputWord → ℝ≥0∞,
          (∑' q, E q) < ⊤ ∧ ENNReal.ofReal θ * (∑' q, E q) ≤ ENNReal.ofReal ε ∧
          (∀ g ∈ ball (0 : ℂ) d, ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, nativeReceivingVacuum D g L j ≠ 0) ∧
          ∀ g ∈ ball (0 : ℂ) d, ∀ j,
            ∃ (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
              nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) a (R j) (R j) dirs v ≤
                ENNReal.ofReal (B*‖g‖) ∧
              Tendsto (fun L => nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (T L) κ ρ (R j) (R j)
                dirs (u L - v)) atTop (𝓝 0) ∧
              ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
                let w : Window := ⟨D,L,hL,0⟩
                let Q := nativeReceivingLowModeProjection c L j
                let X := nativePositionTorusTrackTarget D g 1 0 j L 0
                let row := wardGroupedOrdinaryHistoryWord (u L)
                letI : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
                  (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
                (∀ k, HasSum (fun q => (basis _).coord k (Q (earlierJoinEval w Fin.elim0 (row q))))
                  ((basis _).coord k (Q X))) ∧
                ∀ q, nativeJetMass (T L) κ ρ (R j) (R j) (row q).dirs (row q).measure ≤ E q := by
  classical
  obtain ⟨d, κ, ρ, η, B, hd, hκ, hκcap, hρ, hρmin, hη, hB, hGrouped⟩ :=
    selectedWardCenteredGrouping_of_retainedCaps P hsupport hPrinted hR0 hVacCap
      θ ε κCap ρMin hθ hε hκCap
  refine ⟨d, κ, ρ, η, B, hd, hκ, hκcap, hρ, hρmin, hη, hB, ?_⟩
  intro i D c T R dirs a
  obtain ⟨U, V, E, hE, hActivity, hRatio, hVac, hCompare, hRows⟩ := hGrouped i
  refine ⟨E, hE, hActivity, hRatio, hVac, ?_⟩
  intro g hg j
  let base := nativePositionOrdinaryTrackSeedLabels
  let labels := (nativePositionTrackLabels base j).2
  let Uj L := nativePositionTorusTrack base D g 0 (U g) j L
  let Vj := wardOrdinarySignedPlaneTrack base D g (V g) j
  let hDirs := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
  let label (l : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
    let p := nativePositionGroupedWordIndex labels hDirs l
    ⟨p.1.val,p.2,Fin.elim0⟩
  let hTable (L : ℝ) (hL : 0 < L) (m : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
    let w : Window := ⟨D,L,hL,0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let X := nativePositionTorusTrackTarget D g 1 0 j L 0
    let row := wardGroupedOrdinaryHistoryWord m
    letI : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    (∀ q A, MeasurableSet A → HasSum (fun l : label ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) l.property) (Uj L 0 l.val)) A) (m q A)) ∧
    (∀ k, HasSum (fun q => (basis _).coord k (Q (earlierJoinEval w Fin.elim0 (row q))))
      ((basis _).coord k (Q X))) ∧
    ∀ q, nativeJetMass (T L) κ ρ (R j) (R j) (row q).dirs (row q).measure ≤ E q
  let u (L : ℝ) : ∀ q : SectorWord 0, VM q.1 0 :=
    if h : ∃ hL : 0 < L, ∃ m, hTable L hL m then h.choose_spec.choose else 0
  have hu : ∀ᶠ L in atTop, ∃ hL : 0 < L, hTable L hL (u L) := by
    filter_upwards [hRows j, eventually_gt_atTop (0 : ℝ)] with L hLRows hL
    have h : ∃ hL : 0 < L, ∃ m, hTable L hL m := ⟨hL, hLRows hL g hg⟩
    exact ⟨h.choose, by simpa only [u, dite_eq_left h] using h.choose_spec.choose_spec⟩
  have hRead := hu.mono fun _ ⟨_, h⟩ => (show _ ∧ _ from h).1
  obtain ⟨hMass, hRaw⟩ := hCompare g hg j
  have hWeight : ρ ≤ a := by
    have : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
    have hCard : (1 : ℝ) ≤ Fintype.card SelectedPlaneLeg := by exact_mod_cast Fintype.card_pos
    dsimp only [a]
    exact le_mul_of_one_le_left hρ.le (by linarith only [hCard])
  let : Countable ((nativePositionTrackLabels base j).1 0) := nativePositionOrdinaryTrackLabels_countable j 0
  obtain ⟨v, _, hPlane, hLimit⟩ := wardGroupedOrdinary_tendsto_of_rawComparison labels hDirs
    T (R j) κ (κ+η) ρ a (inv_pos.mpr (pow_pos zero_lt_two _)) hκ.le (add_nonneg hκ.le hη.le)
    hρ hWeight Uj Vj u hRead (hMass.trans_lt ENNReal.ofReal_lt_top) hRaw
  exact ⟨u, v, hPlane.trans hMass, hLimit, hu.mono fun _ ⟨_, h⟩ _ => h.2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
