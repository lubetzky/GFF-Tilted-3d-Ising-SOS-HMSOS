-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtKinetic
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedAuxiliaryBudgets
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumGuard
import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedSeedOrder

/-! # Conditional assembly of the shared recurrence on the leaf member -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The restored ordinary contact mass at the evaluation period of a fixed
window. The two ratios come from the window history. -/
@[expose] noncomputable def P267RunningContactsBoundAt
    (w : Window) (g κ ρ S : ℝ) (hS : 0 < S) (j : ℕ)
    (V : ∀ y : SectorWord 0, VM y.1 0) (cap : ℝ≥0∞) : Prop :=
  let T := packet7InitialRadius w.D / 2 * S
  let R := ((2 : ℝ)^j)⁻¹
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hS
  let U := finiteWindowOrdinaryAsPlaneWords V
  let z := zAt w g j
  let z' := zAt w g (j+1)
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let term (l : NativePositionLocalLabel 0) (k : Σ r, FiniteWindowGroupedCutIndex r) :=
    let K := finiteWindowGroupedCut k.2.1 k.2.2
    nativePositionContactAmplitude
      (K.trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2) (nativePositionSourceDegree_le 0))
      (nativePositionTrimGeometryT T R hR) K.colors (1 + z')
      (finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j S) U k.2) l
  let labels := nativePositionLocalWordLabels
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  (∀ l, Summable (fun k => ‖term l k‖)) ∧
  nativeJetFamilyMass (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
    (fun l => VectorMeasure.dirac 0 ((∑' k, term l k) - finiteWindowKineticContacts z' 0 l)) ≤ cap

/-- The ordinary rows supply the order read at positive depth. The limit
and small absolute price are on the same signed retained cuts. -/
theorem p267Step_of_rowsAt_and_signedCutLimits (w : Window) (g κ ρ : ℝ) (j : ℕ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {t : ℝ≥0∞} (ht : t + t < ⊤)
    (V : ℝ → ∀ y : SectorWord 0, VM y.1 0)
    (hRows : ∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S, RowsAt w g κ ρ j S hS t t (V S))
    (hScalar : ∀ᶠ S : ℝ in atTop, scalarPart (ordinary w g j S) = 0)
    (hVac : VacLog w g j)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
    (hSmall : (∑' p, E p) ≤ ENNReal.ofReal ((packet7C3Parameters w.D).sqrtDisc / 201)) :
    let read (S : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      if hS : 0 < S then
        finiteWindowGroupedKineticTerm ⟨w.D,S,hS,w.M⟩ (zAt w g j) j
          (finiteWindowOrdinaryAsPlaneWords (V S)) p
      else 0
    (∀ᶠ S : ℝ in atTop, ∀ p, ‖read S p‖ₑ ≤ E p) →
    (∀ p, Tendsto (fun S => read S p) atTop (𝓝 (v p))) → P267Step w g j := by
  intro read hBound hLim
  have hE := hSmall.trans_lt ENNReal.ofReal_lt_top
  apply p267Step_of_groupedCutLimits w g j read v E hSmall hScalar hVac ?_ hBound hLim
  filter_upwards [hRows, hBound, eventually_ge_atTop ((2 * Real.pi /
    packet7InitialRadius w.D) * 2^j)] with S hS hPrice hSize
  obtain ⟨hS, hRows⟩ := hS
  have hPrice' := fun p => by
    simpa only [read, dite_eq_left hS] using hPrice p
  simpa only [read, dite_eq_left hS] using
    rowsAt_levelOrder_hasSum_of_cutPrice w g κ ρ S hκ hρ hS j hSize t t ht (V S)
      hRows E hE hPrice'

/-- The leaf's selected member satisfies the shared recurrence given the
running contact bound, ordinary tables, signed auxiliary limits, and
fixed-depth passages. Both ranges use the same ordinary step. -/
theorem p267SharedRecurrence_on_leaf_of_rowsAt_and_limits
    {F : Family} {hF : Admissible F}
    (P₈ : Packet10SectorLawStoppedProducerInputsForP8On F hF) :
    ∃ κ₀ > 0, ∃ ρmin > 0, ∀ κ ρ C : ℝ, 0 < κ → κ ≤ κ₀ → ρmin ≤ ρ → 0 ≤ C →
    ∃ d₀ > 0, ∀ (d cap : ℝ), 0 < d → d ≤ d₀ → 0 < cap →
    ∀ (V : Window → ℝ → ℕ → ℝ → ∀ y : SectorWord 0, VM y.1 0)
    (Z : (P₈.weights.weights × DressedSourceParameter P₈.hRun.selection.s.val
      P₈.hRun.selection.b) → ℝ → ℕ → ℝ → ℂ),
    let P := P₈.hRun.selection.P
    let beforeStop (i : P₈.weights.weights × DressedSourceParameter
        P₈.hRun.selection.s.val P₈.hRun.selection.b) (Q : Window → ℕ → Prop) :=
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∀ j, 0 < j → j < jointStop w → Q w j
    let t (g : ℝ) := ENNReal.ofReal (C*|g|)
    ∀
    (hRunningContactBound : ∀ i g, |g| < d → beforeStop i (fun w j =>
      (∀ k, 0 < k → k < j →
        P267RunningContactsBoundAt w g κ ρ w.L w.pos k (V w g k w.L) (t g)) ∧
      ∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S, ∀ k, 0 < k → k < j →
        P267RunningContactsBoundAt w g κ ρ S hS k (V w g k S) (t g)))
    (hJointStopRows : ∀ i g, |g| < d → beforeStop i (fun w j =>
      (∀ k, 0 < k → k < j →
        P267RunningContactsBoundAt w g κ ρ w.L w.pos k (V w g k w.L) (t g)) →
      (∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S, ∀ k, 0 < k → k < j →
        P267RunningContactsBoundAt w g κ ρ S hS k (V w g k S) (t g)) →
      RowsAt w g κ ρ j w.L w.pos (t g) (t g) (V w g j w.L) ∧
      ∃ e : PlaneInputIndex → ℝ≥0∞, (∀ p, e p < ⊤) ∧
        (∑' p, envelopeActivity ρ 1 j e p) ≤ t g ∧
        ∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S,
          RowsAt w g κ ρ j S hS (t g) (t g) (V w g j S) ∧
          ∀ p, WordMassAt w κ j S hS (V w g j S) p ≤ e p))
    (hSignedAuxiliaryContactLimit : ∀ i g, |g| < d → beforeStop i (fun w j =>
      let read (S : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
        if hS : 0 < S then
          finiteWindowGroupedKineticTerm ⟨w.D,S,hS,w.M⟩ (zAt w g j) j
            (finiteWindowOrdinaryAsPlaneWords (V w g j S)) p
        else 0
      ∃ v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ, ∀ p, Tendsto (fun S => read S p) atTop (𝓝 (v p))))
    (hRatioCutoff : ∀ i g, |g| < d → ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun M : ℕ => zAt ⟨packet7C3SelectedChart P i,L,hL,M⟩ g j) atTop (𝓝 (Z i g j L)))
    (hRatioPeriod : ∀ i g, |g| < d → ∀ j,
      Tendsto (Z i g j) atTop (𝓝 (nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j)))
    (hSignedOccurrences : ∀ i g, |g| < d →
      P267OccurrenceRows (packet7C3SelectedChart P i) g cap (Z i g)),
      P267SharedRecurrence P := by
  obtain ⟨κ₀, hκ₀, ρmin, hρmin, hBudgets⟩ :=
    selected_p267AuxiliaryBudgets_of_rowsAt_wordEnvelope P₈.hRun.selection.P
  refine ⟨κ₀, hκ₀, ρmin, hρmin, ?_⟩
  intro κ ρ C hκ hκ₀' hρmin' hC
  obtain ⟨d₀, hd₀, hSmallBudgets⟩ := hBudgets κ ρ C hκ hκ₀' hρmin' hC
  obtain ⟨dSeed, hdSeed, hSeedOrder⟩ := selected_p267SeedStep_on_disc P₈.hRun.selection.P
  refine ⟨min d₀ dSeed, lt_min hd₀ hdSeed, ?_⟩
  intro d cap hd hdDisc hcap V Z P beforeStop t hRunningContactBound hJointStopRows
    hSignedAuxiliaryContactLimit hRatioCutoff hRatioPeriod hSignedOccurrences
  refine ⟨d, hd, cap, hcap, ?_⟩
  intro i g hg D
  have hStop : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      ∀ j < jointStop ⟨D,L,hL,M⟩, P267Step ⟨D,L,hL,M⟩ g j := by
    filter_upwards [hRunningContactBound i g hg, hJointStopRows i g hg,
      hSignedAuxiliaryContactLimit i g hg,
      hSeedOrder i g (hg.trans_le (hdDisc.trans (min_le_right _ _)))] with L hContact hRows hLimit hSeed
    intro hL
    filter_upwards [hContact hL, hRows hL, hLimit hL, hSeed hL]
      with M hContact hRows hLimit hSeed
    let w : Window := ⟨D,L,hL,M⟩
    intro j
    induction j with
    | zero => exact fun _ => hSeed
    | succ j ih =>
      intro hj
      have hPrev : P267Step w g j := ih ((Nat.lt_succ_self j).trans hj)
      have hz : ‖zAt w g (j+1)‖ ≤ 1/2 :=
        (finiteWindow_kineticSuccessor_of_p267Step hPrev).2.1.trans (by norm_num)
      have hScalar : ∀ᶠ S : ℝ in atTop, scalarPart (ordinary w g (j+1) S) = 0 := by
        filter_upwards [hPrev.1, hPrev.2.1] with S hS hLog
        exact (finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g S j hS hLog).2
      have hj₀ := Nat.succ_pos j
      obtain ⟨hPhysicalContact, hAuxContact⟩ := hContact _ hj₀ hj
      obtain ⟨_, e, he, heAct, hAuxRows⟩ := hRows _ hj₀ hj hPhysicalContact hAuxContact
      obtain ⟨v, hv⟩ := hLimit _ hj₀ hj
      obtain ⟨hVac, E, hSmall, hBound⟩ := hSmallBudgets i g L hL M (j+1)
        (hg.trans_le (hdDisc.trans (min_le_left _ _))) hz hScalar (V w g (j+1)) e he heAct hAuxRows
      refine p267Step_of_rowsAt_and_signedCutLimits w g κ ρ (j+1) hκ.le (hρmin.trans_le hρmin')
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
        (V w g (j+1)) (hAuxRows.mono fun S ⟨hS, hSRows, _⟩ => ⟨hS, hSRows⟩)
        hScalar hVac v E hSmall ?_ hv
      exact hBound.mono fun S ⟨hS, hSBound⟩ p => by
        simpa only [dite_eq_left hS] using hSBound p
  refine ⟨Z i g, hSignedOccurrences i g hg, hRatioPeriod i g hg, ?_, hStop⟩
  intro H
  have hCut : ∀ᶠ L : ℝ in atTop, ∀ j ∈ Finset.range (H+1), ∀ hL : 0 < L,
      Tendsto (fun M : ℕ => zAt ⟨D,L,hL,M⟩ g j) atTop (𝓝 (Z i g j L)) :=
    (eventually_all_finset _).2 fun j _ => hRatioCutoff i g hg j
  filter_upwards [hCut, hStop, packet8_fixedShell_eventually_lt_jointStop D H]
    with L hCut hStep hDepth
  intro hL
  exact ⟨fun j hj => hCut j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hL,
    (hStep hL).mono fun M hM j hj => hM j (hj.trans (hDepth hL M))⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
