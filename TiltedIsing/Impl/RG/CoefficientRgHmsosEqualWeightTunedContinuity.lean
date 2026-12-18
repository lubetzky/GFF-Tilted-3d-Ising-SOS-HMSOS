-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedHistory
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! # The compact graph of the tuned causal histories -/

public section

namespace TiltedIsing.Impl.RG

/-- A weighted coordinate at one scale, in the order of the history
norm. The mass, slope and quartic increment are all retained. -/
abbrev CoefficientRgHistoryEntry :=
  CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2) × ℝ

/-- The history ball with its product topology on the weighted entries.
This is the compact topology used for the moving-data limit. -/
abbrev CoefficientRgHistoryCoordinateBall (r : ℝ) :=
  {u : ℕ → CoefficientRgHistoryEntry //
    u ∈ Set.univ.pi fun _ => Metric.closedBall (0 : CoefficientRgHistoryEntry) r}

private theorem historyEntry_le (x : SourceCriticalCoordinates) (j : ℕ) :
    ‖((x.1 j, x.2.1 j, x.2.2 j) : CoefficientRgHistoryEntry)‖ ≤ ‖x‖ := by
  exact max_le_max
    (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j)
    (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero x.2.1 j)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x.2.2 j))

/-- Each entry is bounded by the radius of the coordinate ball. -/
theorem coefficientRgHistoryCoordinateBall_entry_le {r : ℝ} (u : CoefficientRgHistoryCoordinateBall r)
    (j : ℕ) : ‖u.val j‖ ≤ r := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using u.property j (Set.mem_univ j)

/-- The compact coordinate ball represents the same bounded histories
as the closed Banach ball, with the same radius. -/
@[expose] def coefficientRgHistoryOfCoordinateBall {r : ℝ}
    (u : CoefficientRgHistoryCoordinateBall r) : SourceCriticalCoordinates := by
  refine (⟨fun j => (u.val j).1, memℓp_infty ⟨r, ?_⟩⟩,
    ⟨fun j => (u.val j).2.1, memℓp_infty ⟨r, ?_⟩⟩,
    ⟨fun j => (u.val j).2.2, memℓp_infty ⟨r, ?_⟩⟩)
  all_goals rintro _ ⟨j, rfl⟩
  · exact (norm_fst_le _).trans (coefficientRgHistoryCoordinateBall_entry_le u j)
  · exact ((norm_fst_le _).trans (norm_snd_le _)).trans (coefficientRgHistoryCoordinateBall_entry_le u j)
  · exact ((norm_snd_le _).trans (norm_snd_le _)).trans (coefficientRgHistoryCoordinateBall_entry_le u j)

private theorem historyOfCoordinateBall_norm_le {r : ℝ}
    (u : CoefficientRgHistoryCoordinateBall r) : ‖coefficientRgHistoryOfCoordinateBall u‖ ≤ r := by
  change max _ (max _ _) ≤ _
  refine max_le (lp.norm_le_of_forall_le' r fun j => ?_)
    (max_le (lp.norm_le_of_forall_le' r fun j => ?_) (lp.norm_le_of_forall_le' r fun j => ?_))
  · exact (norm_fst_le _).trans (coefficientRgHistoryCoordinateBall_entry_le u j)
  · exact ((norm_fst_le _).trans (norm_snd_le _)).trans (coefficientRgHistoryCoordinateBall_entry_le u j)
  · exact ((norm_snd_le _).trans (norm_snd_le _)).trans (coefficientRgHistoryCoordinateBall_entry_le u j)

private theorem historyQuadratic_continuous {r : ℝ} (j : ℕ) :
    Continuous (fun u : CoefficientRgHistoryCoordinateBall r =>
      criticalHistoryQuadratic (coefficientRgHistoryOfCoordinateBall u) j) := by
  have h := (continuous_apply j).comp
    (continuous_subtype_val : Continuous (fun u : CoefficientRgHistoryCoordinateBall r => u.val))
  have hk : Continuous (fun _ : CoefficientRgHistoryCoordinateBall r => criticalTailRatio ^ j) :=
    continuous_const
  exact (hk.smul h.fst).prodMk (hk.smul h.snd.fst)

/-- Joint continuity of each physical beta on the compact coordinate
ball suffices for continuity of the tuned jets. The graph is cut out
by reality and the causal forward equations at every finite scale
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgTunedQuadratic_continuous_of_betaContinuity
    {Y : Type*} [TopologicalSpace Y] {r : ℝ}
    (t : Y → ℝ) (B : Y → SourceCriticalHistory → ℕ → JetLocalCoefficients)
    (x : Y → SourceCriticalCoordinates)
    (hx : ∀ y, ‖x y‖ ≤ r)
    (hreal : ∀ y, SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates (t y) (x y)))
    (hstep : ∀ y, SourceCriticalForwardStep (B y) (sourceCriticalHistoryOfCoordinates (t y) (x y)))
    (huniq : ∀ y z, ‖z‖ ≤ r →
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates (t y) z) →
      SourceCriticalForwardStep (B y) (sourceCriticalHistoryOfCoordinates (t y) z) → z = x y)
    (hB : ∀ j, Continuous (fun p : Y × CoefficientRgHistoryCoordinateBall r =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (B p.1
        (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgHistoryOfCoordinateBall p.2)) j)))) :
    ∀ j, Continuous (fun y => criticalHistoryQuadratic (x y) j) := by
  let U := CoefficientRgHistoryCoordinateBall r
  let : CompactSpace U := isCompact_iff_compactSpace.mp
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  let u (y : Y) : U := ⟨fun j => ((x y).1 j, (x y).2.1 j, (x y).2.2 j), by
    intro j _
    simpa only [Metric.mem_closedBall, dist_zero_right] using (historyEntry_le (x y) j).trans (hx y)⟩
  have hu (y : Y) : coefficientRgHistoryOfCoordinateBall (u y) = x y := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Prod.ext <;> apply Subtype.ext <;> rfl
  let E (p : Y × U) (j : ℕ) := p.2.val j
  let Q (p : Y × U) (j : ℕ) := criticalHistoryQuadratic (coefficientRgHistoryOfCoordinateBall p.2) j
  let F (p : Y × U) (j : ℕ) := sourceCriticalForcingCoordinate
    (jetFlowLocalEncode (B p.1 (sourceCriticalHistoryOfCoordinates (t p.1)
      (coefficientRgHistoryOfCoordinateBall p.2)) j))
  let eqs (p : Y × U) (j : ℕ) : Prop :=
    (sourceCriticalMassConj (E p j).1 = (E p j).1 ∧
      sourceCriticalSlopeConj (E p j).2.1 = (E p j).2.1) ∧
    ((Q p (j + 1)).1 = (2 : ℝ) • (Q p j).1 + (F p j).1 ∧
      (Q p (j + 1)).2 = (Q p j).2 + (F p j).2.1 ∧
      criticalTailRatio ^ j * (E p j).2.2 = (F p j).2.2)
  have hiff (p : Y × U) : (∀ j, eqs p j) ↔
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates (t p.1)
        (coefficientRgHistoryOfCoordinateBall p.2)) ∧
      SourceCriticalForwardStep (B p.1) (sourceCriticalHistoryOfCoordinates (t p.1)
        (coefficientRgHistoryOfCoordinateBall p.2)) := by
    rw [sourceCriticalHistoryReal_iff_coordinates]
    constructor
    · intro hp
      refine ⟨⟨fun j => (hp j).1.1, fun j => (hp j).1.2⟩, fun j => ?_⟩
      refine ⟨(hp j).2.1, (hp j).2.2.1, ?_⟩
      exact (criticalHistoryQuartic_step _ _ j).trans (hp j).2.2.2
    · rintro ⟨hr, hs⟩ j
      refine ⟨⟨hr.1 j, hr.2 j⟩, (hs j).1, (hs j).2.1, ?_⟩
      exact (criticalHistoryQuartic_step _ _ j).symm.trans (hs j).2.2
  have hgraph : u.graph = ⋂ j, {p | eqs p j} := by
    ext p
    change u p.1 = p.2 ↔ _
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, hiff]
    constructor
    · intro h
      have hrep : coefficientRgHistoryOfCoordinateBall p.2 = x p.1 := h ▸ hu p.1
      rw [hrep]
      exact ⟨hreal _, hstep _⟩
    · rintro ⟨hr, hf⟩
      have hrep := huniq p.1 _ (historyOfCoordinateBall_norm_le p.2) hr hf
      apply Subtype.ext
      funext j
      exact (congrArg (fun z : SourceCriticalCoordinates => (z.1 j, z.2.1 j, z.2.2 j)) hrep).symm
  have hE (j : ℕ) : Continuous (fun p : Y × U => E p j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have hQ (j : ℕ) : Continuous (fun p : Y × U => Q p j) :=
    (historyQuadratic_continuous j).comp continuous_snd
  have htwo : Continuous (fun _ : Y × U => (2 : ℝ)) := continuous_const
  have hclosed (j : ℕ) : IsClosed {p : Y × U | eqs p j} :=
    ((isClosed_eq (sourceCriticalMassConj.continuous.comp (hE j).fst) (hE j).fst).inter
      (isClosed_eq (sourceCriticalSlopeConj.continuous.comp (hE j).snd.fst) (hE j).snd.fst)).inter
      ((isClosed_eq (hQ (j + 1)).fst ((htwo.smul (hQ j).fst).add (hB j).fst)).inter
        ((isClosed_eq (hQ (j + 1)).snd ((hQ j).snd.add (hB j).snd.fst)).inter
          (isClosed_eq (continuous_const.mul (hE j).snd.snd) (hB j).snd.snd)))
  have hcu : Continuous u :=
    continuous_of_isClosed_graph (hgraph ▸ isClosed_iInter hclosed)
  intro j
  exact ((historyQuadratic_continuous j).comp hcu).congr (fun y => by rw [Function.comp_apply, hu])

/-- On the signed moving endpoint, a common two-history estimate at
the indicated radius and finite-coordinate continuity of the causal
force supply the tuned-chart inputs to the physical matching theorem.
The bound on the initial quadratic coordinate has a constant chosen
before the temperature amplitude (Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgHmsosTunedChart_of_twoHistoryAtRate_and_betaContinuity
    {C : ℝ} (hC : 0 < C) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
      ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ B : ℝ, 0 < B ∧ R ≤ B ∧
      ∀ {s b d : ℝ}
        (D : DressedSourceParameter s b → AdaptedInfraredCutoffData)
        (U : ∀ y, JetKernel (D y).shell.p),
        0 < d → B * d ≤ η →
        (∀ y, (D y).shell.dStar.val = s) → s / 2 ≤ η →
        (∀ y, (U y).PhysicalReal) →
        (∀ y, |((U y).localReadout (s / 2)).quartic.re| ≤ T * d) →
        (∀ y,
          SourceCausalCriticalTwoHistory (D y) (U y)
            (B * d) (c * (B * d)) (R * d) C) →
        (∀ j, Continuous (fun p :
          DressedSourceParameter s b × CoefficientRgHistoryCoordinateBall (c * (B * d)) =>
          let t := ((U p.1).localReadout (s / 2)).quartic.re
          let H := sourceCriticalHistoryOfCoordinates t (coefficientRgHistoryOfCoordinateBall p.2)
          sourceCriticalForcingCoordinate (jetFlowLocalEncode
            (sourceSampledCausalCriticalBeta (D p.1) (U p.1) H j)))) →
        ∃ x, CoefficientRgHmsosTunedChartAt D U x (c * B) d ∧
          ∀ y, ‖x y‖ ≤ c * (B * d) := by
  obtain ⟨c, η, hc, hη, he⟩ := coefficientRgHmsosTunedCoordinates_of_twoHistoryAtRate hC
  refine ⟨c, η, hc, hη, fun R T hR hT => ?_⟩
  obtain ⟨B, hB, hRB, hX⟩ := he R T hR hT
  refine ⟨B, hB, hRB, ?_⟩
  intro s b d D U hd hdη hscale hs hreal ht hb hcont
  obtain ⟨x, hx⟩ := hX D U hd hdη hscale hs hreal ht hb
  have hq := coefficientRgTunedQuadratic_continuous_of_betaContinuity
    (fun y => ((U y).localReadout (s / 2)).quartic.re)
    (fun y =>
      sourceSampledCausalCriticalBeta (D y) (U y))
    x (fun y => (hx y).1) (fun y => (hx y).2.1) (fun y => (hx y).2.2.1)
    (fun y => (hx y).2.2.2.1) hcont
  exact ⟨x, ⟨fun y => ⟨(hx y).2.1, (hx y).2.2.1⟩, hq 0, fun y => (hx y).2.2.2.2⟩,
    fun y => (hx y).1⟩

end TiltedIsing.Impl.RG
