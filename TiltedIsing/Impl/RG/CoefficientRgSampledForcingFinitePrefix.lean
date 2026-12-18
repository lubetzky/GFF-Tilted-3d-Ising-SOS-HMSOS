-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedTunedChart

/-! # Restrict continuous sampled forcing to the finite history prefix -/

public section

namespace TiltedIsing.Impl.RG

/-- Extend each prefix arising from the history ball by zero. Joint
forcing continuity on the ball then gives the finite-readout continuity
used by the sampled endpoint matching theorem. -/
theorem coefficientRgSampledForcing_finiteReadout_of_continuous
    {Y : Type*} [TopologicalSpace Y] {r : ℝ} (hr : 0 ≤ r)
    (D : Y → AdaptedInfraredCutoffData) (U : ∀ y, JetKernel (D y).shell.p) (t : Y → ℝ)
    (j : ℕ)
    (h : Continuous (fun p : Y × CoefficientRgHistoryCoordinateBall r =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (sourceSampledCausalCriticalBeta
        (D p.1) (U p.1) (sourceCriticalHistoryOfCoordinates (t p.1)
          (coefficientRgHistoryOfCoordinateBall p.2)) j)))) :
    let restrict : Y × CoefficientRgHistoryCoordinateBall r →
        Y × (Fin (j + 1) → CoefficientRgHistoryEntry) :=
      fun p => (p.1, fun i => p.2.val i.val)
    ContinuousOn (fun p : Y × (Fin (j + 1) → CoefficientRgHistoryEntry) =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (sourceSampledCausalCriticalBeta
        (D p.1) (U p.1) (sourceCriticalHistoryOfCoordinates (t p.1)
          (coefficientRgExtendHistoryEntries p.2)) j))) (Set.range restrict) := by
  intro restrict
  let extend (p : Set.range restrict) (k : ℕ) : CoefficientRgHistoryEntry :=
    if hk : k < j + 1 then p.val.2 ⟨k, hk⟩ else 0
  have hBound (p : Set.range restrict) (k : ℕ) : ‖extend p k‖ ≤ r := by
    obtain ⟨q, hq⟩ := p.property
    by_cases hk : k < j + 1
    · have hEntry := congrArg (fun v => v.2 ⟨k, hk⟩) hq
      exact (by simpa only [extend, dite_eq_left hk, ← hEntry] using
        coefficientRgHistoryCoordinateBall_entry_le q.2 k)
    · simpa only [extend, dite_eq_right hk, norm_zero] using hr
  let lift (p : Set.range restrict) : Y × CoefficientRgHistoryCoordinateBall r :=
    (p.val.1, ⟨extend p, fun k _ => by simpa only [Metric.mem_closedBall, dist_zero_right] using hBound p k⟩)
  have hLift : Continuous lift := by
    apply continuous_subtype_val.fst.prodMk
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro k
    by_cases hk : k < j + 1
    · simpa only [Function.comp_def, lift, extend, dite_eq_left hk] using
        (continuous_apply (⟨k, hk⟩ : Fin (j + 1))).comp continuous_subtype_val.snd
    · simpa only [Function.comp_def, lift, extend, dite_eq_right hk] using
        (continuous_const : Continuous fun _ : Set.range restrict => (0 : CoefficientRgHistoryEntry))
  have hEq (p : Set.range restrict) :
      coefficientRgHistoryOfCoordinateBall (lift p).2 = coefficientRgExtendHistoryEntries p.val.2 := by
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases hk : k < j + 1 <;> simp [lift, extend, coefficientRgHistoryOfCoordinateBall,
        coefficientRgExtendHistoryEntries, hk]
    · apply Prod.ext <;> apply Subtype.ext <;> funext k <;>
        by_cases hk : k < j + 1 <;> simp [lift, extend, coefficientRgHistoryOfCoordinateBall,
          coefficientRgExtendHistoryEntries, hk]
  rw [continuousOn_iff_continuous_restrict]
  exact (h.comp hLift).congr fun p => by simp only [Set.domRestrict, Function.comp_apply, hEq, lift]

end TiltedIsing.Impl.RG
