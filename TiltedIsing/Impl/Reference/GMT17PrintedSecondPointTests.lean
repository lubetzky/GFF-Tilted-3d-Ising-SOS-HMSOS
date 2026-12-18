-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointMoments
import all TiltedIsing.Impl.Reference.GMT17PrintedTopGermReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import Mathlib.Tactic

/-! # Readouts of the second point series on the admissible tests -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter Topology
open scoped ENNReal

/-- The point series preserves the sign of the retained permutation
with every covariance and every input coefficient held fixed. -/
theorem secondPointFast_alternating (K : PlaneKernel) (z : ℂ) (s₀ : ℕ) :
    PlaneAlternating (secondPointFast K z s₀) := by
  intro d w σ
  unfold secondPointFast
  rw [← tsum_mul_left]
  apply tsum_congr
  intro s
  let E : Equiv.Perm (PlaneWickDatum (s + s₀ + 1) d) := retainedPermutationEquiv σ
  have he := E.tsum_eq (fun D => planeWickTerm (planeCovariance 1 z) K (w ∘ σ) D)
  rw [← he]
  have h (D : PlaneWickDatum (s + s₀ + 1) d) :
      planeWickTerm (planeCovariance 1 z) K (w ∘ σ) (E D) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeWickTerm (planeCovariance 1 z) K w D :=
    planeWickTerm_permute_retained _ _ D w σ
  simp_rw [h, tsum_mul_left, mul_left_comm]

private theorem secondPhasedLine_translation (z : ℂ) (t : Position) (x y : Leg) :
    topPhasedLine (planeCovariance 1 z) (translateTopLeg t x) (translateTopLeg t y) =
      topPhasedLine (planeCovariance 1 z) x y := by
  rcases x with ⟨x, γ⟩
  rcases y with ⟨y, β⟩
  by_cases h : γ = β
  · subst β
    simp only [topPhasedLine, translateTopLeg, planeCovariance, ite_true,
      add_sub_add_right_eq_sub, fermiPhase_add]
    let g : ℂ := ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
      ∫ p, positionCharacter (-p) (x - y) * covarianceLift 1 z γ p
    change (fermiPhase γ x * fermiPhase γ t * (fermiPhase γ y * fermiPhase γ t)) * g =
      (fermiPhase γ x * fermiPhase γ y) * g
    calc
      _ = fermiPhase γ t ^ 2 * ((fermiPhase γ x * fermiPhase γ y) * g) := by ring
      _ = _ := by rw [fermiPhase_sq, one_mul]
  · simp [topPhasedLine, translateTopLeg, planeCovariance, h]

private theorem secondPlaneWickTerm_translate {s d : ℕ} (K : PlaneKernel) (z : ℂ)
    (hT : PlaneTranslationInvariant K) (t : Position)
    (D : PlaneWickDatum s d) (w : Fin (2 * (d + 1)) → Leg) :
    planeWickTerm (planeCovariance 1 z) K (translateTopLeg t ∘ w) (translateTopDatum t D) =
      planeWickTerm (planeCovariance 1 z) K w D := by
  rw [planeWickTerm_eq_topPhasedLine, planeWickTerm_eq_topPhasedLine]
  let C := topPhasedLine (planeCovariance 1 z)
  let E := translateTopDatum t D
  have hC : planeConnectedPfaffian C E (translateTopLeg t ∘ w) = planeConnectedPfaffian C D w := by
    unfold planeConnectedPfaffian
    refine Finset.sum_congr rfl fun P _ => ?_
    apply congrArg (((-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)) * ·)
    apply congrArg (fun L => planePfaffian L (planeInternalSlots D).length (planeInternalSlots D))
    funext b c
    exact congrArg (fun v => if P.part b.1 = P.part c.1 then v else 0)
      ((congrArg₂ C (planeDatumLeg_translate t D w b) (planeDatumLeg_translate t D w c)).trans
        (secondPhasedLine_translation z t _ _))
  have hK (i : Fin s) :
      K (E.degree i) (fun b => planeDatumLeg E (translateTopLeg t ∘ w) ⟨i, b⟩) =
        K (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) := by
    exact (congrArg (K (D.degree i)) (funext fun b => planeDatumLeg_translate t D w ⟨i, b⟩)).trans
      (hT _ (fun b => planeDatumLeg D w ⟨i, b⟩) t)
  change (if (planeInternalSlots D).isEmpty then 0 else
    _ * planeExternalSign D * planeConnectedPfaffian C E (translateTopLeg t ∘ w) *
      ∏ i, K (E.degree i) (fun b => planeDatumLeg E (translateTopLeg t ∘ w) ⟨i, b⟩)) = _
  simp_rw [hC, hK]
  rfl

/-- Common translation of the second output translates all internal
positions through a bijection. The physical Fermi phases are included
before this reindexing. -/
theorem secondPointFast_translationInvariant_of_translationInvariant
    (K : PlaneKernel) (hT : PlaneTranslationInvariant K) (z : ℂ) (s₀ : ℕ) :
    PlaneTranslationInvariant (secondPointFast K z s₀) := by
  intro d w t
  apply tsum_congr
  intro s
  refine congrArg ((((s + s₀ + 1).factorial : ℂ)⁻¹) * ·) ?_
  calc
    _ = ∑' D : PlaneWickDatum (s + s₀ + 1) d,
        planeWickTerm (planeCovariance 1 z) K (translateTopLeg t ∘ w)
          (translateTopDatumEquiv t D) := ((translateTopDatumEquiv t).tsum_eq _).symm
    _ = _ := tsum_congr fun D => secondPlaneWickTerm_translate K z hT t D w

private theorem secondPlanePrepared_translationInvariant_of_translationInvariant
    {K : PlaneKernel} (hT : PlaneTranslationInvariant K) :
    PlaneTranslationInvariant (planePrepared K) := by
  intro d w t
  cases d with
  | zero =>
    simp only [planePrepared]
    have hkin :
        planeKineticKernel K (fun i => ((w i).1 + t, (w i).2)) = planeKineticKernel K w := by
      unfold planeKineticKernel
      split_ifs with h
      · dsimp only
        rw [add_sub_add_right_eq_sub, fermiPhase_add, fermiPhase_add]
        have hphase :
            (fermiPhase (w 0).2 (w 0).1 * fermiPhase (w 0).2 t) *
              (fermiPhase (w 1).2 (w 1).1 * fermiPhase (w 1).2 t) =
            fermiPhase (w 0).2 (w 0).1 * fermiPhase (w 1).2 (w 1).1 := by
          rw [← h, mul_mul_mul_comm, ← pow_two, fermiPhase_sq, mul_one]
        rw [hphase]
      · rfl
    rw [hkin, hT 0 w t]
  | succ d => simp only [planePrepared, hT (d + 1) w t]

private theorem norm_orderedPointProbeTerm_le {d : ℕ}
    (K : PlaneKernel) (c : Fin (2 * (d + 1)) → Fin 4) (w : RootedTopWord d)
    (k : Fin (2 * (d + 1)) → Momentum) :
    ‖topProbeWeight c k w * (∏ j, fermiPhase (w.val j).2 (w.val j).1) * K d w.val‖ ≤
      ‖rootedTopWeight w * K d w.val‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_rootedTopWeight]
  simp only [norm_fermiPhase_eq_one, Finset.prod_const_one, mul_one]
  exact mul_le_mul_of_nonneg_right ((norm_topProbeWeight_le_one c k w).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (norm_nonneg _)

private theorem continuous_orderedPointDensity {d : ℕ} (K : PlaneKernel)
    (c : Fin (2 * (d + 1)) → Fin 4)
    (h : Summable fun w : RootedTopWord d => ‖rootedTopWeight w * K d w.val‖) :
    Continuous (topNativeOrderedDensity K c) := by
  unfold topNativeOrderedDensity
  apply continuous_const.mul
  exact continuous_tsum
    (fun w => ((continuous_topProbeWeight c w).mul continuous_const).mul continuous_const)
    h (fun w k => norm_orderedPointProbeTerm_le K c w k)

/-- It suffices to identify the two torus tests of the signed second
tree sum with the ordered second point density. The diagonal and
quartic conserving germs follow from absolute moment mass,
translation and alternating signs of that point series. -/
theorem printedSecond_pointGerms_of_torusTests :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ F : Action 2,
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      let V := secondPointFast (planePrepared U) (planeRatio U) 0
      (∀ q : Probe 2 2, q.color = (fun _ => 0) →
        F 0 q = torusPairing q (topNativeOrderedDensity V (d := 0) q.color)) →
      (∀ q : Probe 2 4, q.color = id →
        F 1 q = torusPairing q (topNativeOrderedDensity V (d := 1) q.color)) →
      HasConservingGerm (F 0) (fun _ => 0) (latticeOrderedDiagonal V) ∧
        HasConservingGerm (F 1) id (latticeOrderedQuartic V) := by
  obtain ⟨r, C, C₆, G, hr, _, _, _, H⟩ := secondPreparedPoint_rootedMoments_le
  refine ⟨r, hr, ?_⟩
  intro a ha F U V h₂ h₄
  obtain ⟨hh₂, hh₄, _⟩ := H a ha
  have hs₂ : Summable (fun w : RootedTopWord 0 => ‖rootedTopWeight w * V 0 w.val‖) := by
    simpa only [toReal_enorm] using ENNReal.summable_toReal
      (hh₂.trans_lt ENNReal.ofReal_lt_top).ne
  have hs₄ : Summable (fun w : RootedTopWord 1 => ‖rootedTopWeight w * V 1 w.val‖) := by
    simpa only [toReal_enorm] using ENNReal.summable_toReal
      (hh₄.trans_lt ENNReal.ofReal_lt_top).ne
  have hT : PlaneTranslationInvariant V := by
    apply secondPointFast_translationInvariant_of_translationInvariant
    apply secondPlanePrepared_translationInvariant_of_translationInvariant
    intro d w t
    exact congrArg₂ (· + ·) (planeBare_top_translationInvariant a d w t)
      (planeFastContribution_top_translationInvariant a d w t)
  have hA : PlaneAlternating V := secondPointFast_alternating _ _ _
  have hG₂ := hasConservingGerm_torusPairing_of_color (j := 2) sum_fermiPoint_diagonal
    (continuous_orderedPointDensity V (fun _ => 0) hs₂) (V := F 0)
    (fun q hq => by simpa only [hq] using h₂ q hq)
  have hTest₄ (q : Probe 2 4) (hq : q.color = id) :
      F 1 q = torusPairing q (topNativeOrderedDensity V (d := 1) id) :=
    (h₄ q hq).trans (congrArg (fun c => torusPairing q (topNativeOrderedDensity V (d := 1) c)) hq)
  have hG₄ := hasConservingGerm_torusPairing_of_color (j := 2) (n := 3)
    (color := id) sum_fermiPoint_quartic (continuous_orderedPointDensity V (d := 1) id hs₄)
    (V := F 1) hTest₄
  exact ⟨hG₂.congr (Eventually.of_forall fun p => topNativeOrderedDensity_diagonal V p),
    hG₄.congr (Eventually.of_forall fun p =>
      topNativeOrderedDensity_quartic V hA hT hs₄.of_norm p)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
