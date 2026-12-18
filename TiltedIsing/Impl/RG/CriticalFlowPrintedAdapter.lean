-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.GMT17PrintedBare
public import TiltedIsing.Impl.RG.CriticalFlowFlatTrajectory
import TiltedIsing.Impl.RG.CriticalFlowReferenceInverse
import Mathlib.Tactic

/-! # Genuine printed schedules on the physical chart set -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter
open scoped Topology

/-- The native charts of supplied members below the common scale cap. -/
@[expose] def physicalPacketFourNativeCharts (support S : ℝ) : Set AdaptedInfraredCutoffData :=
  {D | ∃ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b) (i : W.weights)
      (y : DressedSourceParameter s.val b),
      s.val ≤ S ∧ D = physicalNativeShellChart (movingNativeChart (P.O i y))}

open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.GMT17Native

private theorem printedPrescribedPrefix_increment_of_trajectory
    {a : ℝ} {w u : ℕ → ℝ} {J : ℕ}
    {V : (k : ℕ) → Action k} {ell z : ℕ → ℝ}
    (hPrinted : Functional.HasPrintedTrajectory a w) (h : PrintedPrescribedPrefix a u J V ell z)
    (hu : ∀ k ≤ J, 4 * u k = w k) :
    (ell (J + 1) / (1 + z (J + 1)) ^ 2 - 4 * u J) / 4 =
      w (J + 1) / 4 - w J / 4 := by
  obtain ⟨T, e, r, hT, hStep⟩ := hPrinted
  obtain ⟨_, hz, _, hV⟩ := h
  have hr : r 0 = 0 := ((hStep 0).1.unique (hT.symm ▸ bare_jets a)).2
  have hEq : ∀ k ≤ J + 1, z k = r k ∧ (k ≠ 0 → ell k = e k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero => exact ⟨hz.trans hr.symm, fun h => (h rfl).elim⟩
      | succ k =>
        have hkJ : k ≤ J := Nat.le_of_succ_le_succ hk
        have hHist : (fun i : Fin (k + 1) => (4 * u i.val, z i.val)) =
            (fun i : Fin (k + 1) => (w i.val, r i.val)) := by
          funext i
          have hik := Nat.le_of_lt_succ i.isLt
          exact Prod.ext (hu i.val (hik.trans hkJ)) (ih i.val i.isLt (hik.trans (hkJ.trans (Nat.le_succ J)))).1
        have hVStep : Functional.Step a k (fun i => (w i.val, r i.val)) (V (k + 1)) :=
          hHist ▸ (hV k hkJ).1
        have hTStep := (hStep k).2.2.2
        have hAct : V (k + 1) = T (k + 1) := by
          funext d q
          exact (hVStep.2 d q).unique (hTStep.2 d q)
        have hRead := ((hV k hkJ).2).unique (hAct.symm ▸ (hStep (k + 1)).1)
        exact ⟨hRead.2, fun _ => hRead.1⟩
  obtain ⟨hRatio, hQuartic⟩ := hEq (J + 1) le_rfl
  rw [hRatio, hQuartic (Nat.succ_ne_zero _), ← (hStep (J + 1)).2.2.1, hu J le_rfl]
  ring

/-- The printed trajectory selected by the canonical quartic limit
supplies the schedule in the flat-reference estimate. All amplitude
constants precede every eligible chart and every finite prefix.
Manuscript the proof of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem physicalPacketFour_trajectoryComparison_of_printedLocalization
    (support : ℝ) (hsupport : 0 < support)
    (hLocalization : ∃ S > 0,
      ReferenceLocalizationComparison (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Proposition10Input) :
    PhysicalPacketFourTrajectoryComparison support := by
  obtain ⟨S,hS,r,C,hr,_,hC,hGate⟩ := hLocalization
  obtain ⟨rP,CP,θ,F,w,hrP,hCP,hθ,_,hF,hProp⟩ := hPrinted
  obtain ⟨e,he,hSelect⟩ := referenceLimit_hitsCanonicalQuartic_of_printedScalarClauses
    F w hrP hCP hθ.le hF (fun a ha => (hProp a ha).2.1)
    (fun a ha => (hProp a ha).2.2.1) (fun a ha => (hProp a ha).2.2.2)
  obtain ⟨SR,rR,hSR,hrR,hRe⟩ := physicalPacketFour_referenceBeta_eq_re_prefix_on_member support hsupport
  let A := 1 + CP
  have hA : 0 < A := add_pos one_pos hCP
  refine ⟨min S SR,min e (min r rR / A),A,lt_min hS hSR,
    lt_min he (div_pos (lt_min hr hrR) hA),hA,?_⟩
  intro W s b P hs i y D t ht
  have hη : A * |t| ≤ min r rR := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (ht.trans (min_le_right _ _))
  obtain ⟨a,ha,_,_,hLim,hl⟩ := hSelect t (ht.trans (min_le_left _ _))
  let l : ℕ → ℝ := fun k => w a k / 4
  let η := A * |t|
  have hD : D ∈ physicalPacketFourNativeCharts support S :=
    ⟨W,s,b,P,i,y,hs.trans (min_le_left _ _),rfl⟩
  refine ⟨l,C * η ^ 2,hLim,hl,fun j => ?_⟩
  let u : Fin (j + 1) → ℝ := fun k => l k.val
  let u' := criticalExtendPrefix u
  have hp (k : ℕ) (hk : k ≤ j) : u' k = l k := by
    simp only [u', u, criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  have hP (k : ℕ) (hk : k ≤ j) : 4 * u' k = w a k := by
    rw [hp k hk]
    dsimp only [l]
    ring
  have ha' : Real.log (1 - 4 * u 0 / 32) = a := by
    have hw₀ : u' 0 = u 0 := by
      simp only [u', criticalExtendPrefix, dite_eq_left (Nat.zero_lt_succ j), Fin.zero_eta]
    have hw : 4 * u 0 = w a 0 := hw₀ ▸ hP 0 (Nat.zero_le j)
    rw [hw, (hProp a ha).2.1, show (1 - -32 * (Real.exp a - 1) / 32) = Real.exp a by ring,
      Real.log_exp]
  obtain ⟨_,_,_,V,ell,z,hPrefix,hCompare⟩ :=
    hGate D hD j u η (mul_nonneg hA.le (abs_nonneg t)) (hη.trans (min_le_left _ _))
      (fun k => hl k.val)
  rw [ha'] at hPrefix
  have hIncrement := printedPrescribedPrefix_increment_of_trajectory (hProp a ha).1 hPrefix hP
  have hBeta : (coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re =
      normalizedPureReferenceBeta D u' j :=
    (hRe W s b P (hs.trans (min_le_right _ _)) i y l
        (fun k => (hl k).trans (hη.trans (min_le_right _ _))) j).symm.trans
      (normalizedPureReferenceBeta_congr_quarticPrefix D j (fun k hk => (hp k hk).symm))
  have hBound := (hCompare j le_rfl).2
  rw [hIncrement] at hBound
  rw [hBeta, ← Real.rpow_natCast ((2 : ℝ)^(-(1/2 : ℝ))) j,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold normalizedPureReferenceBeta
  simp only [sourceRGAction_localPart_mk]
  rw [show -(1 / 2 : ℝ) * (j : ℝ) = -(j : ℝ) / 2 by ring]
  simpa only [l, canonicalReferenceRawQuartic] using hBound

end TiltedIsing.Impl.RG.Packet3
