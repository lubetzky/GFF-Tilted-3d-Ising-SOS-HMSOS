-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedJointPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedCutBridge

/-! # Reading the joint ordinary prefix through the stop -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The UV cutoff and the incoming ratio are fixed when this auxiliary
period comparison is taken. -/
theorem StagedOrdinaryJointRowsAt.wordMass_tendsto
    {w : Window} {g κ κ' ρ ρplus : ℝ} {j : ℕ} {cap x : ℝ≥0∞} {q : ℕ → ℂ}
    {v pure : ∀ p : SectorWord 0, VM p.1 0} {u : ℝ → ∀ p : SectorWord 0, VM p.1 0}
    (h : StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus j cap x q v pure u)
    (p : PlaneInputIndex) :
    Tendsto (fun B : {B : ℝ // 0 < B} => WordMassAt w κ j B.val B.property (u B.val - v) p)
      (comap Subtype.val atTop) (𝓝 0) := h.auxiliary.wordMass_tendsto p

/-- Starting from the first actual joint rows, the selected local renewal
can be iterated up to the last depth in the window. The linear quartic
cap and the original seed tables are preserved in this iteration. -/
theorem stagedOrdinaryJointPrefix_throughStop_of_first_and_renewal
    {w : Window} {g κ κ' ρ ρplus ε η F K : ℝ} {cap x δ : ℝ≥0∞}
    (q₀ : ℂ) (v₀ p₀ : ∀ l : SectorWord 0, VM l.1 0) (u₀ : ℝ → ∀ l : SectorWord 0, VM l.1 0)
    (hStop : 1 < jointStop w)
    (hFirst : ∃ q v p u, StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ 1 q v p u ∧
      q 0 = q₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ u 0 = u₀ ∧ ∀ j ≤ 1, ‖q j‖ ≤ K*|g| )
    (hRenew : ∀ J (q : ℕ → ℂ) (v p : ℕ → ∀ l : SectorWord 0, VM l.1 0)
      (u : ℕ → ℝ → ∀ l : SectorWord 0, VM l.1 0),
      0 < J → J+1 < jointStop w → q 0 = q₀ →
      StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ J q v p u →
      ∃ q' v' p' u', StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ (J+1) q' v' p' u' ∧
        (∀ k ≤ J, q' k = q k ∧ v' k = v k ∧ p' k = p k ∧ u' k = u k) ∧
        ‖q' (J+1)‖ ≤ K*|g| ) :
    ∃ q v p u, StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ (jointStop w-1) q v p u ∧
      q 0 = q₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ u 0 = u₀ ∧ ∀ j < jointStop w, ‖q j‖ ≤ K*|g| := by
  let Good (J : ℕ) := ∃ q v p u,
    StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ J q v p u ∧
    q 0 = q₀ ∧ v 0 = v₀ ∧ p 0 = p₀ ∧ u 0 = u₀ ∧ ∀ j ≤ J, ‖q j‖ ≤ K*|g|
  have hAll : ∀ n, n+1 < jointStop w → Good (n+1) := by
    intro n
    induction n with
    | zero => exact fun _ => hFirst
    | succ n ih =>
      intro hn
      obtain ⟨q,v,p,u,hQ,hq,hv,hp,hu,hBound⟩ := ih (by omega)
      obtain ⟨q',v',p',u',hNext,hOld,hNew⟩ := hRenew (n+1) q v p u (Nat.succ_pos n) hn hq hQ
      obtain ⟨hq₀,hv₀,hp₀,hu₀⟩ := hOld 0 (Nat.zero_le _)
      refine ⟨q',v',p',u',hNext,hq₀.trans hq,hv₀.trans hv,hp₀.trans hp,hu₀.trans hu,?_⟩
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · rw [(hOld k (Nat.le_of_lt_succ hk)).1]
        exact hBound k (Nat.le_of_lt_succ hk)
      · exact hNew
  have hJ : jointStop w-2+1 = jointStop w-1 := by omega
  have hJ' : jointStop w-2+1 < jointStop w := by omega
  obtain ⟨q,v,p,u,hQ,hq,hv,hp,hu,hBound⟩ := hAll (jointStop w-2) hJ'
  exact ⟨q,v,p,u,hJ ▸ hQ,hq,hv,hp,hu,fun j hj => hBound j (by omega)⟩

/-- The complete joint prefix supplies the grouped plane budget and the
stopped auxiliary states on its actual plane table. -/
theorem StagedOrdinaryJointPrefixAt.to_groupedPlaneBudget_and_auxiliaryStates
    {w : Window} {g κ κ' ρ ρplus ε η F A K : ℝ} {cap δ : ℝ≥0∞}
    {q : ℕ → ℂ} {v pure : ℕ → ∀ l : SectorWord 0, VM l.1 0}
    {u : ℕ → ℝ → ∀ l : SectorWord 0, VM l.1 0}
    (h : StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap
      (ENNReal.ofReal (A*|g|)) δ (jointStop w-1) q v pure u)
    (hBound : ∀ j < jointStop w, ‖q j‖ ≤ K*|g| )
    (hZeroV : ∀ p : SectorWord 0, p.1 = 0 → v 0 p = 0)
    (hZeroP : ∀ p : SectorWord 0, p.1 = 0 → pure 0 p = 0)
    (hMassV : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) (v 0) ≤ ENNReal.ofReal (A*|g|))
    (hMassP : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) (pure 0) ≤ ENNReal.ofReal (A*|g|))
    (hSeedP : pure 0 = stagedOrdinaryPrescribedSeed w.D (q 0))
    (hDataP : StagedOrdinaryPurePlaneData w.D q (zAt w g) 0 (pure 0))
    (hChargeV : ∀ p : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ p.2.1) ∨ v 0 p = 0) :
    let seedRead (p : SelectedScalarInputWord) :=
      nativePositionContactAmplitude
        (nativePositionTrimOfPositive (selectedPlaneDirections ∘ p.2) p.1.property.1 p.1.property.2
          (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP (Prod.fst ∘ p.2) 1 (v 0 ⟨p.1.val,p.2,Fin.elim0⟩)
        (.inr nativePositionLocalQuarticColors)
    Summable seedRead → q 0 = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * (∑' p, seedRead p) →
    StagedOrdinaryGroupedPlaneBudget w g κ' ρ A K v ∧
    ∀ j, 0 < j → j < jointStop w →
      StagedOrdinaryAuxiliaryState w g κ ρ ρplus j (2*(cap+cap)+ENNReal.ofReal (A*|g|)) (u j) (v j) := by
  intro seedRead hSum hRead
  have h0 : stagedScale 0 = 1 := by simp [stagedScale]
  have hRows (j : ℕ) (hj : 0 < j) (hStop : j < jointStop w) := h.rows j hj (by omega)
  have hv : StagedOrdinaryPlaneBudget w g κ' ρ A v := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact ⟨hZeroV,by simpa only [h0] using hMassV⟩
    · exact ⟨fun p hp => ((hRows j hj' hj).zero p hp).1,(hRows j hj' hj).actualMass⟩
  have hp : StagedOrdinaryPlaneBudget w g κ' ρ A pure := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact ⟨hZeroP,by simpa only [h0] using hMassP⟩
    · exact ⟨fun p hp => ((hRows j hj' hj).zero p hp).2,(hRows j hj' hj).pureMass⟩
  refine ⟨⟨hv,q,pure,hp,hSum,hRead,congrFun hSeedP,?_,?_,?_⟩,fun j hj hStop =>
    (hRows j hj hStop).auxiliary⟩
  · intro j hj
    refine ⟨hBound j hj,(h.guards j (by omega)).2.trans (min_le_right ..),?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact ⟨hDataP,hChargeV⟩
    · exact ⟨(hRows j hj' hj).pureData,(hRows j hj' hj).neutral⟩
  · intro j hj hStop
    exact (hRows j hj hStop).relevant
  · intro j hj
    obtain ⟨hS,hQ,hV,hP,_⟩ := h.edges j (by omega)
    exact ⟨hS,hQ,hV,hP⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
