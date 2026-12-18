-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryLevel
public import TiltedIsing.Impl.RG.FiniteWindowMarkedJointSuccessor
public import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorJoin
public import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorPrices
public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointPhysicalSuccessor
import all TiltedIsing.Impl.RG.SelectedFiniteWindowJointPhysicalSuccessor

/-! # The physical joint successor for any finite source cap -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The ordinary price and the signed localized and keep passages give
one outgoing priced word table and one cutoff tail at the selected depth. -/
theorem routeB_keptLevel_succ_of_pricedSectorPassages
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j cap : ℕ) (a : Fin 3 → Bool → ℂ)
    (hCap : 2 ≤ cap) (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ) (hB : 0 < B)
    (O : FiniteWindowOrdinarySuccessorTable D g κ κ' ρ (j+1))
    (budget : ℝ≥0∞) (hBudget : budget < ⊤) (hSmall : ENNReal.ofReal B * budget < 1)
    (hOrd : (∑' p, envelopeActivity ρ 0 (j+1) O.price p) < budget)
    (U : Window → SelectedPlaneWords) (Y : SelectedPlaneWords)
    (S₁ : ∀ col, FiniteWindowSuccessorSectorPassage D j κ κ' ρ 1
      (fun w => finiteWindowUnarySuccessorPriced w g j κ' ρ (U w) col))
    (SKeep : ∀ m, 2 ≤ m → m ≤ cap → ∀ col, FiniteWindowSuccessorSectorPassage D j κ κ' ρ m
      (fun w => packet9MarkedKeepSuccessorPriced w g j κ' ρ (U w) col))
    (hUnary : ∀ col, finiteWindowUnarySuccessorPlaneSigned D g j Y col (S₁ col).plane)
    (hKeep : ∀ m hm hmc col, routeBPhysicalSignedRows col (nativeStepRatio D g (j+1))
      (routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col Y) (SKeep m hm hmc col).plane)
    (hGuards : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      Packet9MarkedOccurrenceSuccessorGuards ⟨D,L,hL,N⟩ g j cap a (U ⟨D,L,hL,N⟩)) :
    ∃ A : RouteBKeptLevel D g κ κ' ρ B (j+1) cap a,
      (∀ q : SectorWord 0, A.plane q.1 0 q.2.1 q.2.2 = O.plane q) ∧
      Nonempty (RouteBKeptMarkedStep D g j cap Y A.plane) := by
  classical
  let Signed : ∀ n, (Fin (n+1) → Fin 3) → Window → (∀ q : SectorWord (n+1), VM q.1 (n+1)) → Prop
    | 0 => fun col w => finiteWindowUnarySuccessorPriced w g j κ' ρ (U w) col
    | n+1 => fun col w => packet9MarkedKeepSuccessorPriced w g j κ' ρ (U w) col
  let S : ∀ n : Fin cap, ∀ col, FiniteWindowSuccessorSectorPassage D j κ κ' ρ (n.val+1) (Signed n.val col)
    | ⟨0,_⟩ => S₁
    | ⟨n+1,hn⟩ => SKeep (n+2) (by omega) (by omega)
  choose M hM hAct hY hWin hPer using fun n : Fin cap => (FiniteWindowSuccessorSectorPassage.jointMarkedPrice cap hρ (S n))
  let Oprice (p : PlaneInputIndex) := if p.2.1 = 0 then O.price p else 0
  let prices : Fin (cap+1) → PlaneInputIndex → ℝ≥0∞ := Fin.cases Oprice M
  let cutoff (w : Window) : ∀ m : Fin (cap+1), ∀ q : SectorWord m.val, VM q.1 m.val :=
    Fin.cases (O.cutoff w (j+1)) (fun n q => (S n q.2.2).cutoff ⟨w.L,w.pos⟩ w.M q)
  let physical (L : ℝ) : ∀ m : Fin (cap+1), ∀ q : SectorWord m.val, VM q.1 m.val :=
    Fin.cases (O.physical L) (fun n q => if hL : 0 < L then (S n q.2.2).physical ⟨L,hL⟩ q else 0)
  let plane : ∀ m : Fin (cap+1), ∀ q : SectorWord m.val, VM q.1 m.val :=
    Fin.cases O.plane (fun n q => (S n q.2.2).plane q)
  have cutoff_zero (w : Window) : cutoff w 0 = O.cutoff w (j+1) := rfl
  have cutoff_succ (w : Window) (n : Fin cap) :
      cutoff w n.succ = fun q => (S n q.2.2).cutoff ⟨w.L,w.pos⟩ w.M q := rfl
  have physical_zero (L : ℝ) : physical L 0 = O.physical L := rfl
  have physical_succ (L : ℝ) (hL : 0 < L) (n : Fin cap) :
      physical L n.succ = fun q => (S n q.2.2).physical ⟨L,hL⟩ q := by
    funext q
    change (if h : 0 < L then (S n q.2.2).physical ⟨L,h⟩ q else 0) = _
    exact dite_eq_left hL
  have plane_zero : plane 0 = O.plane := rfl
  have plane_succ (n : Fin cap) : plane n.succ = fun q => (S n q.2.2).plane q := rfl
  have hOprice (p : PlaneInputIndex) : Oprice p < ⊤ := by
    by_cases h : p.2.1 = 0 <;> simp [Oprice,h,O.price_lt_top]
  have hActivity (δ : ℝ) (p : PlaneInputIndex) :
      packet9MarkedEnvelopeActivity cap ρ δ (j+1) Oprice p ≤ envelopeActivity ρ 0 (j+1) O.price p := by
    obtain ⟨f,n,β,col⟩ := p
    cases n <;> simp [packet9MarkedEnvelopeActivity,envelopeActivity,Oprice]
  have hPrice (m : Fin (cap+1)) (p : PlaneInputIndex) : prices m p < ⊤ := by
    refine Fin.cases ?_ (fun n => ?_) m
    · exact hOprice p
    · exact hM n p
  have hFull (m : Fin (cap+1)) : (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 (j+1) (prices m) p) < ⊤ := by
    refine Fin.cases ?_ (fun n => ?_) m
    · exact ((ENNReal.tsum_le_tsum (hActivity 1)).trans_lt hOrd).trans hBudget
    · exact hAct n
  have hR := stagedScale_succ j
  change ((2 : ℝ)^(j+1))⁻¹ = ((2 : ℝ)^j)⁻¹ / 2 at hR
  refine ⟨⟨fun w => packet9MarkedWordsFromSectors (cutoff w),
    fun L => packet9MarkedWordsFromSectors (physical L),packet9MarkedWordsFromSectors plane,?_⟩,?_,?_⟩
  · refine routeB_keptRowsAt_of_sectorTables D g κ κ' ρ B (j+1) cap a hκ hκ' hρ hB prices hPrice hFull
        budget hBudget hSmall ((ENNReal.tsum_le_tsum (hActivity 0)).trans_lt hOrd) cutoff physical plane ?_ ?_ ?_ ?_
    · intro m
      refine Fin.cases ?_ (fun n => ?_) m
      · intro q he hp
        simp only [prices,plane_zero,Fin.cases_zero,Fin.val_zero,Oprice,ite_true]
        exact O.plane_le q he hp
      · intro q _ _
        simpa only [prices,plane_succ,Fin.cases_succ,Fin.val_succ,hR] using hY n q
    · intro m
      refine Fin.cases ?_ (fun n => ?_) m
      · filter_upwards [O.physical_rows] with L hL hpos
        obtain ⟨A,B,C⟩ := hL hpos
        refine ⟨?_,?_,?_⟩
        · simp only [prices,physical_zero,Fin.cases_zero,Fin.val_zero,Oprice,ite_true]
          exact A
        · refine B.mono fun N hN => ?_
          simp only [prices,cutoff_zero,Fin.cases_zero,Fin.val_zero,Oprice,ite_true]
          exact hN.2
        · simp only [cutoff_zero,physical_zero]
          exact C
      · filter_upwards [eventually_comap.mp (hWin n)] with L hL hpos
        obtain ⟨A,B,C⟩ := hL ⟨L,hpos⟩ rfl
        refine ⟨?_,?_,?_⟩
        · intro q _ hq
          simpa only [prices,physical_succ L hpos,Fin.cases_succ,Fin.val_succ,hR] using A q hq
        · refine B.mono fun N hN q _ hq => ?_
          simpa only [prices,cutoff_succ,Fin.cases_succ,Fin.val_succ,hR] using hN.2 q hq
        · intro q _ hq
          simpa only [physical_succ L hpos,cutoff_succ] using C q hq
    · intro m
      refine Fin.cases ?_ (fun n => ?_) m
      · simp only [physical_zero,plane_zero]
        exact O.period_tendsto
      · intro q _ _
        exact (period_limit_of_positivePeriods 0 _ (hPer n q)).congr fun L => by
          by_cases hL : 0 < L
          · simp only [dite_eq_left hL,physical_succ L hL,plane_succ,Fin.val_succ,hR] <;> rfl
          · simp only [dite_eq_right hL]
    · have hAll := eventually_all.mpr fun n => eventually_comap.mp (hWin n)
      filter_upwards [hAll,O.physical_rows,hGuards] with L hS hOrdL hG hL
      have hAllCut := eventually_all.mpr fun n : Fin cap => (hS n ⟨L,hL⟩ rfl).2.1
      filter_upwards [hAllCut,(hOrdL hL).2.1,hG hL] with N hN hO hG
      let w : Window := ⟨D,L,hL,N⟩
      refine hG.incoming.succ_of_pricedSectorRows hCap hG.stop κ' ρ (hκ.trans hκ') hρ
        hG.inverse_le hG.modes hG.finite (O.cutoff w) hO.1 (cutoff w) rfl hG.ordinary hG.regularity
        (fun col => (S₁ col).cutoff ⟨L,hL⟩ N)
        (fun m col => if h : 2 ≤ m.val then (SKeep m.val h (Nat.le_of_lt_succ m.isLt) col).cutoff ⟨L,hL⟩ N else 0)
        (fun _ => rfl) ?_ (fun col => (hN ⟨0,by omega⟩).1 col) ?_ hG.vacuumLog
      · rintro ⟨m,hm⟩ h₂ q
        change 2 ≤ m at h₂
        obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
        simp only [dite_eq_left h₂]
        rfl
      · rintro ⟨m,hm⟩ h₂ col
        change 2 ≤ m at h₂
        obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
        simp only [dite_eq_left h₂]
        exact (hN ⟨n+1,by omega⟩).1 col

  · intro q
    simp only [packet9MarkedWordsFromSectors, show 0 < cap+1 by omega, dite_true]
    rfl
  · let marked (m : Fin (cap + 1)) (col : Fin m.val → Fin 3) (q : SectorWord m.val) :
        VM q.1 m.val :=
      if h : 2 ≤ m.val then (SKeep m.val h (Nat.le_of_lt_succ m.isLt) col).plane q else 0
    refine ⟨⟨fun col => (S₁ col).plane,hUnary,?_,marked,?_,?_⟩⟩
    · intro h q
      simp only [packet9MarkedWordsFromSectors, Nat.lt_succ_of_le h, dite_true]
      rfl
    · intro m hm col
      simpa only [marked,dite_eq_left hm] using hKeep m.val hm (Nat.le_of_lt_succ m.isLt) col
    · rintro ⟨m,hm⟩ h₂ q
      change 2 ≤ m at h₂
      obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
      simp only [packet9MarkedWordsFromSectors,dite_eq_left hm,marked,dite_eq_left h₂]
      rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
