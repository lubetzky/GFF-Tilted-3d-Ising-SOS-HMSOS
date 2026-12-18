-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PlaneRowsZero

/-! # The restored marked seed and its quadratic receiving fibre -/

public section

open MeasureTheory Set Filter
open scoped Topology
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Each restored plane seed word with a derivative label vanishes. -/
theorem routeB_restoredSeed_word_eq_zero_of_jet
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : SelectedPlaneWords) (hV : RestoredSeed D g c V)
    {f m : ℕ} (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hβ : ¬ ∀ i, (β i).2 = JetMultiIndex.zero) :
    V f m β col = 0 := by
  obtain ⟨_, top, _, hOrders⟩ := hV
  obtain ⟨a, _, ha⟩ := hOrders f m he hf hm β col
  ext E hE : 1
  obtain ⟨hLimits, hSum⟩ := ha E hE
  have hZero (r : ℕ) : a r E = 0 := by
    refine tendsto_nhds_unique (hLimits r).2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [dite_eq_left hL]
    have hConst : seedOrder D g c top β col (.inl ⟨0,hf⟩) r E L hL = fun _ => 0 := by
      funext M
      simp [seedOrder, hβ]
    rw [hConst, tendsto_const_nhds.limUnder_eq]
  simp only [hZero] at hSum
  exact hSum.unique hasSum_zero

/-- A bare quadratic one-mark receiving word consists entirely of the
restored contact. Every Taylor branch of an incoming marked bilinear
has positive derivative order. -/
theorem routeB_receiverWords_bareOneMarkQuadratic_eq_contact
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (j : ℕ) (V : SelectedPlaneWords) (β : Fin 2 → SelectedPlaneLeg)
    (col : Fin 1 → Fin 3) (hβ : ∀ i, (β i).2 = JetMultiIndex.zero) :
    receiverWords D g c j V 2 1 β col = receiverContact D g c j 2 1 β col := by
  classical
  let he : Even (2 : ℕ) := by decide
  let hf : 0 < (2 : ℕ) := by decide
  let hm : (1 : ℕ) ≤ 2 := by decide
  let Fibre := {p : ReceiverBranch he hf hm // receiverLabel he hf hm p = β}
  have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 := by
    simp [ordinaryJetOrder, Function.comp_apply, selectedPlaneDirections, hβ, JetMultiIndex.zero]
  have hPos (γ : Fin 2 → SelectedPlaneLeg) :
      ∀ b : (receiverTrim he hf hm γ).Branch,
        0 < ordinaryJetOrder ((receiverTrim he hf hm γ).directions b) := by
    generalize receiverTrim he hf hm γ = T
    cases T with
    | keep h =>
      intro b
      change 0 < ordinaryJetOrder (selectedPlaneDirections ∘ γ)
      omega
    | quadratic _ h _ | slope _ h _ | quartic _ h _ => omega
    | marked _ _ _ =>
      intro b
      change 0 < ordinaryJetOrder (nativeSquareFirstTrimDirs b)
      rw [ordinaryJetOrder, Fin.sum_univ_two]
      obtain ⟨i, a⟩ := b
      fin_cases i <;> simp [nativeSquareFirstTrimDirs]
  let : IsEmpty Fibre := ⟨fun p => by
    have h := receiverLabel_order he hf hm p.val
    rw [p.property, hOrder] at h
    exact (Nat.ne_of_gt (hPos p.val.1 p.val.2)) h.symm⟩
  rw [receiverWords, dite_eq_left (show Even 2 ∧ 0 < 2 ∧ (1 : ℕ) ≤ 2 from ⟨he,hf,hm⟩)]
  change (∑ p : Fibre, receiverBranchRow he hf hm (prepared D g j V) col p.val) + _ = _
  simp

/-- The one-mark receiver at the restored UV seed is obtained by applying
the labelled Taylor branches to the bare prepared measures, then adding
the prescribed contact. The bare measures can be supplied by the priced
physical UV limit at each matching field word. -/
theorem routeB_receiverWords_oneMarkSeed_eq_of_bareWords
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : SelectedPlaneWords) (hV : RestoredSeed D g c V)
    {f : ℕ} (he : Even f) (hf : 0 < f)
    (β : Fin f → SelectedPlaneLeg) (col : Fin 1 → Fin 3)
    (Y : (Fin f → Bool × Bool) → VM f 1)
    (hY : ∀ α, Y α = prepared D g 0 V f 1 (fun i => (α i, JetMultiIndex.zero)) col) :
    let hm : (1 : ℕ) ≤ 2 := by decide
    let Fibre := {p : ReceiverBranch he hf hm // receiverLabel he hf hm p = β}
    receiverWords D g c 0 V f 1 β col =
      (∑ p : Fibre,
        if ∀ i, (p.val.1 i).2 = JetMultiIndex.zero then
          (receiverTrim he hf hm p.val.1).measure nativePositionTrimGeometryP
            (Y (Prod.fst ∘ p.val.1)) p.val.2
        else 0) + receiverContact D g c 0 f 1 β col := by
  classical
  intro hm Fibre
  rw [receiverWords, dite_eq_left (show Even f ∧ 0 < f ∧ (1 : ℕ) ≤ 2 from ⟨he,hf,hm⟩)]
  change (∑ p : Fibre, receiverBranchRow he hf hm (prepared D g 0 V) col p.val) + _ = _
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold receiverBranchRow
  split_ifs with hJet
  · rw [hY]
    have hLabel : (fun i => ((Prod.fst ∘ p.val.1) i, JetMultiIndex.zero)) = p.val.1 := by
      funext i
      exact Prod.ext rfl (hJet i).symm
    rw [hLabel]
  · have hZero := routeB_restoredSeed_word_eq_zero_of_jet D g c V hV he hf hm p.val.1 col hJet
    have hPrepared : prepared D g 0 V f 1 p.val.1 col = 0 := by
      simp [prepared, hZero]
    rw [hPrepared, NativePositionTrim.measure_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
