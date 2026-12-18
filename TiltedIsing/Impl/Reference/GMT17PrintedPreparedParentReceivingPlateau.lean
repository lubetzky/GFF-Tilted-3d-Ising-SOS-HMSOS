-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChildClass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeFibre
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInteriorForms
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketLimit
import Mathlib.Tactic

/-! # From common positive-shell probes to the full receiving plateau -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem printedPrepared_lowEquivalent_of_probe_eq
    (D : InfraredShellData) {l : ℕ} (hl : 1 ≤ l)
    {C L : JetKernel chartCellFermi} {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hC : C.FiniteAt κ ρ s) (hL : L.FiniteAt 0 ρ s)
    (h : ∀ (d : ℕ) (q : Probe l (2 * (d + 1))),
      C.lowForm (2 * d) (preparedParentCellProbe D q) =
        L.lowForm (2 * d) (preparedParentCellProbe D q)) :
    C.LowEquivalent (chartCellSamplingRadius D l) L := by
  intro n φ hφ
  by_cases hn : Even n
  · obtain ⟨d, hd⟩ := hn
    have hd' : n = 2 * d := by omega
    clear hd
    subst n
    have hK (a : Fin (2 * d + 2) → JetLeg) :=
      hC.pinned_summable hκ hρ hs (2 * d) a
    have hL' (a : Fin (2 * d + 2) → JetLeg) :=
      hL.pinned_summable le_rfl hρ hs (2 * d) a
    have hb (b : Fin (2 * d + 2) → Fin 4 → Packet l) :
        C.lowForm (2 * d) (fun i α => preparedParentCellPacket D (b i α) α) =
        L.lowForm (2 * d) (fun i α => preparedParentCellPacket D (b i α) α) := by
      simp only [lowForm_cellPackets_eq_sum_probes]
      exact Finset.sum_congr rfl fun c _ => h d ⟨c, fun i => b i (c i)⟩
    exact printedPrepared_lowForm_eq_of_interior_anchor
      (chartCellSamplingRadius_pos D l)
      ((chartCellSamplingRadius_lt D l).trans (by linarith [Real.pi_pos]))
      hK hL' (printedPrepared_symbol_eq_of_cellPackets D hl (2 * d) hK hL' hb) φ hφ
  · have hn' : ¬ Even (n + 2) := by
      rintro ⟨k, hk⟩
      exact hn ⟨k - 1, by omega⟩
    have hzero (K : JetKernel chartCellFermi) (a : Fin (n + 2) → JetLeg)
        (x : Fin (n + 2) → Position) : K.value (n + 2) a x = 0 :=
      K.support _ _ (fun h => hn' h.2.1) _
    simp only [JetKernel.lowForm, hzero, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]

/-- The signed probe sums identify a prepared chart fibre on the entire
closed receiving plateau once the chart-root mass and the sampled
child's finite norm are available. The first packet is summable, so
the plane-wave limit is needed only on the remaining legs. -/
theorem printedPrepared_chartFibre_lowEquivalent_of_probeHasSum
    (D : InfraredShellData) {l : ℕ} (hl : 1 ≤ l)
    {I : Type} (A : I → JetKernel chartCellFermi) (L : JetKernel chartCellFermi) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hmass : (∑' v, (A v).normAt κ ρ s) < ⊤) (hL : L.FiniteAt 0 ρ s)
    (h : ∀ (d : ℕ) (q : Probe l (2 * (d + 1))),
      HasSum (fun v => (A v).lowForm (2 * d) (preparedParentCellProbe D q))
        (L.lowForm (2 * d) (preparedParentCellProbe D q))) :
    (JetKernel.tsum A).LowEquivalent (chartCellSamplingRadius D l) L := by
  apply printedPrepared_lowEquivalent_of_probe_eq D hl hκ hρ hs
    ((JetKernel.tsum_normAt_le _ _ _ _).trans_lt hmass) hL
  intro d q
  exact (JetKernel.lowForm_tsum_of_norms A hκ hρ hs hmass _ _
    (preparedParentCellProbe_summableFirst D hl q)).trans (h d q).tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
