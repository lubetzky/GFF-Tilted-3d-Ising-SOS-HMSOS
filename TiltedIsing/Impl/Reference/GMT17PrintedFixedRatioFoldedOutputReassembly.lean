-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedColorTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSchedule
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceivingSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceiver
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingPretrim
import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

/-! # Signed sums of the original carry and fast addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Restrict an already matched output to its next folded plateau. -/
theorem FoldedTaylorChildTransport.succ {D : AdaptedInfraredCutoffData} {E : InfraredShellData}
    {j : ℕ} {K : JetKernel chartCellFermi} {U : JetKernel D.shell.p}
    (h : FoldedTaylorChildTransport D E j K U) (hj : 1 ≤ j) :
    FoldedTaylorChildTransport D E (j + 1) K U := by
  intro n α q hq hzero hα
  exact h n α q ⟨fun i => (hq.1 i).trans (receivingSamplingRadius_succ_le E j hj), hq.2⟩ hzero hα

private theorem foldedTransport_symbol_zero_one_leg {p : Fin 2 → Momentum}
    (K : JetKernel p) (α : Fin 1 → Fin 4) (q : Fin 1 → Momentum) : K.symbol 0 α q = 0 :=
  K.symbol_eq_zero_of_not_supported 0 α q (by intro h; have := h.1; omega)

/-- The sum of two finite test representatives transports whenever
each original contribution transports on the common plateau. -/
theorem FoldedTaylorChildTransport.add {D : AdaptedInfraredCutoffData} {E : InfraredShellData}
    {j : ℕ} {K L : JetKernel chartCellFermi} {U V : JetKernel D.shell.p}
    (hK : FoldedTaylorChildTransport D E j K U) (hL : FoldedTaylorChildTransport D E j L V)
    {κ b s κ' b' s' : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hκ' : 0 ≤ κ') (hb' : 0 < b') (hs' : 0 < s')
    (hKF : K.FiniteAt κ b s) (hLF : L.FiniteAt κ b s)
    (hUF : U.FiniteAt κ' b' s') (hVF : V.FiniteAt κ' b' s') :
    FoldedTaylorChildTransport D E j (K.add L) (U.add V) := by
  let _ : JetSamplingKernel := chartCellSampler
  intro n α q hq hzero hα
  cases n with
  | zero => rw [foldedTransport_symbol_zero_one_leg, foldedTransport_symbol_zero_one_leg, mul_zero]
  | succ n =>
    rw [hKF.symbol_add hLF hκ hb hs, hUF.symbol_add hVF hκ' hb' hs',
      hK (n + 1) α q hq hzero hα, hL (n + 1) α q hq hzero hα, mul_add]

/-- The fast part transports by subtracting the same all-slow input
from the two complete signed outputs. -/
theorem FoldedTaylorChildTransport.of_add_left {D : AdaptedInfraredCutoffData} {E : InfraredShellData}
    {j : ℕ} {K L : JetKernel chartCellFermi} {U V : JetKernel D.shell.p}
    (hK : FoldedTaylorChildTransport D E j K U)
    (h : FoldedTaylorChildTransport D E j (K.add L) (U.add V))
    {κ b s κ' b' s' : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hκ' : 0 ≤ κ') (hb' : 0 < b') (hs' : 0 < s')
    (hKF : K.FiniteAt κ b s) (hLF : L.FiniteAt κ b s)
    (hUF : U.FiniteAt κ' b' s') (hVF : V.FiniteAt κ' b' s') :
    FoldedTaylorChildTransport D E j L V := by
  let _ : JetSamplingKernel := chartCellSampler
  intro n α q hq hzero hα
  cases n with
  | zero => rw [foldedTransport_symbol_zero_one_leg, foldedTransport_symbol_zero_one_leg, mul_zero]
  | succ n =>
    have he := h (n + 1) α q hq hzero hα
    rw [hKF.symbol_add hLF hκ hb hs, hUF.symbol_add hVF hκ' hb' hs',
      hK (n + 1) α q hq hzero hα, mul_add] at he
    exact add_left_cancel he

/-- The contracted output is the original input plus its fast addresses.
The actual series has finite normal mass at the receiving scale. -/
theorem printedFixedRatioFoldedOutput_tsum_eq_of_mass
    (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) {κ b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    let V := S.input ζ j
    let O := V.contract (S.pair (j + 1))
    (∑' i, (O.term i).normAt κ b t) < ⊤ →
    JetKernel.tsum O.term = (JetKernel.tsum V.term).add (JetKernel.tsum (fun i : PrintedFastIx V.Ix => O.term (.inr i))) := by
  intro V O hO
  have h := jetKernelTree_coefficient_summable_all O.term κ b t hb ht hO
  exact jetKernelTree_tsum_sum V.term (fun i => O.term (.inr i))
    (fun n a x => (h n a x).comp_injective Sum.inl_injective)
    (fun n a x => (h n a x).comp_injective Sum.inr_injective)

private theorem foldedTransport_inherit_sum {p : Fin 2 → Momentum} {I J : Type*}
    (R : I → JetKernel p) (T : J → JetKernel p) (z : ℂ) {κ b t : ℝ}
    (hb : 0 < b) (ht : 0 < t)
    (hN : (∑' i : I ⊕ J, (Sum.elim (fun i => (R i).normalize z) T i).normAt κ b t) < ⊤) :
    JetKernel.tsum (Sum.elim (fun i => (R i).normalize z) T) =
      ((JetKernel.tsum R).normalize z).add (JetKernel.tsum T) := by
  let C (i : I) := (R i).normalize z
  have h := jetKernelTree_coefficient_summable_all (Sum.elim C T) κ b t hb ht hN
  have hCarry n a x : Summable (fun i : I => (C i).value n a x) :=
    (h n a x).comp_injective Sum.inl_injective
  have hFast n a x : Summable (fun i : J => (T i).value n a x) :=
    (h n a x).comp_injective Sum.inr_injective
  exact (jetKernelTree_tsum_sum C T hCarry hFast).trans
    (congrArg (fun K : JetKernel p => K.add (JetKernel.tsum T)) (JetKernel.normalize_tsum R z).symm)

/-- At the successor the inherited carries are normalized, and the
same fast addresses receive the signed subtraction. The fresh all-slow
address is absent from the successor, as in the original schedule. -/
theorem printedFixedRatioFoldedInherit_tsum_eq_of_mass
    (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) {κ b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    let R := S.inherit ζ j
    let V := S.input ζ j
    let O := V.contract (S.pair (j + 1))
    let I := S.inherit ζ (j + 1)
    let T (i : PrintedFastIx V.Ix) := S.prepare (j + 2) ((O.term (.inr i)).normalize (ζ (j + 2)))
    (∑' i, (I.term i).normAt κ b t) < ⊤ →
    JetKernel.tsum I.term = ((JetKernel.tsum R.term).normalize (ζ (j + 2))).add (JetKernel.tsum T) := by
  intro R V O I T hI
  exact foldedTransport_inherit_sum R.term T (ζ (j + 2)) hb ht hI

/-- The signed sum of the prepared fast addresses transports to the
physical trim of their common raw output. Both sums retain the
actual normalized kernels and use the receiving plateau. -/
theorem printedFixedRatioFolded_prepare_tsum_childTransport_of_masses
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ b : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ {κ' b' : ℝ}, 0 < κ' → 0 < b' →
      ∀ (j : ℕ), 1 ≤ j → ∀ {I : Type*} (K : I → JetKernel chartCellFermi) (U : JetKernel D.shell.p),
        let s := infraredScale E j
        let l := j + 1
        let t := infraredScale D.shell l
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) < ⊤ →
        U.FiniteAt κ' b' t → (U.trim D.shell l).FiniteAt κ' b' t →
        FoldedTaylorChildTransport D E l (JetKernel.tsum K) U →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          let P := (printedFixedRatioFoldedProjectionCut E a w z false fresh line cut).prepare l
          (∑' i, (P (K i)).normAt κ b (infraredScale E l)) < ⊤ →
          FoldedTaylorChildTransport D E l (JetKernel.tsum (P ∘ K)) (U.trim D.shell l) := by
  obtain ⟨p, hp, HP⟩ := printedFixedRatioFolded_prepare_childTransport D E
  obtain ⟨r, hr, HR⟩ := printedFixedRatioFolded_prepare_symbol_tsum_of_joinedPretrim E
  refine ⟨min p r, lt_min hp hr, ?_⟩
  intro κ b hκ hc hb κ' b' hκ' hb' j hj I K U s l t sampling
  let _ : JetSamplingKernel := sampling
  intro hN hU hT hRel a w z fresh line cut hcut P hP
  let B := JetKernel.tsum K
  let F := JetKernel.tsum (P ∘ K)
  let G := P B
  have hB : (wickJoinedReweight B κ s).pretrimNorm κ b s < ⊤ := by
    rw [show B = JetKernel.tsum K from rfl, foldedReceiver_reweight_tsum]
    exact (JetKernel.tsum_pretrimNorm_le _ _ _ _).trans_lt hN
  have h := HP hκ (hc.trans (min_le_left _ _)) hb hκ' hb' j hj B U hB hU hT hRel a w z fresh line cut hcut
  obtain ⟨h₂, hH⟩ := HR hκ (hc.trans (min_le_right _ _)) hb j hj K hN a w z fresh line cut hcut hP
  intro n α q hq hzero hα
  apply Eq.trans _ (h n α q hq hzero hα)
  change F.symbol n α q = G.symbol n α q
  rcases n with _ | _ | n
  · rw [foldedTransport_symbol_zero_one_leg, foldedTransport_symbol_zero_one_leg]
  · obtain ⟨ω, π, hword⟩ := foldedQuadraticLabels_of_neutral α hα
    let q₀ := q ∘ π.symm
    have hq₀ : q = q₀ ∘ π := by funext i; simp [q₀]
    have hperm : (∑ i, infraredPhysicalMomenta chartCellFermi (jetQuadraticLabels ω) q₀ i) = 0 := by
      have hh := hzero
      rw [hword, hq₀] at hh
      change (∑ i, infraredPhysicalMomenta chartCellFermi (jetQuadraticLabels ω) q₀ (π i)) = 0 at hh
      rwa [Equiv.sum_comp π (infraredPhysicalMomenta chartCellFermi (jetQuadraticLabels ω) q₀)] at hh
    let p := q₀ 0
    have hqconst : q₀ = fun _ => p := x110QuadraticMomenta_eq ω q₀ hperm
    have hr : momentumNorm p ≤ chartCellSamplingRadius E l := hq.1 (π.symm 0)
    have hqEq : q = (fun _ => p) ∘ π := hq₀.trans (congrArg (fun q : Fin 2 → Momentum => q ∘ π) hqconst)
    have heq := (jetPhysicalCarrier_quadratic ω p hr : JetPhysicalCarrier chartCellFermi _ _ _).2
    rw [hword, hqEq, F.symbol_permute 1 _ _ (by rwa [← jetPhysicalMomentum_sum]) π,
      G.symbol_permute 1 _ _ (by rwa [← jetPhysicalMomentum_sum]) π, h₂ ω p hr]
  · exact hH (n + 1) (Nat.succ_pos n) α q hq

end TiltedIsing.Impl.Reference.GMT17Printed
