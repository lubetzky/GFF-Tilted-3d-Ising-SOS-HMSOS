-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceivingSymbol
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalRoot
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioReceivingAdd
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceiveTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Tactic

/-! # Receiver symbols of the normally convergent signed series -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

/-- Normal mass gives a signed `HasSum` on each ordered retained word.
This uses the pinned spatial sum with the entire symbol phase inside
it. The coefficients remain indexed by their original addresses. -/
theorem foldedReceiver_symbol_hasSum_of_normalMass {I : Type*} {p : Fin 2 → Momentum}
    (K : I → JetKernel p) {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t)
    (hN : (∑' i, (K i).normAt κ b t) < ⊤)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → Momentum) :
    HasSum (fun i => (K i).symbol (n + 1) α q) ((JetKernel.tsum K).symbol (n + 1) α q) := by
  rw [JetKernel.symbol_tsum_of_sum_normAt_lt_top K hκ hb ht hN]
  apply Summable.hasSum
  let F (m : Fin (n + 2) → JetMultiIndex) (i : I) (x : RGAnchoredPositionTuple (n + 1)) :=
    (K i).value (n + 2) (fun k => (α k, m k)) x.val * jetSymbolPhase α q x.val
  have hPair (m : Fin (n + 2) → JetMultiIndex) : Summable (Function.uncurry (F m)) := by
    apply Summable.of_norm
    apply (jetKernelTree_joint_weighted_summable K κ b t hb ht hN n
      (fun k => (α k, m k))).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro ix
    have hphase : ‖jetSymbolPhase α q ix.2.val‖ = 1 := by
      unfold jetSymbolPhase
      rw [Complex.norm_exp]
      have him : (∑ i, (jetLabelSign (α i) : ℂ) *
          (momentumPairing (q i) (rgIntegerDisplacement (ix.2.val i)) : ℂ)).im = 0 := by simp
      simp [Complex.mul_re, him]
    simp only [Function.uncurry, F, norm_mul, hphase, mul_one]
    have hw : 1 ≤ jetPositionWeight κ t ix.2.val :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    exact le_mul_of_one_le_right (norm_nonneg _) hw
  change Summable (fun i => ∑ m, (∑' x, F m i x) * jetWordMultiplier α m q)
  exact (hasSum_sum (s := Finset.univ) (fun m _ => ((hPair m).prod.mul_right _).hasSum)).summable

private noncomputable def foldedReceiver_quadraticReadoutMap (t : ℝ) (ω : Fin 2) (q : Momentum) :
    JetFlowLocalVector →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun v => preparedParentFoldedTaylorQuadraticLocal
        ((t : ℂ) * v.1 ω) (v.2.1 ω 0) (v.2.1 ω 1) q
      map_add' := by
        intro x y
        simp only [preparedParentFoldedTaylorQuadraticLocal, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        change preparedParentFoldedTaylorQuadraticLocal ((t : ℂ) * (c * x.1 ω))
          (c * x.2.1 ω 0) (c * x.2.1 ω 1) q =
            c * preparedParentFoldedTaylorQuadraticLocal ((t : ℂ) * x.1 ω) (x.2.1 ω 0) (x.2.1 ω 1) q
        unfold preparedParentFoldedTaylorQuadraticLocal
        ring }
  cont := by
    unfold preparedParentFoldedTaylorQuadraticLocal
    fun_prop

/-- The affine quadratic subtraction is taken after the signed sum of
raw child jets, or before it at each child address, with the same result. -/
theorem foldedReceiver_quadraticReadout_hasSum_of_normalMass {I : Type*}
    (K : I → JetKernel chartCellFermi) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (hb : 1 ≤ Q.ρ) (hN : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (ω : Fin 2) (q : Momentum) :
    let p (U : JetKernel chartCellFermi) :=
      let v := U.localReadout Q.s
      preparedParentFoldedTaylorQuadraticLocal ((Q.s : ℂ) * v.nu ω) (v.slope ω 0) (v.slope ω 1) q
    HasSum (fun i => p (K i)) (p (JetKernel.tsum K)) := by
  intro p
  let L := foldedReceiver_quadraticReadoutMap Q.s ω q
  change HasSum (fun i => L (jetFlowLocalEncode ((K i).localReadout Q.s)))
    (L (jetFlowLocalEncode ((JetKernel.tsum K).localReadout Q.s)))
  exact L.hasSum (readout_tsum_of_normal_mass K Q hκ hb hN)

private theorem phasedQuartic_smul_unit (E : InfraredShellData) (l : ℕ) (w : ℂ) :
    preparedParentPrintedQuarticKernel E l w = (preparedParentPrintedQuarticKernel E l 1).smul w := by
  unfold preparedParentPrintedQuarticKernel
  rw [carryKernel_smul_unit (chartCellSamplingRadius E l) w]
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : n = 4
  · subst n
    simp only [JetKernel.add, JetKernel.smul, jetLocalQuartic, JetKernel.onsite_value]
    split <;> ring
  · simp only [JetKernel.add, JetKernel.smul, jetLocalQuartic, JetKernel.onsite, dite_eq_right hn, zero_add]

private noncomputable def foldedReceiver_quarticReadoutMap (c : ℂ) : JetFlowLocalVector →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun v => -(2 * v.2.2) * c
      map_add' := by intro x y; simp only [Prod.snd_add]; ring
      map_smul' := by
        intro a x
        change -(2 * (a * x.2.2)) * c = a * (-(2 * x.2.2) * c)
        ring }
  cont := by
    fun_prop

/-- The folded phased quartic subtraction commutes with the normal sum
of the original addresses in every retained quartet. -/
theorem foldedReceiver_quarticReadout_hasSum_of_normalMass {I : Type*}
    (K : I → JetKernel chartCellFermi) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (hb : 1 ≤ Q.ρ) (hN : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (D : InfraredShellData) (l : ℕ) (α : Fin 4 → Fin 4) (q : Fin 4 → Momentum) :
    let p (U : JetKernel chartCellFermi) :=
      (preparedParentPrintedQuarticKernel D l (-(2 * (U.localReadout Q.s).quartic))).symbol 3 α q
    HasSum (fun i => p (K i)) (p (JetKernel.tsum K)) := by
  intro p
  let c := (preparedParentPrintedQuarticKernel D l 1).symbol 3 α q
  have hp (U : JetKernel chartCellFermi) : p U =
      foldedReceiver_quarticReadoutMap c (jetFlowLocalEncode (U.localReadout Q.s)) := by
    dsimp only [p]
    rw [phasedQuartic_smul_unit, JetKernel.symbol_smul]
    rfl
  simp only [hp]
  exact (foldedReceiver_quarticReadoutMap c).hasSum (readout_tsum_of_normal_mass K Q hκ hb hN)

private theorem foldedReceiver_reweight_tsum {I : Type*} {p : Fin 2 → Momentum}
    (K : I → JetKernel p) (κ s : ℝ) :
    wickJoinedReweight (JetKernel.tsum K) κ s = JetKernel.tsum (fun i => wickJoinedReweight (K i) κ s) := by
  apply JetKernel.ext_value
  funext n a x
  simp only [wickJoinedReweight, JetKernel.tsum, tsum_mul_left]

private theorem foldedReceiver_raw_normalMass_le {I : Type*} (D : InfraredShellData)
    (j : ℕ) (K : I → JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 ≤ κ) :
    (∑' i, (K i).normAt κ b (infraredScale D (j + 1))) ≤
      ∑' i, (wickJoinedReweight (K i) κ (infraredScale D j)).pretrimNorm κ b (infraredScale D j) := by
  have hs : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
  apply ENNReal.tsum_le_tsum
  intro i
  rw [infraredScale_succ]
  exact (wickNormAt_le_joinedNormAt (K i) κ b _ hκ (half_pos hs).le).trans
    (wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b _ hκ hs)

/-- The actual signed prepared terms have the expected sum on the
ordered quadratic diagonal and on all higher-degree plateau words.
The input mass is at the producing shell and the prepared mass is at
the receiver, as in the addressed successor. -/
theorem printedFixedRatioFolded_prepare_symbol_tsum_of_joinedPretrim (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ b : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ (j : ℕ), 1 ≤ j → ∀ {I : Type*} (K : I → JetKernel chartCellFermi),
        let s := infraredScale D j
        let l := j + 1
        let t := infraredScale D l
        (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) < ⊤ →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          let P := (printedFixedRatioFoldedProjectionCut D a w z false fresh line cut).prepare l
          let U := JetKernel.tsum (P ∘ K)
          let V := P (JetKernel.tsum K)
          (∑' i, (P (K i)).normAt κ b t) < ⊤ →
          (∀ (ω : Fin 2) (q : Momentum), momentumNorm q ≤ chartCellSamplingRadius D l →
            U.symbol 1 (jetQuadraticLabels ω) (fun _ => q) = V.symbol 1 (jetQuadraticLabels ω) (fun _ => q)) ∧
          ∀ (n : ℕ), 0 < n → ∀ (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → Momentum),
            JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius D l) α q →
            U.symbol (n + 1) α q = V.symbol (n + 1) α q := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioFolded_prepare_symbol_of_joinedPretrim D
  refine ⟨cap, hcap, ?_⟩
  intro κ b hκ hc hb j hj I K s l t hN a w z fresh line cut hcut P U V hP
  let N (X : JetKernel chartCellFermi) := (wickJoinedReweight X κ s).pretrimNorm κ b s
  let B := JetKernel.tsum K
  have hN₀ : N B < ⊤ := by
    unfold N B
    rw [foldedReceiver_reweight_tsum]
    exact (JetKernel.tsum_pretrimNorm_le _ _ _ _).trans_lt hN
  have hNi (i : I) : N (K i) < ⊤ := (ENNReal.le_tsum (f := fun i => N (K i)) i).trans_lt hN
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨κ, b, t, zero_lt_one.trans_le hb, ht⟩
  have hB : (∑' i, (K i).normAt κ b t) < ⊤ :=
    (foldedReceiver_raw_normalMass_le D j K hκ.le).trans_lt hN
  have hRaw := foldedReceiver_symbol_hasSum_of_normalMass K hκ.le Q.rho_pos ht hB
  have hOut := foldedReceiver_symbol_hasSum_of_normalMass (P ∘ K) hκ.le Q.rho_pos ht hP
  constructor
  · intro ω q hq
    let p (X : JetKernel chartCellFermi) :=
      let v := X.localReadout t
      preparedParentFoldedTaylorQuadraticLocal ((t : ℂ) * v.nu ω) (v.slope ω 0) (v.slope ω 1) q
    have hlocal : HasSum (fun i => p (K i)) (p B) :=
      foldedReceiver_quadraticReadout_hasSum_of_normalMass K Q hκ hb hB ω q
    have hX (X : JetKernel chartCellFermi) (hX : N X < ⊤) :
        (P X).symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
          X.symbol 1 (jetQuadraticLabels ω) (fun _ => q) - p X := by
      let v := X.localReadout t
      let c (ω : Fin 2) := (t : ℂ) * v.nu ω
      let J := preparedParentPrintedQuadraticStencil D l c v.slope
      have hr := H κ b hκ hc hb j hj X hX a w z fresh line cut hcut 0 _ _
        (jetPhysicalCarrier_quadratic ω q hq)
      have hL (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Position) :
          (preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))).value 2
            (fun i => (jetQuadraticLabels ω i, m i)) x = 0 := by
        exact freshQuartic_degree D l _ 2 _ _ (by decide)
      have hz : (preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))).symbol 1
          (jetQuadraticLabels ω) (fun _ => q) = 0 := by
        simp only [JetKernel.symbol, hL, zero_mul, tsum_zero, Finset.sum_const_zero]
      change (P X).symbol 1 _ _ = X.symbol 1 _ _ - J.symbol 1 _ _ +
        (preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))).symbol 1 _ _ -
        (preparedParentProjectionKernel D l X).symbol 1 _ _ at hr
      rw [hr, hz, add_zero, preparedParentProjectionKernel_symbol D l X ω q hq]
      have hp := preparedParentFoldedProjection_sameInput D l X ω q hq
      change X.symbol 1 _ _ - J.symbol 1 _ _ - (X.symbol 1 _ _ - p X) = _ at hp
      rw [← hp]
      ring
    change U.symbol 1 _ _ = (P B).symbol 1 _ _
    rw [hX B hN₀]
    exact (hOut 0 _ _).unique (((hRaw 0 _ _).sub hlocal).congr_fun (fun i => hX (K i) (hNi i)))
  · intro n hn α q hq
    have hX (X : JetKernel chartCellFermi) (hX : N X < ⊤) :
        (P X).symbol (n + 1) α q = X.symbol (n + 1) α q +
          (preparedParentPrintedQuarticKernel D l (-(2 * (X.localReadout t).quartic))).symbol (n + 1) α q := by
      have hr := H κ b hκ hc hb j hj X hX a w z fresh line cut hcut n α q hq
      change (P X).symbol (n + 1) α q = _ at hr
      rw [hr]
      unfold preparedParentPrintedQuadraticStencil preparedParentProjectionKernel
      rw [foldedTaylorQuadraticRow_symbol_zero _ _ (by omega),
        foldedTaylorQuadraticRow_symbol_zero _ _ (by omega), sub_zero, sub_zero]
    change U.symbol (n + 1) α q = (P B).symbol (n + 1) α q
    rw [hX B hN₀]
    by_cases hn₄ : n = 2
    · subst n
      have hlocal := foldedReceiver_quarticReadout_hasSum_of_normalMass K Q hκ hb hB D l α q
      exact (hOut 2 α q).unique (((hRaw 2 α q).add hlocal).congr_fun (fun i => hX (K i) (hNi i)))
    · have hz (X : JetKernel chartCellFermi) :
          (preparedParentPrintedQuarticKernel D l (-(2 * (X.localReadout t).quartic))).symbol (n + 1) α q = 0 := by
        have hv (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 2) → Position) :
            (preparedParentPrintedQuarticKernel D l (-(2 * (X.localReadout t).quartic))).value
              (n + 2) (fun i => (α i, m i)) x = 0 := freshQuartic_degree D l _ _ _ _ (by omega)
        simp only [JetKernel.symbol, hv, zero_mul, tsum_zero, Finset.sum_const_zero]
      rw [hz, add_zero]
      exact (hOut n α q).unique ((hRaw n α q).congr_fun (fun i => by
        change (P (K i)).symbol (n + 1) α q = _
        rw [hX (K i) (hNi i), hz, add_zero]))

end TiltedIsing.Impl.Reference.GMT17Printed
