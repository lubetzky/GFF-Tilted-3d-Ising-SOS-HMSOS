-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionCut
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingClass
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLocalSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import Mathlib.Tactic

/-! # The signed receiving subtraction in the folded Taylor schedule -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The actual prepared child before the projection cut has the full
signed subtraction symbol on the common cell plateau. The raw input
to the two localizations and the projection mark is the same kernel
(Lemma 5.23 [`lem:reference-localization-comparison`]). The finite norms justify all symbol additions. -/
theorem printedFixedRatioFolded_prepare_symbol_of_receivingClass
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh line cut l : ℕ)
    (hl : l < cut) (K : JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    let s := infraredScale D l
    let R := chartCellSamplingRadius D l
    let v := K.localReadout s
    let J := preparedParentPrintedQuadraticStencil D l (fun ω => (s : ℂ) * v.nu ω) v.slope
    let L := preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))
    let P := preparedParentProjectionKernel D l K
    let Q := printedPreparedReceivingRepresentative D l K
    let S := preparedParentProjectionSeed D l K
    K.FiniteAt κ b s → J.FiniteAt κ b s → L.FiniteAt κ b s →
    P.FiniteAt κ b s → Q.FiniteAt κ b s → S.FiniteAt κ b s →
    Q.LowEquivalent R ((K.add (J.smul (-1))).add L) →
    ∀ n (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ),
      JetPhysicalCarrier chartCellFermi R α q →
      ((printedFixedRatioFoldedProjectionCut D a w z false fresh line cut).prepare l K).symbol
        (n + 1) α q = K.symbol (n + 1) α q - J.symbol (n + 1) α q + L.symbol (n + 1) α q -
          P.symbol (n + 1) α q := by
  intro s R v J L P Q S hK hJ hL hP hQ hS hclass n α q hq
  let W := chartCellPhysicalWindow D l 0
  let _ : JetSamplingKernel := chartCellSampler
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hR : W.radius < Real.pi / 2 := chartCellSamplingRadius_lt D l
  have hsub := hclass.symbolEquivalent_of_finiteAt W hR hQ
    ((hK.add (hJ.smul (-1)) hs.le).add hL hs.le) hκ.le hb hs (n + 1) α q hq
  change Q.symbol (n + 1) α q = ((K.add (J.smul (-1))).add L).symbol (n + 1) α q at hsub
  have hmarkClass := preparedParentProjectionSeed_lowEquivalent_of_finiteAt D l K hκ hb hP
  have hmark := hmarkClass.symbolEquivalent_of_finiteAt W hR hS hP hκ.le hb hs (n + 1) α q hq
  change S.symbol (n + 1) α q = P.symbol (n + 1) α q at hmark
  change ((if l < cut then Q - foldedReceivingMark D false l K else Q).symbol (n + 1) α q) = _
  rw [ite_eq_left hl, show foldedReceivingMark D false l K = S by simp [foldedReceivingMark, S]]
  change (Q.add (S.smul (-1))).symbol (n + 1) α q = _
  calc
    _ = Q.symbol (n + 1) α q + (-1) * S.symbol (n + 1) α q := by
      rw [hQ.symbol_add (hS.smul (-1)) hκ.le hb hs, JetKernel.symbol_smul]
    _ = ((K.add (J.smul (-1))).add L).symbol (n + 1) α q + (-1) * P.symbol (n + 1) α q :=
      congrArg₂ (fun x y : ℂ => x + (-1) * y) hsub hmark
    _ = _ := by
      rw [(hK.add (hJ.smul (-1)) hs.le).symbol_add hL hκ.le hb hs,
        hK.symbol_add (hJ.smul (-1)) hκ.le hb hs, JetKernel.symbol_smul]
      ring

/-- In degree two the very same prepared child subtracts the folded
Taylor polynomial of the raw diagonal symbol on the whole receiver
plateau. The inherited quartic subtracts in degree four only. -/
theorem printedFixedRatioFolded_prepare_quadratic_symbol_of_receivingClass
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh line cut l : ℕ)
    (hl : l < cut) (K : JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    let s := infraredScale D l
    let R := chartCellSamplingRadius D l
    let v := K.localReadout s
    let c (ω : Fin 2) := (s : ℂ) * v.nu ω
    let J := preparedParentPrintedQuadraticStencil D l c v.slope
    let L := preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))
    let P := preparedParentProjectionKernel D l K
    let Q := printedPreparedReceivingRepresentative D l K
    let S := preparedParentProjectionSeed D l K
    K.FiniteAt κ b s → J.FiniteAt κ b s → L.FiniteAt κ b s →
    P.FiniteAt κ b s → Q.FiniteAt κ b s → S.FiniteAt κ b s →
    Q.LowEquivalent R ((K.add (J.smul (-1))).add L) →
    ∀ (ω : Fin 2) (q : ℝ × ℝ), momentumNorm q ≤ R →
      ((printedFixedRatioFoldedProjectionCut D a w z false fresh line cut).prepare l K).symbol
        1 (jetQuadraticLabels ω) (fun _ => q) =
        K.symbol 1 (jetQuadraticLabels ω) (fun _ => q) -
          preparedParentFoldedTaylorQuadraticLocal (c ω) (v.slope ω 0) (v.slope ω 1) q := by
  intro s R v c J L P Q S hK hJ hL hP hQ hS hclass ω q hq
  have h := printedFixedRatioFolded_prepare_symbol_of_receivingClass D a w z fresh line cut l hl K
    hκ hb hK hJ hL hP hQ hS hclass 0 (jetQuadraticLabels ω) (fun _ => q)
    (jetPhysicalCarrier_quadratic ω q hq)
  change _ = K.symbol 1 _ _ - J.symbol 1 _ _ + L.symbol 1 _ _ - P.symbol 1 _ _ at h
  have hL₀ : L.symbol 1 (jetQuadraticLabels ω) (fun _ => q) = 0 := by
    have hz (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) : L.value 2 α x = 0 :=
      freshQuartic_degree D l _ 2 α x (by decide)
    simp only [JetKernel.symbol, hz, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hP' : P.symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
      preparedParentFoldedProjectionSymbol (c ω) (v.slope ω 0) (v.slope ω 1) (chartCellMomentum q) :=
    preparedParentProjectionKernel_symbol D l K ω q hq
  rw [h, hL₀, hP', add_zero]
  have he := preparedParentFoldedProjection_sameInput D l K ω q hq
  change (K.symbol 1 _ _ - J.symbol 1 _ _) -
    (K.symbol 1 _ _ - preparedParentFoldedTaylorQuadraticLocal (c ω) (v.slope ω 0) (v.slope ω 1) q) = _ at he
  rw [← he]
  ring

/-- The actual mixed schedule has the signed receiving subtraction on
its entire plateau whenever the original joined pretrim norm is finite.
The radius parameter for the norm is chosen before the depth and input. -/
theorem printedFixedRatioFolded_prepare_symbol_of_joinedPretrim (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ b : ℝ), 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ (j : ℕ), 1 ≤ j → ∀ (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let l := j + 1
        let t := infraredScale D l
        let v := K.localReadout t
        let J := preparedParentPrintedQuadraticStencil D l (fun ω => (t : ℂ) * v.nu ω) v.slope
        let L := preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))
        let P := preparedParentProjectionKernel D l K
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          ∀ n (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ),
            JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius D l) α q →
            ((printedFixedRatioFoldedProjectionCut D a w z false fresh line cut).prepare l K).symbol
              (n + 1) α q = K.symbol (n + 1) α q - J.symbol (n + 1) α q + L.symbol (n + 1) α q -
                P.symbol (n + 1) α q := by
  obtain ⟨cC, hcC, HC⟩ := printedPreparedReceivingRepresentative_lowEquivalent_subtraction_of_joinedPretrim D
  obtain ⟨cQ, hcQ, HQ⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨cJ, hcJ, HJ⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  obtain ⟨_, cL, _, hcL, HL⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨cP, _, hcP, _, HP⟩ := preparedParentProjectionKernel_normAt_le D
  obtain ⟨cS, hcS, HS⟩ := preparedParentProjectionSeed_joinedNormAt_le D
  refine ⟨min (min cC cQ) (min (min cJ cL) (min cP cS)),
    lt_min (lt_min hcC hcQ) (lt_min (lt_min hcJ hcL) (lt_min hcP hcS)), ?_⟩
  intro κ b hκ hcap hb j hj K s l t v J L P hN a w z fresh line cut hcut n α q hq
  have hCQ := hcap.trans (min_le_left _ _)
  have hJP := hcap.trans (min_le_right _ _)
  have hJL := hJP.trans (min_le_left _ _)
  have hPS := hJP.trans (min_le_right _ _)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hl : 2 ≤ l := Nat.succ_le_succ hj
  have hk : wickJoinedNormAt K κ b t ≤ (wickJoinedReweight K κ s).pretrimNorm κ b s := by
    rw [show t = s / 2 from infraredScale_succ D j]
    exact wickJoinedNormAt_half_le_reweight_pretrim K κ b s hκ.le hs
  have hK : K.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt K κ b t hκ.le ht.le).trans_lt (hk.trans_lt hN)
  have hJ : J.FiniteAt κ b t := HJ D l κ b hκ.le (hJL.trans (min_le_left _ _)) _ _
  have hL : L.FiniteAt κ b t :=
    (HL D l (by omega) κ b (hJL.trans (min_le_right _ _)) _).trans_lt ENNReal.ofReal_lt_top
  have hP : P.FiniteAt κ b t :=
    (HP l hl κ b hκ.le (hPS.trans (min_le_left _ _)) K).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_, _, HQt⟩ := HQ κ hκ (hCQ.trans (min_le_right _ _))
  obtain ⟨_, _, HSt⟩ := HS κ hκ (hPS.trans (min_le_right _ _))
  let Q := printedPreparedReceivingRepresentative D l K
  let S := preparedParentProjectionSeed D l K
  have hQ : Q.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt Q κ b t hκ.le ht.le).trans_lt
      ((HQt b hb j K hN).2.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN))
  have hS : S.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt S κ b t hκ.le ht.le).trans_lt
      ((HSt b hb j hj K).2.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN))
  have hclass := HC κ hκ (hCQ.trans (min_le_left _ _)) b hb j K hN
  exact printedFixedRatioFolded_prepare_symbol_of_receivingClass D a w z fresh line cut l hcut K
    hκ (zero_lt_one.trans_le hb) hK hJ hL hP hQ hS hclass n α q hq

private theorem foldedProjectionKernel_exactSupport (D : InfraredShellData) (l : ℕ)
    (hl : 1 ≤ l) (K : JetKernel chartCellFermi) :
    (preparedParentProjectionKernel D l K).ExactMomentumSupport (chartCellSamplingRadius D l) := by
  unfold preparedParentProjectionKernel
  exact foldedQuadraticRow_exactMomentumSupport D hl _

private theorem foldedStencil_exactSupport (D : InfraredShellData) (l : ℕ)
    (hl : 1 ≤ l) (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) :
    (preparedParentPrintedQuadraticStencil D l c v).ExactMomentumSupport (chartCellSamplingRadius D l) := by
  unfold preparedParentPrintedQuadraticStencil
  exact foldedQuadraticRow_exactMomentumSupport D hl _

/-- Applying the actual folded Taylor receiving preparation preserves
ordinary momentum conservation of the raw child on the receiver
plateau. All three signed local terms conserve separately. -/
theorem printedFixedRatioFolded_prepare_exactSupport_of_joinedPretrim (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ b : ℝ), 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ (j : ℕ), 1 ≤ j → ∀ (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let l := j + 1
        let R := chartCellSamplingRadius D l
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ → K.ExactMomentumSupport R →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          (((printedFixedRatioFoldedProjectionCut D a w z false fresh line cut).prepare l K).ExactMomentumSupport
            R) := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioFolded_prepare_symbol_of_joinedPretrim D
  refine ⟨cap, hcap, ?_⟩
  intro κ b hκ hk hb j hj K s l R hN hK a w z fresh line cut hcut n α q hq hn
  let T := (printedFixedRatioFoldedProjectionCut D a w z false fresh line cut).prepare l K
  change T.symbol n α q ≠ 0 at hn
  cases n with
  | zero =>
    exact (hn (T.symbol_eq_zero_of_not_supported 0 α q (by norm_num))).elim
  | succ n =>
    let t := infraredScale D l
    let v := K.localReadout t
    let J := preparedParentPrintedQuadraticStencil D l (fun ω => (t : ℂ) * v.nu ω) v.slope
    let L := preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))
    let P := preparedParentProjectionKernel D l K
    have hl : 1 ≤ l := Nat.succ_pos j
    have hJ : J.ExactMomentumSupport R := foldedStencil_exactSupport D l hl _ v.slope
    have hL : L.ExactMomentumSupport R := preparedParentPrintedQuarticKernel_exactMomentumSupport D hl _
    have hP : P.ExactMomentumSupport R := foldedProjectionKernel_exactSupport D l hl K
    have he := H κ b hκ hk hb j hj K hN a w z fresh line cut hcut n α q hq
    change T.symbol (n + 1) α q = K.symbol (n + 1) α q - J.symbol (n + 1) α q +
      L.symbol (n + 1) α q - P.symbol (n + 1) α q at he
    by_contra hzero
    apply hn
    rw [he, not_ne_iff.mp (mt (hK (n + 1) α q hq) hzero),
      not_ne_iff.mp (mt (hJ (n + 1) α q hq) hzero),
      not_ne_iff.mp (mt (hL (n + 1) α q hq) hzero),
      not_ne_iff.mp (mt (hP (n + 1) α q hq) hzero)]
    simp

end TiltedIsing.Impl.Reference.GMT17Printed
