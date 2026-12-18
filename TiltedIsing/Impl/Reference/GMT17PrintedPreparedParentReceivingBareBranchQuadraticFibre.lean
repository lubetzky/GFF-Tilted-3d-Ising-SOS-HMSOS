-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteTransport
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTest
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
import Mathlib.Tactic

/-! # The prepared two-leg branch on the receiving packet -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem branchQuadratic_normalized_stencil_pairing (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
      (q : Probe 1 2),
      let K := (printedPreparedBareBranchRawQuadratic D a k children).normalize (1 + (z : ℂ))
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun w => (t : ℂ) * v.nu w) v.slope
      let τ : ShellTree 0 := ⟨k + 1, children⟩
      let F := printedPreparedTopPlacementSymbol a τ 0
      let P := printedPreparedTopPreparedQuadraticSymbol a z τ
      J.lowForm 0 (preparedParentCellProbe D q) = printedPreparedFibreFactor 2 *
        (rescaleEven z 0 * (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
          ∑ γ, torusPairing (preparedParentChargeProbe q γ) (P γ)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_branchQuadratic_stencil_pairing_all D
  refine ⟨r, hr, ?_⟩
  intro a z ha k children q K t v J τ F P
  have hJ := normalizedQuadratic_stencil_eq_smul D 1
    (printedPreparedBareBranchRawQuadratic D a k children) (1 + (z : ℂ)) t
  change J = _ at hJ
  rw [hJ, JetKernel.lowForm_smul, H a ha k children q]
  have h := branchQuadratic_subtraction_pairing a 0 τ q
  have hz := branchQuadratic_subtraction_pairing a z τ q
  dsimp only at h hz
  have h0 : rescaleEven 0 0 = 1 := by simp [rescaleEven]
  have hn : (1 + (z : ℂ))⁻¹ = rescaleEven z 0 := by simp [rescaleEven, Complex.ofReal_add]
  rw [h0, one_mul, one_mul] at h
  rw [hn, h, hz]
  ring

/-- The two-leg subtraction on each actual normalized shell-one address
sums to the printed sine subtraction on the same packet. -/
theorem printedPreparedBare_branchQuadratic_sum_stencil_pairing (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (q : Probe 1 2),
        let O := printedPreparedTopOutput D a
        let t := infraredScale D 1
        let φ := preparedParentCellProbe D q
        let τ : ShellTree 0 := ⟨k + 1, children⟩
        let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
        let raw := printedPreparedTopPlacementSymbol a τ 0
        letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
        let K (i : PrintedPreparedBareBranchSector children 0) :=
          (O.term (.inr (.inr ⟨k, i.val, children⟩))).normalize (1 + (z : ℂ))
        let J (i : PrintedPreparedBareBranchSector children 0) :=
          preparedParentPrintedQuadraticStencil D 1
            (fun w => (t : ℂ) * ((K i).localReadout t).nu w) ((K i).localReadout t).slope
        (∑ i : PrintedPreparedBareBranchSector children 0, (J i).lowForm 0 φ) =
          printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
            (rescaleEven z 0 * torusPairing (preparedParentChargeProbe q γ) (raw γ) -
              ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
                (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) := by
  obtain ⟨r₀, hr₀, H⟩ := branchQuadratic_normalized_stencil_pairing D
  obtain ⟨cap₁, b, hcap₁, hb, Hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨cap₂, hcap₂, Hstencil⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  let κ := min cap₁ cap₂
  have hκ : 0 < κ := lt_min hcap₁ hcap₂
  obtain ⟨A, r₁, _, hr₁, Hseed⟩ := Hseed κ b hκ (min_le_left _ _) le_rfl
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a z ha hz k children q O t φ τ past raw
  letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
  intro K J
  let I := PrintedPreparedBareBranchSector children 0
  let s := infraredScale D 0
  let U := JetKernel.finSum K
  let L := JetKernel.finSum J
  let S := preparedParentPrintedQuadraticStencil D 1 (fun w => (t : ℂ) * (U.localReadout t).nu w)
    (U.localReadout t).slope
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hK (i : I) : (K i).FiniteAt κ b t := by
    have h := (Hseed a z (ha.trans_le (min_le_right _ _)) hz).1 (.inr (.inr ⟨k, i.val, children⟩))
    have hKn : wickJoinedNormAt (K i) κ b t ≤ (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
      rw [show t = s / 2 from infraredScale_succ D 0]
      exact wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b s hκ.le hs
    exact (wickNormAt_le_joinedNormAt (K i) κ b t hκ.le ht.le).trans_lt (hKn.trans_lt h)
  have hJ (i : I) : (J i).FiniteAt κ b t :=
    Hstencil D 1 κ b hκ.le (min_le_right _ _) _ _
  have hS : S.FiniteAt κ b t := Hstencil D 1 κ b hκ.le (min_le_right _ _) _ _
  have hL : L.FiniteAt κ b t := (JetKernel.finSum_normAt_le J κ b t ht.le).trans_lt
    (ENNReal.sum_lt_top.mpr (fun i _ => hJ i))
  have hLz (n : ℕ) (hn : n ≠ 2) (α : Fin n → JetLeg) (x : Fin n → Position) :
      L.value n α x = 0 := by
    change (∑ i, (J i).value n α x) = 0
    exact Finset.sum_eq_zero fun i _ => preparedParentQuadraticRow_value_of_ne_two _ n hn α x
  have hSz (n : ℕ) (hn : n ≠ 2) (α : Fin n → JetLeg) (x : Fin n → Position) :
      S.value n α x = 0 := preparedParentQuadraticRow_value_of_ne_two _ n hn α x
  have hread := jetPropagatorMark_readout_finSum K (fun _ => 1) κ b t t hκ hb' ht hK
  simp only [JetKernel.oneStep_smul_one, one_smul] at hread
  change jetFlowLocalEncode (U.localReadout t) = _ at hread
  have hν (w : Fin 2) : (U.localReadout t).nu w = ∑ i, ((K i).localReadout t).nu w := by
    have h := congrArg (fun x => x.1 w) hread
    simpa [jetFlowLocalEncode, Prod.fst_sum, Finset.sum_apply] using h
  have hv (w i : Fin 2) : (U.localReadout t).slope w i = ∑ j, ((K j).localReadout t).slope w i := by
    have h := congrArg (fun x => x.2.1 w i) hread
    simpa [jetFlowLocalEncode, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using h
  have hbox (w : Fin 2) (p : Momentum) (hp : momentumNorm p ≤ chartCellSamplingRadius D 1) :
      L.symbol 1 (jetQuadraticLabels w) (fun _ => p) = S.symbol 1 (jetQuadraticLabels w) (fun _ => p) := by
    have hsum := jetPropagatorMark_symbol_finSum J (fun _ => 1) κ b t hκ.le hb' ht hJ 0
      (jetQuadraticLabels w) (fun _ => p)
    simp only [JetKernel.oneStep_smul_one, one_mul] at hsum
    change L.symbol 1 (jetQuadraticLabels w) (fun _ => p) = _ at hsum
    rw [hsum]
    have hJs (i : I) : (J i).symbol 1 (jetQuadraticLabels w) (fun _ => p) =
        preparedParentPrintedQuadraticLocal ((t : ℂ) * ((K i).localReadout t).nu w)
          (((K i).localReadout t).slope w 0) (((K i).localReadout t).slope w 1) p :=
      preparedParentPrintedQuadraticStencil_symbol D 1 _ _ w p hp
    change _ = (preparedParentPrintedQuadraticStencil D 1 _ _).symbol 1 (jetQuadraticLabels w) (fun _ => p)
    rw [preparedParentPrintedQuadraticStencil_symbol D 1 _ _ w p hp]
    simp_rw [hJs]
    simp only [hν, hv, preparedParentPrintedQuadraticLocal, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hφ := preparedParentCellProbe_summableFirst D le_rfl q
  have heq := quadratic_symbolEquivalent_of_diagonal D L S hLz hSz hbox
  have hform := heq.lowEquivalent_of_finiteAt (chartCellSamplingRadius_pos D 1)
    ((chartCellSamplingRadius_lt D 1).trans (by linarith [Real.pi_pos])) hL hS hκ.le hb' ht 0 φ hφ
  rw [← finSum_lowForm_of_finiteAt J hκ.le hb' ht hJ φ hφ]
  change L.lowForm 0 φ = _
  rw [hform]
  have hU : U = (printedPreparedBareBranchRawQuadratic D a k children).normalize (1 + (z : ℂ)) := by
    apply JetKernel.ext_value
    funext n α x
    change (∑ i : I, (1 + (z : ℂ))⁻¹ ^ (n / 2) * (O.term (.inr (.inr ⟨k, i.val, children⟩))).value n α x) =
      (1 + (z : ℂ))⁻¹ ^ (n / 2) * ∑ i : I, (O.term (.inr (.inr ⟨k, i.val, children⟩))).value n α x
    rw [Finset.mul_sum]
  have hSread := H a z (ha.trans_le (min_le_left _ _)) k children q
  have hSread' : S.lowForm 0 φ = printedPreparedFibreFactor 2 *
      (rescaleEven z 0 * (∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (raw γ)) -
        ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
          (printedPreparedTopPreparedQuadraticSymbol a z τ γ)) := by
    simpa only [S, hU] using hSread
  rw [hSread']
  have hp (γ : Fin 2 → Fin 4) :
      (∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) =
      torusPairing (preparedParentChargeProbe q γ) (printedPreparedTopPreparedQuadraticSymbol a z τ γ) := by
    let qγ := preparedParentChargeProbe q γ
    have hγ : qγ.color = γ := rfl
    have hpair := printedPreparedTopPreparedQuadraticSymbol_pairing a z τ qγ
    rw [hγ] at hpair
    exact hpair
  simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The actual shell-one two-leg receiving fibre of a shell-zero
branch equals the full printed prepared placement value, tested on any
ordered outgoing packet in the complex charge basis. -/
theorem printedPreparedShellOneBareBranchFibre_hasSum_quadratic (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (q : Probe 1 2),
        let S := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨k + 1, children⟩
        let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
        HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
          (S.term i.val).lowForm 0 (preparedParentCellProbe D q))
          (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
            ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) := by
  obtain ⟨cap₀, b, hcap₀, hb, Hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨cap₁, hcap₁, Hquad⟩ := printedPreparedReceivingQuadratic D
  let κ := min cap₀ cap₁
  have hκ : 0 < κ := lt_min hcap₀ hcap₁
  obtain ⟨_, r₀, _, hr₀, Hseed⟩ := Hseed κ b hκ (min_le_left _ _) le_rfl
  obtain ⟨_, _, Hquad⟩ := Hquad κ hκ (min_le_right _ _)
  obtain ⟨r₁, hr₁, Hraw⟩ := printedPreparedTopBranchFibre_hasSum_physical D
  obtain ⟨r₂, hr₂, Hstencil⟩ := printedPreparedBare_branchQuadratic_sum_stencil_pairing D
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), ?_⟩
  intro a z ha hz k children q S τ past
  letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
  let φ := preparedParentCellProbe D q
  let O := printedPreparedTopOutput D a
  let t := infraredScale D 1
  let I := PrintedPreparedBareBranchSector children 0
  let R (i : I) := O.term (.inr (.inr ⟨k, i.val, children⟩))
  let K (i : I) := (R i).normalize (1 + (z : ℂ))
  let J (i : I) := preparedParentPrintedQuadraticStencil D 1
    (fun w => (t : ℂ) * ((K i).localReadout t).nu w) ((K i).localReadout t).slope
  have hφ := preparedParentCellProbe_summableFirst D le_rfl q
  have hn (i : I) : (K i).lowForm 0 φ = rescaleEven z 0 * (R i).lowForm 0 φ := by
    rw [← JetKernel.lowForm_smul]
    have hv : (K i).value 2 = ((R i).smul (rescaleEven z 0)).value 2 := by
      funext α x
      change (1 + (z : ℂ))⁻¹ ^ (2 / 2 : ℕ) * (R i).value 2 α x =
        rescaleEven z 0 * (R i).value 2 α x
      simp [rescaleEven, Complex.ofReal_add]
    simp only [JetKernel.lowForm, Nat.zero_add, hv]
  have hPrep (i : I) :
      (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 0 φ =
        rescaleEven z 0 * (R i).lowForm 0 φ - (J i).lowForm 0 φ := by
    have hK := (Hseed a z (ha.trans_le (min_le_left _ _)) hz).1 (.inr (.inr ⟨k, i.val, children⟩))
    have hQ := (Hquad b hb 0 (K i) hK).2.2 φ hφ
    change (((chartTwoStartUnitCandidate D).rem 1 (K i)).add
      (printedPreparedQuadraticCorrection D 1 (K i))).lowForm 0 φ =
        (K i).lowForm 0 φ - (J i).lowForm 0 φ at hQ
    rw [printedPreparedReceivingRepresentative_lowForm_quadratic, hQ, hn]
  have h := printedPreparedShellOneBareBranchFibre_hasSum_sector D a z k children 0 q
  change HasSum _ (∑ i : I, (printedPreparedReceivingRepresentative D 1 (K i)).lowForm 0 φ) at h
  have hR := (printedPreparedTopBranchFibre_hasSum_sector D a k children 0 q).unique
    (Hraw a (ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))) k children 0 q)
  change (∑ i : I, (R i).lowForm 0 φ) = _ at hR
  let F := printedPreparedTopPlacementSymbol a τ 0
  have hP (γ : Fin 2 → Fin 4) :
      (∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
        ((τ.words a 0 past 0 p).symbol 0 γ)) =
      torusPairing (preparedParentChargeProbe q γ) (F γ) := by
    let qγ := preparedParentChargeProbe q γ
    have hγ : qγ.color = γ := rfl
    have hp := printedPreparedTopPlacementSymbol_pairing a τ 0 qγ
    rw [hγ] at hp
    exact hp
  have hR' : (∑ i : I, (R i).lowForm 0 φ) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (F γ) :=
    hR.trans (congrArg (printedPreparedFibreFactor 2 * ·)
      (Finset.sum_congr rfl fun γ _ => hP γ))
  have hJ := Hstencil a z (ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hz k children q
  change (∑ i : I, (J i).lowForm 0 φ) = _ at hJ
  simp_rw [hPrep] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hR', hJ, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  let A := ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ)
  let B := ∑ γ : Fin 2 → Fin 4,
    ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)
  let β := printedPreparedFibreFactor 2
  have he : rescaleEven z 0 * (β * A) - β * (rescaleEven z 0 * A - B) = β * B := by ring
  exact he ▸ h

end TiltedIsing.Impl.Reference.GMT17Printed
