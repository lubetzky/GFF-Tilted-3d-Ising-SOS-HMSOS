-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorIncomingBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2RunningPairing
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorWorkingF54
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceCaps
import Mathlib.Tactic

/-! # The common incoming budgets and their dictionary -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Weak51
open scoped ENNReal

/-- Weaken the degree reserve while retaining the strict empty-word
budget, both ordinary preparations, and every marked sector. -/
theorem incomingBudget_mono_degree (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ)
    {κ ρ ρ' c₁ cΓ η ε : ℝ} (hρ' : 0 ≤ ρ') (hρ : ρ' ≤ ρ) :
    IncomingBudget A V K κ ρ c₁ cΓ η ε k →
    IncomingBudget A V K κ ρ' c₁ cΓ η ε k := by
  intro h
  obtain ⟨hHist, hNorm, hIntegrated, ⟨x,hx,hSmall,hNative,hSampled,hOrd⟩, hMarked⟩ := h
  let s := infraredScale (physicalNativeShellChart A).shell k
  let U := sourceInput A V K k
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  have hNormMono (J : JetKernel A.shell.p) : J.normAt κ ρ' s ≤ J.normAt κ ρ s :=
    physicalT2_normAt_degree_mono J κ hρ' hρ hs
  have hRow {m : ℕ} (typ : Fin m → Fin 3) (u : Σ n, CorrectionPositiveWord n m) :
      correctionSectorRow U typ κ ρ' s u ≤ correctionSectorRow U typ κ ρ s u := by
    unfold correctionSectorRow
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ' hρ _)
      (Real.rpow_nonneg hs.le _)) ?_
    unfold correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hS {m : ℕ} (typ : Fin m → Fin 3) : Summable (correctionSectorRow U typ κ ρ' s) :=
    (hMarked _ typ).of_nonneg_of_le (physicalT2_sectorRow_nonneg U typ hρ' hs) (hRow typ)
  refine ⟨hHist, (hNormMono _).trans_lt hNorm, (hNormMono _).trans_lt hIntegrated,
    ⟨x,hx,hSmall,(hNormMono _).trans hNative,(hNormMono _).trans hSampled,?_⟩, fun _ => hS⟩
  exact ((hS _).tsum_le_tsum (hRow _) (hMarked _ _)).trans_lt hOrd

/-- With the ordinary preparations controlled at each depth, the marked
input sectors at zero pay both positive-depth marked input budgets.
Each source transport spends a factor of eight in the degree weight. -/
theorem incomingBudget_through_two_of_preparedNorms :
    ∃ κCap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw)
    {κ ρ c₁ cΓ cP η ε : ℝ}, 0 < κ → κ ≤ κCap → 0 < ρ →
    0 ≤ c₁ → 0 < cΓ →
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    let h := PhysicalT2BulkHistory.state A V
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let s := infraredScale D.shell
    let degree (k : ℕ) := ρ/8^k
    (∀ k < 2, Real.sqrt cΓ / degree k ≤ 1/8) →
    (∀ k < 2, SourceMergerRowBounds (sourceRGRescaledPairing (C.pair (h k).1) (s k))
      κ (s k) c₁ cΓ cP) →
    (∀ k < 2, 1/2 ≤ ‖PhysicalT2BulkHistory.divisor A V k‖) →
    (∀ k ≤ 2,
      (∀ i, ‖((h k).1 i).2‖ ≤ η ∧ ‖((h k).1 i).1.2.2‖ ≤ ε) ∧
      (PhysicalT2BulkHistory.normalized A V k).FiniteAt κ (degree k) (s k) ∧
      (coefficientRgSampledIntegratedKernel D g H V k).FiniteAt κ (degree k) (s k) ∧
      ∃ x > 0, 2*(c₁/cΓ)*x < 1 ∧
        (PhysicalT2BulkHistory.input A V k).normAt κ (degree k) (s k) < ENNReal.ofReal x ∧
        (sourceRGSampledSourceFreeInput D g H V k).normAt κ (degree k) (s k) ≤ ENNReal.ofReal x) →
    PhysicalT2SourceCovariant A.shell.p (sourceInput A V K 0) →
    (∀ m, 0 < m → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow (sourceInput A V K 0) typ κ (degree 0) (s 0))) →
    ∀ k ≤ 2, IncomingBudget A V K κ (ρ/64) c₁ cΓ η ε k := by
  obtain ⟨κCap,hκCap,hF54⟩ := physicalT3_uniformF54_mass_finite_succ
  refine ⟨κCap,hκCap,?_⟩
  intro A V K κ ρ c₁ cΓ cP η ε hκ hκCap' hρ hc₁ hcΓ
    D C h g H s degree hGram hPair hDen hOrd hCov hMarked
  have hDegree (k : ℕ) : 0 < degree k := div_pos hρ (by positivity)
  have assemble (k : ℕ) (hk : k ≤ 2)
      (hM : ∀ m, 0 < m → ∀ typ : Fin m → Fin 3,
        Summable (correctionSectorRow (sourceInput A V K k) typ κ (degree k) (s k))) :
      IncomingBudget A V K κ (degree k) c₁ cΓ η ε k := by
    obtain ⟨hHist, hN, hI, x, hx, hSmall, hNative, hSampled⟩ := hOrd k hk
    exact incomingBudget_of_norms_and_positiveSectors A V K k
      (hDegree k).le hx hSmall hHist hN hI hNative hSampled hM
  have hCovAt (k : ℕ) : PhysicalT2SourceCovariant A.shell.p (sourceInput A V K k) := by
    induction k with
    | zero => exact hCov
    | succ k ih => exact sourceInput_covariant_succ A V K k ih
  have hBudget (k : ℕ) (hk : k ≤ 2) : IncomingBudget A V K κ (degree k) c₁ cΓ η ε k := by
    induction k with
    | zero => exact assemble 0 hk hMarked
    | succ j ih =>
      have hj : j < 2 := Nat.lt_of_succ_le hk
      have hRows := orderedSector_summable_of_incomingBudget A V K j
        (hDegree j) hc₁ hcΓ (hGram j hj) (hPair j hj) (hCovAt j) (ih (Nat.le_of_lt hj))
      apply assemble (j+1) hk
      intro m hm typ
      have h := positiveSectors_succ_of_orderedMass A V K j hκ.le
        (div_pos (hDegree j) (by norm_num : (0 : ℝ) < 4)) (hF54 κ hκ hκCap' D C.loc j) (hDen j hj) (hCovAt j)
        (fun t => hRows _ t) hm typ
      have hWeight : degree (j+1) = degree j/4/2 := by
        dsimp only [degree]
        rw [pow_succ, div_mul_eq_div_div]
        ring
      simpa only [hWeight] using h
  intro k hk
  apply incomingBudget_mono_degree A V K k (by positivity) ?_ (hBudget k hk)
  apply div_le_div_of_nonneg_left hρ.le (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hk).trans_eq (by norm_num)

/-- The dictionary uses incoming budgets at any positive spatial
weight below the pairing cap and any degree weight above the Gram reserve. -/
theorem bulkDictionary_of_budgets_on_member_of_workingExponent (support : ℝ) (hsupport : 0 < support) :
    ∃ cap κCap ρMin c₁ cΓ η ε : ℝ, 0 < cap ∧ 0 < κCap ∧ 0 < ρMin ∧
      0 < c₁ ∧ 0 < cΓ ∧ 0 < η ∧ η ≤ 1/4 ∧ 0 < ε ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κCap → ρMin ≤ ρ →
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (j : ℕ)
      (V : JetKernel (movingNativeChart (P.O i y)).shell.p) (K : PosWord → Raw),
      let A := movingNativeChart (P.O i y)
      (∀ k ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε k) →
      (∀ k ≤ j+1, SlowQuotientAt A V k) ∧
      (∀ k ≤ j, FieldUnitsAt A V k ∧ ‖PhysicalT2BulkHistory.divisor A V k - 1‖ ≤ 1/96) ∧
      (∀ {T : RGTorusShape} {E : Finset CoefficientRgEdge}
        (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ), k ≤ j →
        PhysicalT2SourceCovariant A.shell.p (sourceInput A V K k) → SourceRows (E := E) G A V K k) := by
  obtain ⟨S₀,η₀,κCap,c₁,cΓ,_,hS₀,hη₀,hκCap,hc₁,hcΓ,_,hShell⟩ :=
    physicalT2_runningPairingBudgets_of_supportBound support hsupport
  obtain ⟨S₁,η₁,ε,hS₁,hη₁,hη₁',hε,hUnits⟩ := fieldUnitsAt_of_member support hsupport
  let ρMin := 16 * Real.sqrt cΓ + 1
  have hρMin : 0 < ρMin := by unfold ρMin; positivity
  refine ⟨min S₀ S₁, κCap, ρMin, c₁, cΓ, min η₀ η₁, ε, lt_min hS₀ hS₁, hκCap, hρMin,
    hc₁, hcΓ, lt_min hη₀ hη₁, (min_le_right _ _).trans (hη₁'.trans (by norm_num)), hε, ?_⟩
  intro κ ρ hκ hκCap' hρMin'
  have hρ := hρMin.trans_le hρMin'
  have hGram : 4 * (Real.sqrt cΓ / ρ) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hρ]
    dsimp only [ρMin] at hρMin'
    linarith only [hρMin']
  have hCmp : (2 * ‖(1 : ℂ)‖)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve (1 : ℂ) (by simp)]
  intro W s b P hs i y j V K A hBudget
  have hField (k : ℕ) (hk : k ≤ j) :
      FieldUnitsAt A V k ∧ ‖PhysicalT2BulkHistory.divisor A V k - 1‖ ≤ 1/96 :=
    hUnits W s b P (hs.trans (min_le_right _ _)) i y k V
      (fun t => ⟨((hBudget k hk).1 t).1.trans (min_le_right _ _), ((hBudget k hk).1 t).2⟩)
  have hBounds (k : ℕ) (hk : k ≤ j) :=
    hShell i.val (P.fast i) rfl (P.support_eq i).le (hs.trans (min_le_left _ _)) y
      (P.O i y) (P.chart i y) k (PhysicalT2BulkHistory.state A V k).1
      (fun t => ((hBudget k hk).1 t).1.trans (min_le_left _ _))
  have hBound (k : ℕ) (hk : k ≤ j) :
      SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
        (PhysicalT2BulkHistory.shells A V k) := by
    obtain ⟨⟨hSupport, ⟨Q⟩⟩, hSmooth⟩ := (hBounds k hk).1
    exact ⟨⟨hSupport, ⟨Q.shrinkSpatialExponent hκ.le hκCap'⟩⟩, hSmooth⟩
  refine ⟨?_, hField, ?_⟩
  · have hAction (k : ℕ) (hk : k ≤ j+1) : ActionAt A V k := by
      induction k with
      | zero => exact ⟨JetKernel.LowEquivalent.refl _ _, rfl⟩
      | succ k ih =>
        have hk' : k ≤ j := Nat.le_of_succ_le_succ hk
        obtain ⟨hLocal,hB,hL,⟨x,hx,hSmall,hIn₁,hIn₂,hOrd⟩,hMarked⟩ := hBudget k hk'
        have hSmall' : c₁/cΓ*x ≤ 1 := by
          rw [mul_assoc] at hSmall
          linarith
        have hζ := (hField k hk').2
        have hReserve : (2 * ‖PhysicalT2BulkHistory.divisor A V k‖)^(-(1/2 : ℝ)) +
            4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
          linarith [jetSharp_normalization_reserve _ hζ]
        exact actionAt_succ_of_shellBounds A V k hκ hρ hx hSmall' hReserve hCmp hζ (hBound k hk')
          hB hL hIn₁ hIn₂ (ih (Nat.le_of_succ_le hk))
    exact fun k hk => (hAction k hk).2
  · intro T E G k hk hCov
    obtain ⟨_,_,_,⟨x,_,hSmall,_,_,hOrd⟩, hMarked⟩ := hBudget k hk
    let D := SourceMergerRowBounds.ofRescaled (Classical.choice (hBound k hk).1.2)
      (fun u v => (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκCap' (Real.sqrt_nonneg _)))
        (norm_nonneg _)).trans ((hBounds k hk).2 u v))
    exact sourceRows_of_inputSectorMass G A V K k hκ.le hρ hc₁.le hcΓ
      (by linarith only [hGram]) hSmall D hCov (fun typ => hMarked _ typ) hOrd

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
