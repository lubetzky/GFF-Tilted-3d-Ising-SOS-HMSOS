-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceivingSymbol
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedQuadraticTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedQuarticWords
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import Mathlib.Tactic

/-! # Physical-to-folded transport at the receiving subtraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Filter
open scoped BigOperators ENNReal Topology

private theorem foldedTaylorQuadraticRow_symbol_zero (F : Fin 2 → Position → ℂ)
    (n : ℕ) (hn : n ≠ 1) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → Momentum) :
    (preparedParentQuadraticRow F).symbol n α q = 0 := by
  have hv (m : Fin (n + 1) → JetMultiIndex) (x : Fin (n + 1) → Position) :
      (preparedParentQuadraticRow F).value (n + 1) (fun i => (α i, m i)) x = 0 := by
    by_contra h
    have h₂ := (preparedParentQuadraticRow_support F _ _ _ h).1
    omega
  simp only [JetKernel.symbol, hv, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- The zero-frequency quartic transport determines the coefficient
of the inherited subtraction in the folded chart. -/
private theorem foldedTaylorQuartic_readout_eq_of_origin
    (D : AdaptedInfraredCutoffData) (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p)
    (s t : ℝ) :
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    K.symbol 3 id 0 = ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) i 0) *
        U.symbol 3 id 0 →
    (K.localReadout s).quartic = 2 * ((U.localReadout t).quartic / (Δ : ℂ)) := by
  intro J Δ h
  let u := (U.localReadout t).quartic / (Δ : ℂ)
  have hΔ : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (abs_ne_zero.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero)
  have hu : (Δ : ℂ) * u = U.symbol 3 id 0 := by
    exact mul_div_cancel₀ _ hΔ
  have hc := foldedTaylorWickFactor_quartic D (0 : Fin 4 → Momentum) u
  change ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) i 0) *
    ((Δ : ℂ) * u) = _ at hc
  rw [hu] at hc
  change K.symbol 3 id 0 = 2 * u
  rw [h, hc]
  simp [foldedTaylorLegPhase, chartCellMomentum]

/-- On the common receiver plateau the actual signed folded
preparation and the physical trim have the same quartic symbol
after transport. The input kernels can be the rescaled fast terms
at an individual receiving address (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioFolded_prepare_quartic_transport_of_symbols
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ b : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ {κ' b' : ℝ}, 0 < κ' → 0 < b' →
      ∀ (j : ℕ), 1 ≤ j → ∀ (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p),
        let s := infraredScale E j
        let l := j + 1
        let t := infraredScale D.shell l
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let T := foldedCellToPhysicalMomentum D
        let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
        let C (α : Fin 4 → Fin 4) (q : Fin 4 → Momentum) :=
          (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (α i) (q i)
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ →
        U.FiniteAt κ' b' t → (U.trim D.shell l).FiniteAt κ' b' t →
        K.symbol 3 id 0 = C id 0 * U.symbol 3 id 0 →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          ∀ (α : Fin 4 → Fin 4) (q : Fin 4 → Momentum),
            JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E l) α q →
            SourceRGPhysicalMomenta D l α (T ∘ q) →
            K.symbol 3 α q = C α q * U.symbol 3 α (T ∘ q) →
            ((printedFixedRatioFoldedProjectionCut E a w z false fresh line cut).prepare l K).symbol
              3 α q = C α q * (U.trim D.shell l).symbol 3 α (T ∘ q) := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioFolded_prepare_symbol_of_joinedPretrim E
  refine ⟨cap, hcap, ?_⟩
  intro κ b hκ hk hb κ' b' hκ' hb' j hj K U s l t sampling
  let _ : JetSamplingKernel := sampling
  intro T J C hK hU htrim hzero a w z fresh line cut hcut α q hq hq' hsym
  let v := K.localReadout (infraredScale E l)
  let u := U.localReadout t
  let Δ : ℝ := |D.A.toLinearEquiv.toLinearMap.det|
  let x := u.quartic / (Δ : ℂ)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hΔ : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (abs_ne_zero.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero)
  have hz₀ : v.quartic = 2 * x :=
    foldedTaylorQuartic_readout_eq_of_origin D K U (infraredScale E l) t hzero
  have h := H κ b hκ hk hb j hj K hK a w z fresh line cut hcut 2 α q hq
  rw [h, criticalF54_trim_symbol_eq_sub_adapted D l hU hκ' hb' ht htrim 2 α _ hq', hsym]
  change _ * _ -
      (preparedParentPrintedQuadraticStencil E l (fun ω => (infraredScale E l : ℂ) * v.nu ω)
        v.slope).symbol 3 α q +
      (preparedParentPrintedQuarticKernel E l (-(2 * v.quartic))).symbol 3 α q -
      (preparedParentProjectionKernel E l K).symbol 3 α q = _
  rw [show (-(2 * v.quartic)) = 4 * -x by rw [hz₀]; ring]
  have hL := foldedTaylorLocalQuartic_word_transport D E l (-x) α q hq hq'.2
  change (preparedParentPrintedQuarticKernel E l (4 * -x)).symbol 3 α q =
    C α q * (jetLocalQuartic D.shell.p ((Δ : ℂ) * -x)).symbol 3 α (T ∘ q) at hL
  have hL' : (Δ : ℂ) * -x = -u.quartic := by
    rw [mul_neg]
    exact congrArg Neg.neg (mul_div_cancel₀ _ hΔ)
  rw [hL, hL']
  unfold preparedParentPrintedQuadraticStencil preparedParentProjectionKernel
  rw [foldedTaylorQuadraticRow_symbol_zero _ _ (by decide),
    foldedTaylorQuadraticRow_symbol_zero _ _ (by decide)]
  have hLvalue (m : Fin 4 → JetMultiIndex) (y : Fin 4 → Position) :
      (JetKernel.localize D.shell.p t u).value 4 (fun i => (α i, m i)) y =
        (jetLocalQuartic D.shell.p u.quartic).value 4 (fun i => (α i, m i)) y := by
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  have hneg : jetLocalQuartic D.shell.p (-u.quartic) =
      (jetLocalQuartic D.shell.p u.quartic).smul (-1) := by
    apply JetKernel.ext_value
    funext n a y
    by_cases hn : n = 4
    · subst n
      rw [jetLocalQuartic, jetLocalQuartic]
      simp only [JetKernel.smul, JetKernel.onsite_value, neg_mul, neg_one_mul]
      split <;> simp
    · simp [jetLocalQuartic, JetKernel.onsite, JetKernel.smul, hn]
  have hQ : (jetLocalQuartic D.shell.p (-u.quartic)).symbol 3 α (T ∘ q) =
      -(JetKernel.localize D.shell.p t u).symbol 3 α (T ∘ q) := by
    rw [hneg, JetKernel.symbol_smul, neg_one_mul]
    simp only [JetKernel.symbol, hLvalue]
  rw [hQ]
  ring

/-- On diagonal two-leg tests the actual folded preparation and
physical trim subtract equivalent affine jets, including the
white-phase contribution of the zeroth-order coefficient. -/
theorem printedFixedRatioFolded_prepare_quadratic_transport_of_symbols
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ b : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ {κ' b' : ℝ}, 0 < κ' → 0 < b' →
      ∀ (j : ℕ), 1 ≤ j → ∀ (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p),
        let s := infraredScale E j
        let l := j + 1
        let t := infraredScale D.shell l
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let T := foldedCellToPhysicalMomentum D
        let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ →
        U.FiniteAt κ' b' t → (U.trim D.shell l).FiniteAt κ' b' t →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          ∀ ω : Fin 2,
            let C (q : Momentum) := (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J
              (foldedTaylorPhysicalLineFactor D) (jetQuadraticLabels ω i) q
            (∀ᶠ q in 𝓝 (0 : Momentum), K.symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
              C q * U.symbol 1 (jetQuadraticLabels ω) (fun _ => T q)) →
            ∀ q : Momentum, momentumNorm q ≤ chartCellSamplingRadius E l →
              SourceRGPhysicalMomenta D l (jetQuadraticLabels ω) (fun _ => T q) →
              K.symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
                C q * U.symbol 1 (jetQuadraticLabels ω) (fun _ => T q) →
              ((printedFixedRatioFoldedProjectionCut E a w z false fresh line cut).prepare l K).symbol
                1 (jetQuadraticLabels ω) (fun _ => q) =
                  C q * (U.trim D.shell l).symbol 1 (jetQuadraticLabels ω) (fun _ => T q) := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioFolded_prepare_symbol_of_joinedPretrim E
  refine ⟨cap, hcap, ?_⟩
  intro κ b hκ hk hb κ' b' hκ' hb' j hj K U s l t sampling
  let _ : JetSamplingKernel := sampling
  intro T J hK hU htrim a w z fresh line cut hcut ω C hg q hq hq' hsym
  let p := infraredScale E l
  let v := K.localReadout p
  let L := preparedParentPrintedQuarticKernel E l (-(2 * v.quartic))
  let α := jetQuadraticLabels ω
  have hp : 0 < p := div_pos E.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have h := H κ b hκ hk hb j hj K hK a w z fresh line cut hcut 0 α (fun _ => q)
    (jetPhysicalCarrier_quadratic ω q hq)
  have hL : L.symbol 1 α (fun _ => q) = 0 := by
    have hz (m : Fin 2 → JetMultiIndex) (y : Fin 2 → Position) : L.value 2 (fun i => (α i, m i)) y = 0 :=
      freshQuartic_degree E l _ 2 _ _ (by decide)
    simp only [JetKernel.symbol, hz, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hP := preparedParentProjectionKernel_symbol E l K ω q hq
  have hS := preparedParentFoldedProjection_sameInput E l K ω q hq
  have hSub := foldedTaylorLocalQuadratic_symbol_transport_of_germ D K U p t hp ht hκ' hb' hU ω hg q
  rw [h, hL, add_zero, hP,
    criticalF54_trim_symbol_eq_sub_adapted D l hU hκ' hb' ht htrim 0 _ _ hq']
  change _ - (preparedParentPrintedQuadraticStencil E l (fun ω => (p : ℂ) * v.nu ω) v.slope).symbol
    1 α (fun _ => q) - _ = _
  change (K.symbol 1 α (fun _ => q) -
      (preparedParentPrintedQuadraticStencil E l (fun ω => (p : ℂ) * v.nu ω) v.slope).symbol
        1 α (fun _ => q)) -
      (K.symbol 1 α (fun _ => q) -
        preparedParentFoldedTaylorQuadraticLocal ((p : ℂ) * v.nu ω) (v.slope ω 0) (v.slope ω 1) q) =
    _ at hS
  rw [← hS]
  have hcancel : K.symbol 1 α (fun _ => q) -
      (preparedParentPrintedQuadraticStencil E l (fun ω => (p : ℂ) * v.nu ω) v.slope).symbol
        1 α (fun _ => q) -
      (K.symbol 1 α (fun _ => q) -
        (preparedParentPrintedQuadraticStencil E l (fun ω => (p : ℂ) * v.nu ω) v.slope).symbol
          1 α (fun _ => q) -
        (K.symbol 1 α (fun _ => q) -
          preparedParentFoldedTaylorQuadraticLocal ((p : ℂ) * v.nu ω) (v.slope ω 0) (v.slope ω 1) q)) =
    K.symbol 1 α (fun _ => q) -
      preparedParentFoldedTaylorQuadraticLocal ((p : ℂ) * v.nu ω) (v.slope ω 0) (v.slope ω 1) q := by ring
  rw [hcancel, hsym, hSub, mul_sub]

/-- In degrees above four the two localizations vanish on the common
carrier. Only the raw contracted symbol is transported at the receiver. -/
theorem printedFixedRatioFolded_prepare_higher_transport_of_symbols
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ b : ℝ}, 0 < κ → κ ≤ cap → 1 ≤ b →
      ∀ {κ' b' : ℝ}, 0 < κ' → 0 < b' →
      ∀ (j : ℕ), 1 ≤ j → ∀ (K : JetKernel chartCellFermi) (U : JetKernel D.shell.p),
        let s := infraredScale E j
        let l := j + 1
        let t := infraredScale D.shell l
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let T := foldedCellToPhysicalMomentum D
        let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ →
        U.FiniteAt κ' b' t → (U.trim D.shell l).FiniteAt κ' b' t →
        ∀ (a : ℝ) (w z : ℕ → ℝ) (fresh line cut : ℕ), l < cut →
          ∀ (n : ℕ), 4 < n + 2 →
            ∀ (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → Momentum),
              let C := (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J
                (foldedTaylorPhysicalLineFactor D) (α i) (q i)
              JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E l) α q →
              SourceRGPhysicalMomenta D l α (T ∘ q) →
              K.symbol (n + 1) α q = C * U.symbol (n + 1) α (T ∘ q) →
              ((printedFixedRatioFoldedProjectionCut E a w z false fresh line cut).prepare l K).symbol
                (n + 1) α q = C * (U.trim D.shell l).symbol (n + 1) α (T ∘ q) := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioFolded_prepare_symbol_of_joinedPretrim E
  refine ⟨cap, hcap, ?_⟩
  intro κ b hκ hk hb κ' b' hκ' hb' j hj K U s l t sampling
  let _ : JetSamplingKernel := sampling
  intro T J hK hU htrim a w z fresh line cut hcut n hn α q C hq hq' hsym
  let p := infraredScale E l
  let v := K.localReadout p
  let L := preparedParentPrintedQuarticKernel E l (-(2 * v.quartic))
  let Q := JetKernel.localize D.shell.p t (U.localReadout t)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have h := H κ b hκ hk hb j hj K hK a w z fresh line cut hcut n α q hq
  have hL : L.symbol (n + 1) α q = 0 := by
    have hz (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 2) → Position) :
        L.value (n + 2) (fun i => (α i, m i)) x = 0 :=
      freshQuartic_degree E l _ _ _ _ (by omega)
    simp only [JetKernel.symbol, hz, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hQ : Q.symbol (n + 1) α (T ∘ q) = 0 := by
    have hz (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 2) → Position) :
        Q.value (n + 2) (fun i => (α i, m i)) x = 0 :=
      JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hn _ _
    simp only [JetKernel.symbol, hz, zero_mul, tsum_zero, Finset.sum_const_zero]
  rw [h, criticalF54_trim_symbol_eq_sub_adapted D l hU hκ' hb' ht htrim n α _ hq']
  change _ - (preparedParentPrintedQuadraticStencil E l (fun ω => (p : ℂ) * v.nu ω) v.slope).symbol
      (n + 1) α q + L.symbol (n + 1) α q -
      (preparedParentProjectionKernel E l K).symbol (n + 1) α q =
    C * (U.symbol (n + 1) α (T ∘ q) - Q.symbol (n + 1) α (T ∘ q))
  rw [hL, hQ]
  unfold preparedParentPrintedQuadraticStencil preparedParentProjectionKernel
  simpa only [foldedTaylorQuadraticRow_symbol_zero _ _ (show n + 1 ≠ 1 by omega),
    add_zero, sub_zero] using hsym

end TiltedIsing.Impl.Reference.GMT17Printed
