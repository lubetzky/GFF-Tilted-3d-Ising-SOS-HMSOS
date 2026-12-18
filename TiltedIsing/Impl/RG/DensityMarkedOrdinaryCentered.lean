-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMarkedOrdinaryContraction
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningRemainderPairing
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderSymmetry
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceUncenteredRemainderSeries
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingSeries
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The normalized positive branching series gives the same centered
outgoing pairing after replacing the ordinary background. Joint weighted
mass on the active Wick data controls both summation orders. -/
theorem sourceRGRawPositiveBranching_centeredPairing_of_ordinaryAction_and_activeMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j)) (ζ : ℂ)
    {K L : JetKernel D.shell.p} (hAct : (sourceRGActionSetoid D j).r K L)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let g := sourceRGPairing D shells j
    let s := infraredScale D.shell j
    let C (Y : JetKernel D.shell.p) := sourceRGRawActiveOutgoingBranchKernel g ζ Y.value U
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let mass (Y : JetKernel D.shell.p) := Summable (fun z : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum =>
      w z.1 * ‖C Y z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖)
    mass K → mass L →
    HmsosSampledSourceCenteredPairingAt D (j + 1)
      (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g K.value U))
      (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g L.value U)) := by
  intro g s C w mass hMU hMW
  have hs₀ : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let A := SourceRGRawActiveOutgoingDatum
  have hrows (Y : JetKernel D.shell.p) (hY : mass Y) (a : A) :=
    sourceRGRawOutgoingRows_summable_of_weightedMass hκ hρ hs₀ (C Y a) (hY.prod_symm.prod_factor a)
  have hTest (a : A) : HmsosSampledSourceCenteredPairingAt D (j + 1) (C K a) (C L a) := by
    apply hmsosSampledSourceCenteredPairingAt_of_fullLowPairing D (j + 1) _ _
      (hrows K hMU a) (hrows L hMW a)
    intro k R φ hR hφ
    let d := a.val.2.1
    let root := a.val.2.2
    by_cases he : 2 * k + 2 = d.external
    · have h (m : ℕ) (hm : m = d.external) (ψ : JetLowFamily R m)
          (hψ : ∀ l b, ∀ᵐ q ∂(ψ l b).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
          (∑ α, ∑' x, C K a m α x * ∏ l, ψ.jetValue l (α l) (x l)) =
            ∑ α, ∑' x, C L a m α x * ∏ l, ψ.jetValue l (α l) (x l) := by
        subst m
        have heq := sourceRGRawColorContraction_tested_eq_of_markedDiscMass_and_ordinaryAction
          D shells j H hs hρ d root hAct hK hL U hU hR ψ hψ
        dsimp only at heq
        simp only [C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize, mul_assoc,
          tsum_mul_left, ← Finset.mul_sum]
        exact congrArg (ζ⁻¹ ^ (d.external / 2) * ·)
          (congrArg (((a.val.1 + 2).factorial : ℂ)⁻¹ * ·) heq)
      exact h (2 * k + 2) he φ hφ
    · have hz (Y : JetKernel D.shell.p) (α : Fin (2 * k + 2) → JetLeg) x :
          sourceRGRawColorContraction g (a.val.1 + 2) a.val.2.1
            (Function.update (fun _ => Y.value) a.val.2.2 U) (2 * k + 2) α x = 0 := dite_eq_right he
      simp only [C, sourceRGRawActiveOutgoingBranchKernel, sourceRGRawNormalize, hz,
        mul_zero, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hMass (Y : JetKernel D.shell.p) (hY : mass Y)
      (k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)) (α : Fin (2 * k + 2) → JetLeg) :=
    sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ hρ hs₀
      (fun (i : SourceRGRawSourceIndex) a => C Y a (2 * i.1 + 2) i.2.1 i.2.2) hY k φ α
  have hSum := hmsosSampledSourceCenteredPairingAt_tsum_of_jointRows D (j + 1) (C K) (C L) hTest
    (fun k _ φ _ _ α => ⟨(hMass K hMU k φ α).1, (hMass L hMW k φ α).1⟩)
  intro k R φ hR hφ ψ
  let B (Y : JetKernel D.shell.p) := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g Y.value U)
  have hraw (Y : JetKernel D.shell.p) (hY : mass Y) (α : Fin (2 * k + 2) → JetLeg) :
      Summable (fun x => B Y (2 * k + 2) α x * ψ α x) ∧
      (∑' x, B Y (2 * k + 2) α x * ψ α x) =
        ∑' a : A, ∑' x, C Y a (2 * k + 2) α x * ψ α x := by
    obtain ⟨b, hb, htest⟩ := sourceRGRawOutgoingLowTest_bounded φ α
    exact hmsosSampledOneSourceOutgoingBranching_test_eq_of_activeMass
      g ζ hκ hρ hs₀ Y.value U k α (ψ α) hb htest
      (fun h => by simp [ψ, sourceRGRawOutgoingLowTest, h]) hY
  obtain ⟨_, heq⟩ := hSum k φ hR hφ
  refine ⟨fun α => ⟨(hraw K hMU α).1, (hraw L hMW α).1⟩, ?_⟩
  calc
    _ = ∑ α, ∑' x, (∑' a : A, C K a (2 * k + 2) α x) * ψ α x :=
      Finset.sum_congr rfl fun α _ => (hraw K hMU α).2.trans (hMass K hMU k φ α).2.symm
    _ = ∑ α, ∑' x, (∑' a : A, C L a (2 * k + 2) α x) * ψ α x := heq
    _ = _ := Finset.sum_congr rfl fun α _ => (hMass L hMW k φ α).2.trans (hraw L hMW α).2.symm

/-- Both normalized marked contractions have the same centered outgoing
pairing. The common unary contraction is paid by the self reserve and the
two branching sums use their weighted active masses. -/
theorem sourceRGRawMarkedContraction_centeredPairing_of_ordinaryAction_and_activeMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j)) (ζ : ℂ)
    (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    {K L : JetKernel D.shell.p} (hAct : (sourceRGActionSetoid D j).r K L)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let g := sourceRGPairing D shells j
    let s := infraredScale D.shell j
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let mass (V : JetKernel D.shell.p) :=
      Summable (fun z : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum =>
        w z.1 * ‖sourceRGRawActiveOutgoingBranchKernel g ζ V.value U z.2
          (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖)
    mass K → mass L →
    HmsosSampledSourceCenteredPairingAt D (j + 1)
      (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g K.value U))
      (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g L.value U)) := by
  intro g s w mass hMK hML
  have hBranch := sourceRGRawPositiveBranching_centeredPairing_of_ordinaryAction_and_activeMass
    D shells j hκ.le hρ hs H ζ hAct hK hL U hU hMK hML
  have hSelf := hmsosSampledOneSourceSelfRemainder_pairing_of_fullLowPairing
    D shells j hκ hρ hs H ζ hReserve K hK U U hU hU (fun _ _ _ _ _ => rfl)
  have hSplit (V : JetKernel D.shell.p) :
      sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V.value U) =
        sourceRGRawAdd (sourceRGRawNormalizedSelf g ζ U)
          (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U)) := by
    funext n α x
    simp only [sourceRGRawNormalize, sourceRGRawMarkedContraction, sourceRGRawAdd,
      sourceRGRawNormalizedSelf, sourceRGRawPositiveBranching, mul_add]
  rw [hSplit K, hSplit L]
  exact hSelf.add hBranch

/-- The full weighted branching series retains the norm of the ordinary
endpoint. Its constant depends only on the spatial rate. -/
theorem sourceRGRawUncenteredBranchSeries_le_of_ordinaryReserve
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
      (ζ : ℂ) (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
      (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
      (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
      (U : SourceRGRawKernel)
      (hU : Summable fun i : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖),
      let T := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value U
      Summable (fun z => ‖T z‖) ∧
      (∑' z, ‖T z‖) ≤ B * (2 * (c₁ / cΓ * (V.normAt κ ρ s).toReal) *
        (s * ∑' i : HmsosSampledSourceCoefficient,
          hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖)) := by
  obtain ⟨B, hB, hBlock⟩ := hmsosSampledSourceUncenteredBranchBlock_of_degreeMass hκ
  refine ⟨B, hB, ?_⟩
  intro p g ρ s c₁ cΓ G hρ ζ hReserve V hV hSmall U hU
  obtain ⟨hmass, hPsum, hPbound⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let P (n : ℕ) := if 2 ≤ n then
    s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y)
    else 0
  have hP : Summable P := by
    refine (hPsum.mul_left s).congr ?_
    intro n
    split_ifs with hn <;> simp [P, mass, hn]
  have hP₀ (n : ℕ) : 0 ≤ P n := by
    unfold P
    split
    · have hmass' : 0 ≤ ∑' y, mass (n - 2) y := tsum_nonneg fun y => by
        unfold mass sourceRGChildMassTerm jetPositionWeight
        simp only [ite_true]
        positivity
      positivity [G.scale_pos]
    · exact le_rfl
  let N := V.oneStepInputDegreeMass κ ρ s
  let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  let lam := c₁ / cΓ
  let T := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value U
  let F (z : HmsosSampledSourceBranchIndex) := ∑' u, ‖T ⟨z, u⟩‖
  have hN₀ := V.oneStepInputDegreeMass_nonneg κ ρ s
  have hlam : 0 ≤ lam := div_nonneg G.line_pos.le G.gram_pos.le
  have hFiber (z : HmsosSampledSourceBranchIndex) :
      Summable (fun u => ‖T ⟨z, u⟩‖) ∧
      F z ≤ B * (jetKernelOneStepCountedBranching z.2.2 a τ lam *
        ∏ l, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P l (z.2.2 l)) := by
    by_cases hz : ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
    · have he (u : HmsosSampledSourceOutgoingFiber z) :
          T ⟨z, u⟩ = hmsosSampledSourceUncenteredBranchTerm g ζ κ ρ s V.value U
            z.2.2 z.2.1 u.1 u.2 := if_pos hz
      simp_rw [F, he]
      exact hBlock G hρ ζ V U hV hmass z.2.2 z.2.1 hz
    · have hprod (l : Fin (z.1 + 2)) :
          0 ≤ Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P l (z.2.2 l) := by
        by_cases hl : l = z.2.1
        · subst l
          rw [Function.update_self]
          exact hP₀ _
        · rw [Function.update_of_ne hl]
          exact hN₀ _
      have hn : 0 ≤ jetKernelOneStepCountedBranching z.2.2 a τ lam := by
        unfold jetKernelOneStepCountedBranching a τ
        positivity
      simp only [F, T, hmsosSampledSourceUncenteredBranchSeriesTerm, ite_eq_right hz,
        norm_zero, summable_zero, tsum_zero, true_and]
      exact mul_nonneg hB.le (mul_nonneg hn (Finset.prod_nonneg fun l _ => hprod l))
  have hsmall' : lam * (∑' n, N n) ≤ 1 / 2 := by
    rw [hV.tsum_oneStepInputDegreeMass]
    exact hSmall
  have ha : 0 ≤ a := by unfold a; positivity
  have hτ : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hreserve' : a + 4 * τ ≤ 1 := by simpa only [a, τ, div_self hρ.ne', one_mul] using hReserve
  have hnorm (z : HmsosSampledSourceBranchIndex) : ‖(F z : ℂ)‖ = F z :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _))
  have hCount := (sourceFlowBranchingSeries_of_counted_bound ha hτ hlam hB.le hreserve'
    hN₀ hP₀ hV.oneStepInputDegreeMass_summable hP hsmall'
    (fun r root f => (F ⟨r, root, f⟩ : ℂ))
    (fun r root f => (hnorm ⟨r, root, f⟩).trans_le (hFiber ⟨r, root, f⟩).2))
  have hsum : Summable F := by simpa only [hnorm] using hCount.1
  have hT : Summable (fun z => ‖T z‖) :=
    (summable_sigma_of_nonneg (fun z => norm_nonneg (T z))).mpr
      ⟨fun z => (hFiber z).1, hsum⟩
  refine ⟨hT, ?_⟩
  rw [hT.tsum_sigma]
  change (∑' z, F z) ≤ _
  have hTsP : (∑' n, P n) ≤ s * (∑' i : HmsosSampledSourceCoefficient,
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) := by
    have hEq (n : ℕ) : P n = s * (if 2 ≤ n then
        ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y
        else 0) := by
      split_ifs with hn <;> simp [P, hn]
    simp_rw [hEq, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hPbound G.scale_pos.le
  have hBound := hCount.2
  simp only [hnorm, N, hV.tsum_oneStepInputDegreeMass] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hTsP
      (mul_nonneg (by norm_num) (mul_nonneg hlam ENNReal.toReal_nonneg))) hB.le)

/-- The outgoing active mass is finite for either ordinary representative
at the same shell. The reserve and ordinary norm are the counted-series
conditions for that representative. -/
theorem sourceRGRawActiveOutgoingBranchMass_of_ordinaryReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (ζ : ℂ) (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let C := sourceRGRawActiveOutgoingBranchKernel g ζ V.value U
    Summable (fun z : SourceRGRawSourceIndex × SourceRGRawActiveOutgoingDatum =>
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) := by
  obtain ⟨B, hB, hSeries⟩ := sourceRGRawUncenteredBranchSeries_le_of_ordinaryReserve hκ
  exact hmsosSampledOneSourceActiveOutgoingMass_of_countedMass g ζ κ ρ s hρ.le
    G.scale_pos.le V.value U (hSeries G hρ ζ hReserve V hV hSmall U hU).1

/-- The centered outgoing mark is invariant under ordinary replacement
when the shell and the two ordinary norms fit the counted-series reserves. -/
theorem sourceRGRawMarkedContraction_centeredPairing_of_ordinaryAction_and_reserves
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j)) (ζ : ℂ)
    (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {K L : JetKernel D.shell.p} (hAct : (sourceRGActionSetoid D j).r K L)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (hKsmall : (c₁ / cΓ) * (K.normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 2)
    (hLsmall : (c₁ / cΓ) * (L.normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let g := sourceRGPairing D shells j
    HmsosSampledSourceCenteredPairingAt D (j + 1)
      (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g K.value U))
      (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g L.value U)) := by
  obtain ⟨G⟩ := H.1.2
  exact sourceRGRawMarkedContraction_centeredPairing_of_ordinaryAction_and_activeMass
    D shells j hκ hρ hs H ζ hSelf hAct hK hL U hU
    (sourceRGRawActiveOutgoingBranchMass_of_ordinaryReserve
      G hκ hρ ζ hBranch K hK hKsmall U hU)
    (sourceRGRawActiveOutgoingBranchMass_of_ordinaryReserve
      G hκ hρ ζ hBranch L hL hLsmall U hU)

end TiltedIsing.Impl.RG
