-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquettePermutations
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquettePhysical
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquetteClass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePairSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticTable
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticCoefficient
import Mathlib.Tactic

/-! # The two-leg output fibre of the inherited shell-one plaquette -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem secondPhysicalLine_directed_sub (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (x y : Position) :
    (if chartSiteParity x = 0 ∧ chartSiteParity y = 1 then
      planeSecondPhysicalLine z (x - y) else 0) -
    (if chartSiteParity y = 0 ∧ chartSiteParity x = 1 then
      planeSecondPhysicalLine z (y - x) else 0) = planeSecondPhysicalLine z (x - y) := by
  have hneg : planeSecondPhysicalLine z (y - x) = -planeSecondPhysicalLine z (x - y) := by
    rw [← neg_sub, planeSecondPhysicalLine_neg hz]
  rw [hneg]
  split_ifs with h₁ h₂ h₂
  · omega
  · rw [sub_zero]
  · rw [zero_sub, neg_neg]
  · have he : chartSiteParity x = chartSiteParity y := by
      unfold chartSiteParity at *
      omega
    have hp : (x.1 - y.1) % 2 = (x.2 - y.2) % 2 := by
      change (x.1 + x.2) % 2 = (y.1 + y.2) % 2 at he
      omega
    have h₁ : ¬ ((x.1 - y.1) % 2 = 1 ∧ (x.2 - y.2) % 2 = 0) := by omega
    have h₂ : ¬ ((x.1 - y.1) % 2 = 0 ∧ (x.2 - y.2) % 2 = 1) := by omega
    rw [planeSecondPhysicalLine_eq_chiral_pair]
    simp only [Prod.fst_sub, Prod.snd_sub, h₁, h₂, ite_false, sub_zero]

/-- At a common guarded ratio, the raw chart pair and the ordered
printed bare response agree on every outgoing two-leg packet. -/
theorem printedPreparedShellOnePlaquette_rawPair_eq_printed (D : InfraredShellData)
    (a z : ℝ) (h : Hist 1) (hr : KernelChart.z h = (z : ℂ))
    (hz : ‖KernelChart.z h‖ ≤ 1 / 2) (q : Probe 2 2) :
    let g := (chartTwoStartUnitCandidate D).pair h
    (∑ i : PrintedPreparedPlaquetteOnePair,
      (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a .plaquette)).lowForm
        0 (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor 2 * BareEndpoint.plaquette.activity a *
        ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
          (fun k => secondUnaryFastResponse z 1 (d := 0) γ k (fun i => bareFieldAt (plaquetteOffset i))) := by
  intro g
  have hz₁ : ‖(z : ℂ)‖ < 1 := hr ▸ hz.trans_lt (by norm_num)
  obtain ⟨_, H⟩ := printedPreparedBare_inner_onePair_physical D le_rfl h z hr hz a q
  let y (t : Position) (i : Fin 4) := t + plaquetteOffset i
  let C (i : Fin 2) (u : Position) :=
    chartConstantSiteVector u (q.color i) * packetAt (q.packet i) (u - chartCellSite (q.color i) 0)
  let A (t : Position) (u v : Fin 4) :=
    if chartSiteParity (y t u) = 0 ∧ chartSiteParity (y t v) = 1 then
      planeFieldCovariance (dressedLine 1 z) (bareFieldAt (y t u)) (bareFieldAt (y t v)) else 0
  let R (t : Position) (u v : Fin 4) := C 0 (y t u) * C 1 (y t v)
  let P (t : Position) := ∑ e : PrintedPlaquetteRetained, printedPlaquetteFastPairWeight z e *
    ∏ i, C i (y t (e i).2)
  have hPhysical : (∑ i : PrintedPreparedPlaquetteOnePair,
      (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a .plaquette)).lowForm
        0 (preparedParentCellProbe D q)) = (BareEndpoint.plaquette.activity a / 2) *
      ∑' t, ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (A t (σ 0) (σ 1) * R t (σ 2) (σ 3)) := by
    simpa only [g, A, R, C, y, mul_assoc] using H
  have hp (t) : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (A t (σ 0) (σ 1) * R t (σ 2) (σ 3))) = P t := by
    rw [signedOnePair_oriented_eq_half_skew]
    have hd (u v : Fin 4) : A t u v - A t v u =
        planeSecondPhysicalLine z (plaquetteOffset u - plaquetteOffset v) := by
      simp only [A, dressedLine, secondCovariance_bareFieldAt]
      rw [secondPhysicalLine_directed_sub z hz₁]
      congr 1
      dsimp only [y]
      abel
    simp only [hd]
    exact printedPlaquette_skewPair_eq_retained z hz₁ (fun i u => C i (y t u))
  rw [hPhysical]
  simp_rw [hp]
  have hP := printedPlaquette_bareResponse_hasSum_anchors D z q
  have hEq (t : Position) : P t = ∑ e : PrintedPlaquetteRetained,
      printedPlaquetteFastPairWeight z e * ∏ i,
        C i (plaquetteOffset (e i).2 + t) := by
    unfold P y C
    simp only [add_comm t]
  rw [tsum_congr hEq, hP.tsum_eq, printedPreparedFibreFactor_two]
  ring

/-- The corrected degree-two chart fibre over the inherited plaquette
is the complete printed sampled forest fibre, including the all-slow carry. -/
theorem printedPreparedShellOnePlaquette_output_hasSum_fibre (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 → ∀ q : Probe 2 2,
      let R := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := GN.bareEndpoint 1 .plaquette
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert K).contract g
      HasSum (fun i :
        {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
          (O.term i.val).lowForm 0 (preparedParentCellProbe D q))
        (printedPreparedFibreFactor 2 * preparedParentSampledForestFibre D a 0 s 0 q (.inr (.inl τ))) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOnePlaquette_output_hasSum_carry_add_raw D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz q R τ s K g O
  have hz₁ : ‖(z : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans (by norm_num)
  have hz₂ := hz₁.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hraw := printedPreparedShellOnePlaquette_rawPair_eq_printed D a z
    (preparedParentCellFiniteHistory s) rfl hz₁ q
  let uniquePlacement : Unique (τ.Positions 0) :=
    ⟨⟨(), fun i => Fin.elim0 i⟩, fun p => Prod.ext (Subsingleton.elim _ _)
      (funext fun i => Fin.elim0 i)⟩
  let p₀ : τ.Positions 0 := default
  let T : ShellTree 1 := .inl τ
  have hF (γ : Fin 2 → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ)
        (T.sampledForestSymbol D a 0 s p₀ 0 γ) =
      torusPairing (preparedParentChargeProbe q γ)
        ((secondTreeSlowWords a s T 0 p₀).symbol 0 γ) +
      (rescaleEven z 1 * BareEndpoint.plaquette.activity a) *
        torusPairing (preparedParentChargeProbe q γ)
          (fun k => secondUnaryFastResponse z 1 (d := 0) γ k (fun i => bareFieldAt (plaquetteOffset i))) := by
    have hSymbol : T.sampledForestSymbol D a 0 s p₀ 0 γ = (T.words a 1 s 0 p₀).symbol 0 γ :=
      funext fun k => (T.sampledForestSymbol_eq D a 0 s hz₂ p₀ 0 γ k).trans
        ((T.signedForestSymbol_eq_folded a 1 s hz₂ p₀ 0 γ k).trans
          (T.foldedParentSymbol_eq_words a 1 s hz₂ p₀ 0 γ k))
    change torusPairing (preparedParentChargeProbe q γ) _ = _
    rw [hSymbol, secondTree_words_eq_slow_append_fast a s T 0 p₀]
    rw [show ((secondTreeSlowWords a s T 0 p₀ ++ secondTreeFastWords a s T 0 p₀) : TreeWords).symbol 0 γ =
      (fun k => (secondTreeSlowWords a s T 0 p₀).symbol 0 γ k +
        (secondTreeFastWords a s T 0 p₀).symbol 0 γ k) from
      funext (TreeWords.symbol_append_eq _ _ _ _)]
    rw [torusPairing_add_continuous _ _ _ ((secondTreeSlowWords a s T 0 p₀).continuous_symbol 0 γ)
      ((secondTreeFastWords a s T 0 p₀).continuous_symbol 0 γ)]
    congr 1
    rw [← torusPairing_const_mul]
    congr 1
    exact funext (secondTreeFast_unary_plaquette_quadratic_eq_bareResponse a w z hz₂ p₀ γ)
  have hs : s ∘ Fin.castSucc = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have hsum := H a w z ha hz q
  dsimp only at hraw hsum
  rw [hraw] at hsum
  have hValue : printedPreparedFibreFactor 2 * preparedParentSampledForestFibre D a 0 s 0 q (.inr (.inl τ)) =
      printedPreparedFibreFactor 2 * (∑ γ : Fin 2 → Fin 4, ∑' p : τ.Positions 0,
        torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p).flatMap (prepareWord z)) 0 γ)) +
      rescaleEven z 1 * (printedPreparedFibreFactor 2 * BareEndpoint.plaquette.activity a *
        ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
          (fun k => secondUnaryFastResponse z 1 (d := 0) γ k (fun i => bareFieldAt (plaquetteOffset i)))) := by
    let V (γ : Fin 2 → Fin 4) (p : τ.Positions 0) :=
      torusPairing (preparedParentChargeProbe q γ) (T.sampledForestSymbol D a 0 s p 0 γ)
    let W (γ : Fin 2 → Fin 4) (p : τ.Positions 0) :=
      torusPairing (preparedParentChargeProbe q γ)
        (TreeWords.symbol ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p).flatMap (prepareWord z)) 0 γ)
    let F (γ : Fin 2 → Fin 4) := torusPairing (preparedParentChargeProbe q γ)
      (fun k => secondUnaryFastResponse z 1 (d := 0) γ k (fun i => bareFieldAt (plaquetteOffset i)))
    have hEval (γ : Fin 2 → Fin 4) : V γ p₀ = W γ p₀ +
        (rescaleEven z 1 * BareEndpoint.plaquette.activity a) * F γ := by
      have hslow : (secondTreeSlowWords a s T 0 p₀).symbol 0 γ =
          TreeWords.symbol ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p₀).flatMap (prepareWord z)) 0 γ := by
        change TreeWords.symbol ((τ.words a 0 (s ∘ Fin.castSucc) 0 p₀).flatMap (prepareWord z)) 0 γ = _
        rw [hs]
      exact (hF γ).trans (congrArg (fun b => torusPairing (preparedParentChargeProbe q γ) b +
        (rescaleEven z 1 * BareEndpoint.plaquette.activity a) * F γ) hslow)
    change printedPreparedFibreFactor 2 * (∑ γ, ∑' p, V γ p) =
      printedPreparedFibreFactor 2 * (∑ γ, ∑' p, W γ p) +
      rescaleEven z 1 * (printedPreparedFibreFactor 2 * BareEndpoint.plaquette.activity a * ∑ γ, F γ)
    simp only [tsum_fintype, Fintype.sum_unique]
    have hevals : (∑ γ, V γ default) = ∑ γ,
        (W γ default + (rescaleEven z 1 * BareEndpoint.plaquette.activity a) * F γ) :=
      Finset.sum_congr rfl fun γ _ => hEval γ
    rw [hevals, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hValue]
  exact hsum

end TiltedIsing.Impl.Reference.GMT17Printed
