-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedTunedChart
import TiltedIsing.Impl.RG.JetKernelQuadraticReadoutAssembly
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # Joint continuity of the untrimmed sampled readout -/

public section

namespace TiltedIsing.Impl.RG

/-- A common summable envelope on the actual pinned rows gives continuity
of the mass, kinetic and quartic readouts in the joint parameter. The
quadratic envelope includes the first spatial moment needed by the
kinetic row (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgLocalReadout_continuous_of_pinnedEnvelope
    {X : Type*} [TopologicalSpace X] (p : X → Fin 2 → ℝ × ℝ)
    (U : ∀ x, JetKernel (p x)) (s : X → ℝ) (hs : Continuous s) (hs₀ : ∀ x, 0 < s x)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hU : ∀ x, (U x).FiniteAt κ ρ (s x))
    (hrow : ∀ n, n = 1 ∨ n = 3 → ∀ (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n),
      Continuous fun x => (U x).value (n + 1) a z.val)
    (hEnvelope : ∀ n, n = 1 ∨ n = 3 → ∀ (a : Fin (n + 1) → JetLeg),
      ∃ b : RGAnchoredPositionTuple n → ℝ, Summable b ∧
        ∀ x z, ‖(U x).value (n + 1) a z.val‖ ≤ b z)
    (hMoment : ∀ w e : Fin 2,
      ∃ b : RGAnchoredPositionTuple 1 → ℝ, Summable b ∧ ∀ x z,
        ‖(U x).value 2 (jetQuadraticWord w JetMultiIndex.zero) z.val *
          (jetMomentumCoordinate (rgIntegerDisplacement (z.val 1)) e : ℂ)‖ ≤ b z) :
    Continuous (fun x => jetFlowLocalEncode ((U x).localReadout (s x))) := by
  have hsum (n : ℕ) (hn : n = 1 ∨ n = 3) (a : Fin (n + 1) → JetLeg) :
      Continuous (fun x => ∑' z : RGAnchoredPositionTuple n, (U x).value (n + 1) a z.val) := by
    obtain ⟨b, hb, hbound⟩ := hEnvelope n hn a
    exact continuous_tsum (fun z => hrow n hn a z) hb (fun z x => hbound x z)
  have hsymbol (n : ℕ) (hn : n = 1 ∨ n = 3) (a : Fin (n + 1) → Fin 4) :
      Continuous (fun x => (U x).symbol n a 0) := by
    unfold JetKernel.symbol
    apply continuous_finsetSum
    intro m _
    simpa [momentumPairing, sourceMomentumDot] using
      (hsum n hn (fun i => (a i, m i))).mul_const (jetWordMultiplier a m 0)
  have hslope (w e : Fin 2) : Continuous (fun x => ((U x).localReadout (s x)).slope w e) := by
    obtain ⟨b, hb, hbound⟩ := hMoment w e
    have hm : Continuous (fun x => ∑' z : RGAnchoredPositionTuple 1,
        (U x).value 2 (jetQuadraticWord w JetMultiIndex.zero) z.val *
          (jetMomentumCoordinate (rgIntegerDisplacement (z.val 1)) e : ℂ)) :=
      continuous_tsum (fun z => (hrow 1 (Or.inl rfl) _ z).mul continuous_const) hb (fun z x => hbound x z)
    exact ((hm.const_mul (-Complex.I)).add
      ((hsum 1 (Or.inl rfl) ![(jetBlackLabel w, JetMultiIndex.unit e),
        (jetWhiteLabel w, JetMultiIndex.zero)]).const_mul Complex.I) |>.sub
      ((hsum 1 (Or.inl rfl) (jetQuadraticWord w (JetMultiIndex.unit e))).const_mul Complex.I)).congr
      (fun x => ((hU x).localReadout_slope_eq_three_terms hκ hρ (hs₀ x) w e).symm)
  exact (continuous_pi fun w => (hsymbol 1 (Or.inl rfl) (jetQuadraticLabels w)).div
    (Complex.continuous_ofReal.comp hs) (fun x => Complex.ofReal_ne_zero.mpr (hs₀ x).ne')).prodMk
      ((continuous_pi fun w => continuous_pi (hslope w)).prodMk (hsymbol 3 (Or.inr rfl) id))

/-- The untrimmed readout and the actual normalization determine continuity
of the sampled forcing at a fixed shell. The subtraction uses the same
prescribed coordinates and the half-chart kinetic row. -/
theorem coefficientRgSampledForcing_continuous_of_integratedReadout
    {X : Type*} [TopologicalSpace X] (D : X → AdaptedInfraredCutoffData)
    (V : ∀ x, JetKernel (D x).shell.p) (H : X → SourceCriticalHistory) (j : ℕ)
    (hq : Continuous fun x => (H x).q j) (hl : Continuous fun x => (H x).lambda j)
    (hL : ∀ w e, Continuous fun x => linearDispersion (D x).shell w (jetMomentumBasis e)) :
    let R x := criticalCausalNormalization (criticalCanonicalNormalizationJet (D x) (H x).lambda)
    let ζ x k := 1 + ((R x).z (k + 1) : ℂ)
    let A x := sourceCriticalPrescribedHistory (H x) (ζ x)
    let Dh x := criticalHalfCutoff (D x)
    let g x := criticalCausalShells (Dh x)
      (criticalMatchingShell (Dh x) (adaptedInfraredCutoff (D x) 0) false) (R x).z (R x).Z false
    let U x := coefficientRgSampledIntegratedKernel (D x) (g x) (criticalOuterHistory (A x)) (V x) (j + 1)
    Continuous (fun x => (R x).z (j + 1)) → (∀ x, ζ x j ≠ 0) →
    Continuous (fun x => jetFlowLocalEncode ((U x).localReadout (infraredScale (Dh x).shell (j + 1)))) →
    Continuous (fun x => sourceCriticalForcingCoordinate
      (jetFlowLocalEncode (sourceSampledCausalCriticalBeta (D x) (V x) (H x) j))) := by
  intro R ζ A Dh g U hz hζ hU
  let B x := jetFlowLocalEncode ((U x).localReadout (infraredScale (Dh x).shell (j + 1)))
  have hZ := Complex.continuous_ofReal.comp hz
  have hRatio : Continuous (fun x => ζ x j) := continuous_const.add hZ
  have hν (w : Fin 2) : Continuous (fun x => (B x).1 w - 2 * ((H x).q j).1 w) := by
    exact ((continuous_apply w).comp hU.fst).sub (((continuous_apply w).comp hq.fst).const_mul 2)
  have hv (we : Fin 2 × Fin 2) : Continuous (fun x =>
      (B x).2.1 we.1 we.2 - ((H x).q j).2 we -
        ((R x).z (j + 1) : ℂ) * linearDispersion (D x).shell we.1 (jetMomentumBasis we.2) / ζ x j) :=
    (((continuous_apply we.2).comp ((continuous_apply we.1).comp hU.snd.fst)).sub
      ((continuous_apply we).comp hq.snd)).sub ((hZ.mul (hL we.1 we.2)).div hRatio hζ)
  have hQuartic := Complex.continuous_re.comp (hU.snd.snd.sub (Complex.continuous_ofReal.comp hl))
  exact (continuous_pi hν).prodMk ((continuous_pi hv).prodMk hQuartic)

/-- The physical history reconstructed from finitely many coordinates
has continuous mass, slope and quartic at each index. This includes
indices beyond the prescribed prefix, where the increments are zero. -/
theorem coefficientRgSampledPrefixHistory_continuous
    {Y : Type*} [TopologicalSpace Y] {j : ℕ} (t : Y → ℝ) (ht : Continuous t)
    (k : ℕ) :
    let H (p : Y × (Fin (j + 1) → CoefficientRgHistoryEntry)) :=
      sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)
    (Continuous fun p => (H p).q k) ∧ (Continuous fun p => (H p).lambda k) := by
  intro H
  let entry (k : ℕ) (p : Y × (Fin (j + 1) → CoefficientRgHistoryEntry)) :
      CoefficientRgHistoryEntry := if hk : k < j + 1 then p.2 ⟨k, hk⟩ else 0
  have hentry (i : ℕ) : Continuous (entry i) := by
    by_cases hi : i < j + 1
    · simp only [entry, dite_eq_left hi]
      exact (continuous_apply (⟨i, hi⟩ : Fin (j + 1))).comp
        (continuous_snd : Continuous (Prod.snd : Y × _ → (Fin (j + 1) → CoefficientRgHistoryEntry)))
    · simp only [entry, dite_eq_right hi]
      exact continuous_const
  have hq : Continuous (fun p => (criticalTailRatio ^ k • (entry k p).1,
      criticalTailRatio ^ k • (entry k p).2.1)) :=
    ((hentry k).fst.const_smul (criticalTailRatio ^ k)).prodMk
      ((hentry k).snd.fst.const_smul (criticalTailRatio ^ k))
  have hl : Continuous (fun p => t p.1 + ∑ i ∈ Finset.range k,
      criticalTailRatio ^ i * (entry i p).2.2) :=
    (ht.comp continuous_fst).add (continuous_finsetSum _ fun i _ => (hentry i).snd.snd.const_mul _)
  exact ⟨hq, hl⟩

end TiltedIsing.Impl.RG
