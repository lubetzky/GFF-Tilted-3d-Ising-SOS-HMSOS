-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysicalReality
public import TiltedIsing.Impl.RG.JetKernelInitialRepresentation
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalReality
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # Read the moving first-step self-energy in the matching chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped ComplexConjugate

/-- The symbol of the actual moving first-step interaction at a
quasi-momentum is its physical paired Fourier symbol at the shifted
momentum (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem movingFirstStep_jetPairSymbol_eq_physical
    [LinearOrder FieldOccurrence] (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (w : Fin 2) (q : ℝ × ℝ) :
    W.toJetKernel.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      movingFirstStepPhysicalPairSymbol K (W.fermiPoint w + q) := by
  rw [W.toJetKernel_symbol 1 le_rfl]
  have hl : jetQuadraticLabels w = rgLocalQuadraticLabels w := by
    funext i
    fin_cases w <;> fin_cases i <;> rfl
  rw [hl]
  have hq : infraredPhysicalMomenta W.fermiPoint (rgLocalQuadraticLabels w) (fun _ => q) =
      fun i => if i = 0 then W.fermiPoint w + q else -(W.fermiPoint w + q) := by
    funext i
    fin_cases w <;> fin_cases i <;> rfl
  rw [hq]
  exact movingFirstStepPhysicalPairSymbol_eq_lattice W K hW w _

/-- The Taylor slope read by the initial jet is the same slope whose
continuity and smallness are supplied by the moving first integration.
The affine momentum shift has derivative one in each direction
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem movingFirstStep_localReadout_slope_eq_physical
    [LinearOrder FieldOccurrence] (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (a c : {x : ℝ // 0 < x}) (hK : anchoredKernelNorm K a c < ⊤)
    (s : ℝ) (w j : Fin 2) :
    (W.toJetKernel.localReadout s).slope w j =
      movingFirstStepPhysicalPairSlope K (W.fermiPoint w) j := by
  let p := W.fermiPoint w
  let z := if j = 0 then p.1 else p.2
  let f (t : ℝ) := movingFirstStepPhysicalPairSymbol K
    (if j = 0 then (t, p.2) else (p.1, t))
  have hshift : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
    exact (hasDerivAt_id (0 : ℝ)).const_add z
  have hderiv : HasDerivAt f (movingFirstStepPhysicalPairSlope K p j) (z + 0) := by
    rw [add_zero]
    exact movingFirstStepPhysicalPairSlope_hasDerivAt K a c hK p j
  have h := (hderiv.scomp 0 hshift).deriv
  change deriv (fun t : ℝ =>
      W.toJetKernel.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis j)) 0 = _
  have he : (fun t : ℝ => W.toJetKernel.symbol 1 (jetQuadraticLabels w)
      (fun _ => t • jetMomentumBasis j)) = fun t => f (z + t) := by
    funext t
    rw [movingFirstStep_jetPairSymbol_eq_physical W K hW]
    fin_cases j <;> simp [p, z, f, jetMomentumBasis, Prod.smul_mk] <;>
      congr 1 <;> apply Prod.ext <;> simp
  rw [he]
  simpa only [Function.comp_def, one_smul] using h

/-- The two physical first-step fields in the matching map are
continuous and obey the common bound from the signed family. The
constant is fixed at the anchored norm parameters before the family
and the chart positions (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem movingFirstStep_matchingReadout_of_anchoredNorm
    [LinearOrder FieldOccurrence] (a c : {u : ℝ // 0 < u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [TopologicalSpace Y]
      (W : Y → RenormalizedQuasiparticleInteraction) (K : Y → Finset FieldOccurrence → ℂ)
      (_hW : ∀ y n α x, (W y).lattice.coefficient n α x =
        initialEndpoint_orderedSupport (K y) (initialEndpoint_originalTuple α (fun i => -x i)))
      (_hK : ∀ A, Continuous fun y => K y A) (_hp : Continuous fun y => (W y).fermiPoint 0)
      (b : ℝ) (_hb : 0 ≤ b)
      (_hbound : ∀ y, anchoredKernelNorm (K y) a c ≤ ENNReal.ofReal b)
      (s : ℝ) (_hs : 0 < s),
      let σ y := (W y).toJetKernel.symbol 1 (jetQuadraticLabels 0) 0
      let g y := (((W y).toJetKernel.localReadout s).slope 0 0,
        ((W y).toJetKernel.localReadout s).slope 0 1)
      Continuous σ ∧ Continuous g ∧ ∀ y, s⁻¹ * ‖σ y‖ + ‖g y‖ ≤ (s⁻¹ + 1) * (C * b) := by
  obtain ⟨C, hC, hdata⟩ := movingFirstStep_physicalPairedJets_of_anchoredNorm a c
  refine ⟨C, hC, ?_⟩
  intro Y _ W K hW hK hp b hb hbound s hs σ g
  obtain ⟨hσ, hg, hsmall⟩ := hdata K (fun y => (W y).fermiPoint 0) hK hp b hb hbound
  have hσ_eq (y : Y) :
      σ y = movingFirstStepPhysicalPairSymbol (K y) ((W y).fermiPoint 0) := by
    change (W y).toJetKernel.symbol 1 (jetQuadraticLabels 0) (fun _ => (0 : ℝ × ℝ)) = _
    simpa only [add_zero] using movingFirstStep_jetPairSymbol_eq_physical (W y) (K y)
      (hW y) 0 0
  have hg_eq (y : Y) (j : Fin 2) :
      ((W y).toJetKernel.localReadout s).slope 0 j =
        movingFirstStepPhysicalPairSlope (K y) ((W y).fermiPoint 0) j :=
    movingFirstStep_localReadout_slope_eq_physical (W y) (K y) (hW y) a c
      ((hbound y).trans_lt ENNReal.ofReal_lt_top) s 0 j
  refine ⟨hσ.congr (fun y => (hσ_eq y).symm), ?_, fun y => ?_⟩
  · change Continuous (fun y => (((W y).toJetKernel.localReadout s).slope 0 0,
      ((W y).toJetKernel.localReadout s).slope 0 1))
    simp only [hg_eq]
    exact ((continuous_apply 0).comp hg).prodMk ((continuous_apply 1).comp hg)
  · rw [hσ_eq]
    have hgy : ‖g y‖ ≤ C * b := by
      change max ‖((W y).toJetKernel.localReadout s).slope 0 0‖
        ‖((W y).toJetKernel.localReadout s).slope 0 1‖ ≤ _
      rw [hg_eq, hg_eq]
      exact max_le
        ((norm_le_pi_norm _ _).trans (hsmall y).2)
        ((norm_le_pi_norm _ _).trans (hsmall y).2)
    calc
      _ ≤ s⁻¹ * (C * b) + C * b :=
        add_le_add (mul_le_mul_of_nonneg_left (hsmall y).1 (inv_nonneg.mpr hs.le)) hgy
      _ = _ := by ring

/-- The real signed moving coefficients and the conjugate Fermi points
give a real local readout for the actual jet kernel in either chart
(eq. (5.21) [`eq:physical-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem movingFirstStep_localReadout_real_of_signedCoefficients
    [LinearOrder FieldOccurrence] (W : RenormalizedQuasiparticleInteraction)
    (K : Finset FieldOccurrence → ℂ)
    (hW : ∀ n α x, W.lattice.coefficient n α x =
      initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α (fun i => -x i)))
    (hK : ∀ S, conj (K S) = K S) (hp : W.fermiPoint 1 = -W.fermiPoint 0) (s : ℝ) :
    CriticalLocalCoefficientsReal (W.toJetKernel.localReadout s) := by
  apply W.toJetKernel.localReadout_real_of_conjugateSymbols s
  · intro w q
    have hswap : W.fermiPoint (criticalFermiExchange w) = -W.fermiPoint w := by
      fin_cases w
      · exact hp
      · change W.fermiPoint 0 = -W.fermiPoint 1
        rw [hp, neg_neg]
    rw [movingFirstStep_jetPairSymbol_eq_physical W K hW,
      movingFirstStep_jetPairSymbol_eq_physical W K hW, hswap, ← neg_add]
    exact (movingFirstStepPhysicalPairJets_reflect K hK _).1
  · have hQ : W.toJetKernel.symbol 3 id 0 =
        rgOrderedKernelQuarticLocalValue W.localResonantKernel := by
      rw [W.toJetKernel_symbol 3 (by decide), movingFirstStep_quarticLocalValue_eq]
      simp only [rgLocalQuarticLabels, rgOrderedKernelFourier,
        RenormalizedQuasiparticleInteraction.kernel, infraredFermiPhase,
        rgOrderedKernelFourierPhase, infraredPhysicalMomenta, Pi.zero_apply, add_zero,
        rgIntegerDisplacement]
    have hc : InfraredReciprocalMomentum
        (jetWordMomentum W.fermiPoint (fun i : Fin 4 => (id i, JetMultiIndex.zero)) +
          jetQuasiMomentum (id : Fin 4 → Fin 4) 0) := by
      refine ⟨0, 0, ?_⟩
      simp [jetWordMomentum, jetQuasiMomentum, jetLabelSign,
        infraredSignedMomentum, infraredLabelFlavor, Fin.sum_univ_succ]
      rfl
    have he : W.toJetKernel.symbol 3 criticalQuarticExchange 0 = W.toJetKernel.symbol 3 id 0 := by
      simpa [Function.id_comp, Pi.zero_comp, criticalQuarticExchange_sign] using
        W.toJetKernel.symbol_permute 3 id 0 hc criticalQuarticExchange
    rw [he, hQ]
    exact (movingFirstStep_quarticReal_of_reflectedLattice W K hW hK hp).symm

end TiltedIsing.Impl.RG
