-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeCausalLocalCorrection
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.RG.CriticalFlowCausalReality
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import TiltedIsing.Impl.Transfer.LastModeMovingOnsiteChartMatch
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteChart
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
import Mathlib.Tactic

/-! # Periodized planar kinetic correction in the incoming BBF norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

set_option backward.isDefEq.respectTransparency false in
/-- The planar prescribed-minus-integrated correction periodizes to the
alternating physical slope chart. This compares the spatial coefficients
of the whole correction, including the permuted words used in the
winding norm (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.localCorrection_periodized_eq_of_causalStep
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ sChart : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < sChart) :
    let D := criticalHalfCutoff M.infrared
    let H := M.bulk.flow.history
    let full := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) false
    let reference := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) true
    let V := M.bulk.initialInteraction
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.infrared H.lambda)
    let ζ k := 1 + (R.z (k + 1) : ℂ)
    let g := criticalCausalShells D full R.z R.Z false
    let prescribed := sourceCriticalPrescribedHistory H ζ
    let s := infraredScale D.shell (j + 1)
    let output := (coefficientRgSampledIntegratedKernel M.infrared g (criticalOuterHistory prescribed) V (j + 1)).localReadout s
    let coeff := prescribed.localCoefficients (j + 1)
    let A := (JetKernel.localize D.shell.p s coeff).add
      ((JetKernel.localize D.shell.p s output).smul (-1))
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta M.infrared V) H →
    M.bulk.referenceNormalization = R.Z →
    V.PhysicalReal → SourceCriticalHistoryReal H →
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (k : Fin (n + 1)) =>
      (χ (α k.succ)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α k γ, ‖phase n α k γ‖ = 1),
    ∃ hA : A.FiniteAt κ ρ sChart,
      A.periodizedChart Γ phase hphase κ ρ sChart hκ hρ hs hA =
        witnessGridChartAlternating Γ τ hτ κ ρ sChart hρ hs
          (lastMode_causalLinearCorrectionChart Γ τ M.infrared.shell κ ρ sChart
            (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1)))) := by
  intro D H full reference V R ζ g prescribed s output coeff A hstep hZ hV hH χ phase hphase
  have hloc (k : ℕ) : CriticalLocalCoefficientsReal (prescribed.localCoefficients k) :=
    ⟨hH.1 k, hH.2 k, Complex.conj_ofReal _⟩
  have hζ (k : ℕ) : ∃ r : ℝ, prescribed.normalization k = (r : ℂ) :=
    ⟨1 + R.z (k + 1), by
      change 1 + (R.z (k + 1) : ℂ) = ((1 + R.z (k + 1) : ℝ) : ℂ)
      rw [Complex.ofReal_add, Complex.ofReal_one]⟩
  have hg := criticalCausalShells_reflect D full
    (criticalMatchingShell_reflect D (adaptedInfraredCutoff M.infrared 0)
      (adaptedInfraredCutoff_even M.infrared 0) false) R.z R.Z false
  have ho : CriticalLocalCoefficientsReal output :=
    (coefficientRgSampledIntegratedKernel_physicalReal_of_realHistory
      M.infrared V H hV hH (j + 1)).localReadout s
  obtain ⟨hn, hv, h4⟩ := M.localCorrection_readout_of_causalStep hstep j
  change ∀ w, coeff.nu w = output.nu w at hn
  have hquartic : coeff.quartic = output.quartic :=
    h4.trans (Complex.conj_eq_iff_re.mp ho.2.2)
  let z := M.torusHistory.z (j + 1)
  let slope (w a : Fin 2) := -z * linearDispersion M.infrared.shell w (jetMomentumBasis a) / (1 + z)
  have hslope (w a : Fin 2) : coeff.slope w a - output.slope w a = slope w a := by
    dsimp only [slope, z]
    rw [M.torusHistory_z_eq_of_causalNormalization hZ j]
    exact hv w a
  let K (i : Fin 2 × Fin 2) := jetLocalQuadratic D.shell.p i.1 (JetMultiIndex.unit i.2)
    (Complex.I * slope i.1 i.2)
  have hker : A = JetKernel.finSum K := by
    apply JetKernel.ext_value
    funext n a x
    simp only [A, JetKernel.localize, JetKernel.add, JetKernel.smul, JetKernel.finSum, hn, hquartic,
      ← Finset.sum_sub_distrib, neg_one_mul, ← sub_eq_add_neg, add_sub_add_right_eq_sub,
      add_sub_add_left_eq_sub]
    apply Finset.sum_congr rfl
    intro i _
    change (jetLocalQuadratic _ _ _ _).value n a x -
      (jetLocalQuadratic _ _ _ _).value n a x = (K i).value n a x
    simp only [K, jetLocalQuadratic, JetKernel.onsite]
    split_ifs <;> try simp only [sub_self]
    rw [← hslope i.1 i.2]
    ring
  have hOnsite (i : Fin 2 × Fin 2) : (K i).IsOnsite :=
    jetLocalQuadratic_isOnsite D.shell.p i.1 _ _
  have hDegree (i : Fin 2 × Fin 2) (n : ℕ) (hn : 2 < n) (a : Fin n → JetLeg)
      (x : Fin n → ℤ × ℤ) : (K i).value n a x = 0 := by
    simp only [K, jetLocalQuadratic, JetKernel.onsite, dite_eq_right (Nat.ne_of_gt hn)]
  have hSum : (JetKernel.finSum K).FiniteAt κ ρ sChart :=
    (JetKernel.IsOnsite.finSum K hOnsite).finiteAt_of_degree_bound 2
      (fun n hn a x => by simp only [JetKernel.finSum, hDegree _ n hn, Finset.sum_const_zero])
      κ ρ sChart
  refine ⟨hker.symm ▸ hSum, ?_⟩
  let W := witnessGridChartAlternating Γ τ hτ κ ρ sChart hρ hs
  let U (i : Fin 2 × Fin 2) := lastMode_onsiteJetChart Γ τ κ ρ sChart i.1 (JetMultiIndex.unit i.2)
    (Complex.I * slope i.1 i.2)
  have hU : lastMode_causalLinearCorrectionChart Γ τ M.infrared.shell κ ρ sChart
      (z / (1 + z)) = ∑ i, U i := by
    rw [Fintype.sum_prod_type]
    unfold lastMode_causalLinearCorrectionChart
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [U, slope, jetMomentumBasis]
    congr 1
    ring
  have hK (i : Fin 2 × Fin 2) : (K i).FiniteAt κ ρ sChart :=
    (hOnsite i).finiteAt_of_degree_bound 2 (hDegree i) κ ρ sChart
  have hp (i : Fin 2 × Fin 2) :
      W (U i) = (K i).periodizedChart Γ phase hphase κ ρ sChart hκ hρ hs (hK i) :=
    lastMode_alternatingOnsiteJetChart_eq_periodized Γ τ hτ κ ρ sChart hκ hρ hs
      D.shell.p i.1 _ _ hphase (hK i)
  change _ = W (lastMode_causalLinearCorrectionChart Γ τ M.infrared.shell κ ρ sChart (z / (1 + z)))
  rw [hU, map_sum]
  simp_rw [hp]
  apply lp.ext
  funext i
  obtain ⟨n, a, x⟩ := i
  let mass : ℂ := finiteVolumeJetChartWeight Γ κ ρ sChart ⟨n, a, x⟩
  rw [lp.coeFn_sum, Finset.sum_apply]
  change mass * A.periodizedRelativeRow Γ (n + 1) a (phase n a) x =
    ∑ i, mass * (K i).periodizedRelativeRow Γ (n + 1) a (phase n a) x
  rw [← Finset.mul_sum, hker]
  apply congrArg (mass * ·)
  let e := finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))
  let term (i : Fin 2 × Fin 2) (γ : Fin (n + 1) → Γ) :=
    (∏ k, phase n a k (γ k)) * (K i).value (n + 2) a (Fin.cons 0 (e (x, γ)))
  have hsum (i : Fin 2 × Fin 2) : Summable (term i) :=
    ((K i).periodizedRelativeRow_summable Γ n a (phase n a) (hphase n a) x hκ hρ hs (hK i)).of_norm
  change _ = ∑ i, ∑' γ, term i γ
  rw [← Summable.tsum_finsetSum (fun i _ => hsum i)]
  apply tsum_congr
  intro γ
  change (∏ k, phase n a k (γ k)) *
    (∑ i, (K i).value (n + 2) a (Fin.cons 0 (e (x, γ)))) = ∑ i, term i γ
  dsimp only [term]
  exact Finset.mul_sum _ _ _

end TiltedIsing.Impl.Transfer
