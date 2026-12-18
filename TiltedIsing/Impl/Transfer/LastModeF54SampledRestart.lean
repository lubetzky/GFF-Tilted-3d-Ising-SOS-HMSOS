-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCounterterm
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledShellReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingF54CausalShift
import TiltedIsing.Impl.Transfer.LastModeMovingOnsiteChartMatch
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteChart
import Mathlib.Tactic

/-! # Sampled restart on the active finite grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

set_option backward.isDefEq.respectTransparency false in
private theorem localizedKineticCorrection_periodized
    (D : AdaptedInfraredCutoffData) (z : ℂ) (coeff output : JetLocalCoefficients)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s sChart : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < sChart)
    (hn : ∀ w, coeff.nu w = output.nu w) (hquartic : coeff.quartic = output.quartic)
    (hslope : ∀ w a, coeff.slope w a - output.slope w a =
      -z * linearDispersion D.shell w (jetMomentumBasis a) / (1 + z)) :
    let A := (JetKernel.localize D.shell.p s coeff).add
      ((JetKernel.localize D.shell.p s output).smul (-1))
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (k : Fin (n + 1)) :=
      (if (α k.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α k.succ).1))⁻¹
        else τ (infraredLabelFlavor (α k.succ).1)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α k γ, ‖phase n α k γ‖ = 1),
    ∃ hA : A.FiniteAt κ ρ sChart,
      A.periodizedChart Γ phase hphase κ ρ sChart hκ hρ hs hA =
        witnessGridChartAlternating Γ τ hτ κ ρ sChart hρ hs
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ sChart (z / (1 + z))) := by
  intro A phase hphase
  let slope (w a : Fin 2) := -z * linearDispersion D.shell w (jetMomentumBasis a) / (1 + z)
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
    rw [← (show coeff.slope i.1 i.2 - output.slope i.1 i.2 = slope i.1 i.2 from
      hslope i.1 i.2)]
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
  have hU : lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ sChart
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
  change _ = W (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ sChart (z / (1 + z)))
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

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed-minus-output local correction periodizes to the physical
kinetic chart. Subtracting that kinetic chart from the periodized next 
input gives the same active readout as the untrimmed sampled shell output.
The same correction can therefore be used in the finite integration and
its vacuum readout (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledRestart_of_forwardStep
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (hH : SourceCriticalHistoryReal H) (hV : V.PhysicalReal)
    (j : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (W : RenormalizedQuasiparticleInteraction)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ k := 1 + (R.z (k + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory H ζ
    let A := criticalOuterHistory P
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let U k := G.flowOutput D.shell A V k
    let output k := (U k).localReadout (infraredScale Dh.shell (k + 1))
    SourceCriticalForwardStep (fun _ k =>
      ⟨fun w => (output k).nu w - 2 * (P.localCoefficients k).nu w,
        fun w i => (output k).slope w i - (P.localCoefficients k).slope w i -
          (R.z (k + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ k,
        (output k).quartic - (P.localCoefficients k).quartic⟩) H →
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let I := G.irrelevantFlow D.shell A V (j + 1)
    let input := G.flowInput D.shell A V (j + 1)
    ∀ (hU : (U j).FiniteAt κ ρ s) (hI : I.FiniteAt κ ρ s) (hinput : input.FiniteAt κ ρ s),
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (k : Fin (n + 1)) :=
      (if (α k.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α k.succ).1))⁻¹
        else τ (infraredLabelFlavor (α k.succ).1)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n α k γ, ‖phase n α k γ‖ = 1),
    let chart (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :=
      K.periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs hK
    let Pj := JetKernel.localize D.shell.p s (A.localCoefficients (j + 1))
    let Lj := JetKernel.localize D.shell.p s ((U j).localReadout s)
    let counterterm := Pj.add (Lj.smul (-1))
    let z := (R.z (j + 1) : ℂ)
    let correction := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s (z / (1 + z)))
    let shift := chart input hinput - correction - chart (U j) hU
    let active := finiteVolumeAdaptedActiveModes D (j + 1)
      (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    (∃ hQ : counterterm.FiniteAt κ ρ s, chart counterterm hQ = correction) ∧
    WitnessGridChartBalanced shift ∧
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
      (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s shift) = 0 := by
  letI := jetF54SamplingKernel D
  intro Dh R ζ P A g G U output hstep s hs I input hU hIrrelevant hinput phase hphase chart Pj Lj
    counterterm z correction shift active
  obtain ⟨hm, hv, hq⟩ := lastMode_sampledCounterterm_readout_of_forwardStep D V H hH hV hstep j
  let sh := infraredScale Dh.shell (j + 1)
  obtain ⟨hf, he⟩ := localizedKineticCorrection_periodized D z (P.localCoefficients (j + 1))
    (output j) Γ τ hτ κ ρ sh s hκ.le hρ hs hm hq hv hphase
  have hP : Pj = JetKernel.localize D.shell.p sh (P.localCoefficients (j + 1)) :=
    criticalOuterHistory_localize D P (j + 1)
  have hL : Lj = JetKernel.localize D.shell.p sh (output j) :=
    localize_readout_eq_of_scales (U j) hs.ne' (div_pos Dh.shell.dStar.property (by positivity)).ne'
  have hQ : counterterm =
      (JetKernel.localize D.shell.p sh (P.localCoefficients (j + 1))).add
        ((JetKernel.localize D.shell.p sh (output j)).smul (-1)) :=
    congrArg₂ (fun P L : JetKernel D.shell.p => P.add (L.smul (-1))) hP hL
  let hfin := hQ.symm ▸ hf
  have hchart : chart counterterm hfin = correction := by
    have heq : (⟨counterterm, hfin⟩ : {K : JetKernel D.shell.p // K.FiniteAt κ ρ s}) =
        ⟨_, hf⟩ := Subtype.ext hQ
    exact (congrArg (fun K => chart K.val K.property) heq).trans he
  refine ⟨⟨hfin, hchart⟩, ?_⟩
  exact f54_shift_of_periodizedCorrection D j Γ W τ hτ grid κ ρ hκ hρ
    g (G.flowInput D.shell A V j) Pj (A.normalization j) correction
    hU hIrrelevant hinput hfin hphase hchart

end TiltedIsing.Impl.Transfer
