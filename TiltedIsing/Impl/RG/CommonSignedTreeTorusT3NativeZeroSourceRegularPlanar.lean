-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinarySampling
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.Transfer.LastModeMovingActiveClassReadout
import all TiltedIsing.Impl.Transfer.LastModeF54SampledRestart
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkCorrection
import Mathlib.Tactic

/-! # The planar restart on the native regular active grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- The normalized kinetic subtraction in the planar preparation. -/
@[expose] def physicalT3NativePlanarKinetic
    (A : AdaptedInfraredCutoffData) (j : ℕ) (z : ℂ) : JetKernel A.shell.p :=
  JetKernel.localize A.shell.p (infraredScale (physicalNativeShellChart A).shell j)
    ⟨0, fun w a => -z * linearDispersion (physicalNativeShellChart A).shell w (jetMomentumBasis a), 0⟩

/-- On the receiving action class the sampled trim preserves the
normalized raw action with its single kinetic subtraction. -/
theorem PhysicalT2BulkHistory.receivingClass_of_finiteAt
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell (j+1)
    let N := PhysicalT2BulkHistory.normalized A V (j+1)
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1
    let K := physicalT3NativePlanarKinetic A (j+1) (z / (1+z))
    N.FiniteAt κ ρ s → (PhysicalT2BulkHistory.input A V (j+1)).FiniteAt κ ρ s →
    (sourceRGActionSetoid D (j+1)).r (PhysicalT2BulkHistory.input A V (j+1)) (N.add K) := by
  intro D s N z K hN hIn
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let L := JetKernel.localize A.shell.p s
    ((PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1))
  let L₀ := JetKernel.localize A.shell.p s (N.localReadout s)
  let R := N.trim D.shell (j+1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hL₀ : L₀.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hInput : PhysicalT2BulkHistory.input A V (j+1) = L.add R :=
    PhysicalT2BulkHistory.input_succ A V j
  have hR : R.FiniteAt κ ρ s := by
    have h := hIn.add (hL.smul (-1)) hs.le
    convert h using 1
    rw [hInput]
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.add, JetKernel.smul, neg_one_mul]
    ring
  have hRaw : (sourceRGRemainder s N).FiniteAt κ ρ s :=
    sourceRGRemainder_finiteAt_of_finiteAt hs hN
  have hTrim : (sourceRGActionSetoid D (j+1)).r R (sourceRGRemainder s N) :=
    Quotient.exact (sourceRGAction_sampledTrim_eq_of_lowEquivalent D (j+1) hκ hρ hN hN
      (JetKernel.LowEquivalent.refl _ _) hR)
  let B := PhysicalT2BulkHistory.raw A V j
  let v := B.localReadout s
  have hLoc :
      (PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1) =
        ⟨fun w => v.nu w / (1+z),
          fun w a => (v.slope w a - z * linearDispersion D.shell w (jetMomentumBasis a)) / (1+z),
          v.quartic / (1+z)^2⟩ := by
    let C := physicalKernelChart A false
    let u := PhysicalT2BulkHistory.state A V j
    let u' := PhysicalT2BulkHistory.state A V (j+1)
    let z₀ := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
    have hu : u'.1 = Fin.snoc u.1 (C.readAtRatio (j := j) B z₀,z₀) := rfl
    have hz : z = z₀ := KernelChart.referenceAdvance_ratio C _ u
    change JetLocalCoefficients.mk (fun w => (u'.1 (Fin.last (j+1))).1.1 w / (1+z))
      (fun w a => (u'.1 (Fin.last (j+1))).1.2.1 w a / (1+z))
      (u'.1 (Fin.last (j+1))).1.2.2 = _
    rw [hu, Fin.snoc_last, hz]
    rfl
  have hNLoc := B.localReadout_normalize (1+z) s
  change jetFlowLocalEncode (N.localReadout s) = jetFlowLocalNormalize (1+z) (jetFlowLocalEncode v)
    at hNLoc
  have hLoc₀ : N.localReadout s = ⟨fun w => v.nu w / (1+z),
      fun w a => v.slope w a / (1+z), v.quartic / (1+z)^2⟩ := by
    calc
      _ = jetFlowLocalDecode (jetFlowLocalEncode (N.localReadout s)) := by
        cases N.localReadout s
        rfl
      _ = _ := by
        rw [hNLoc]
        simp only [jetFlowLocalDecode, jetFlowLocalEncode, jetFlowLocalNormalize,
          div_eq_mul_inv, mul_comm, inv_pow] <;> rfl
  have hLocAdd : L = L₀.add K := by
    apply JetKernel.ext_value
    funext n a x
    simp only [L, L₀, K, physicalT3NativePlanarKinetic, hLoc, hLoc₀, JetKernel.localize,
      JetKernel.finSum, JetKernel.add]
    change (∑ w : Fin 2, _) + (∑ i : Fin 2 × Fin 2, _) + _ = _
    have hMass (w : Fin 2) :
        (jetLocalQuadratic A.shell.p w JetMultiIndex.zero ((s : ℂ) * (0 : Fin 2 → ℂ) w)).value n a x = 0 := by
      simp [jetLocalQuadratic, JetKernel.onsite]
    have hQuartic : (jetLocalQuartic A.shell.p 0).value n a x = 0 := by
      simp [jetLocalQuartic, JetKernel.onsite]
    change _ = _ + ((∑ w : Fin 2, (jetLocalQuadratic A.shell.p w JetMultiIndex.zero
      ((s : ℂ) * (0 : Fin 2 → ℂ) w)).value n a x) + (∑ _i : Fin 2 × Fin 2, _) +
      (jetLocalQuartic A.shell.p 0).value n a x)
    simp only [hMass, hQuartic, Finset.sum_const_zero, zero_add, add_zero]
    have hSlope :
        (∑ i : Fin 2 × Fin 2, (jetLocalQuadratic A.shell.p i.1 (JetMultiIndex.unit i.2)
          (Complex.I * ((v.slope i.1 i.2 - z * linearDispersion D.shell i.1 (jetMomentumBasis i.2)) /
            (1+z)))).value n a x) =
        (∑ i : Fin 2 × Fin 2, (jetLocalQuadratic A.shell.p i.1 (JetMultiIndex.unit i.2)
          (Complex.I * (v.slope i.1 i.2 / (1+z)))).value n a x) +
        ∑ i : Fin 2 × Fin 2, (jetLocalQuadratic A.shell.p i.1 (JetMultiIndex.unit i.2)
          (Complex.I * (-(z / (1+z)) * linearDispersion D.shell i.1 (jetMomentumBasis i.2)))).value n a x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [jetLocalQuadratic, JetKernel.onsite]
      split_ifs <;> simp only [div_eq_mul_inv, add_zero, zero_add] <;> ring
    rw [hSlope]
    abel
  have hAlgebra : L.add (sourceRGRemainder s N) = N.add K := by
    rw [hLocAdd]
    apply JetKernel.ext_value
    funext n a x
    change L₀.value n a x + K.value n a x + (N.value n a x + (-1 : ℂ) * L₀.value n a x) =
      N.value n a x + K.value n a x
    ring
  intro n a q hq
  change @JetKernel.symbol A.shell.p (PhysicalT2BulkHistory.input A V (j+1)) n a q =
    @JetKernel.symbol A.shell.p (N.add K) n a q
  cases n with
  | zero =>
    rw [JetKernel.symbol_eq_zero_of_not_supported (PhysicalT2BulkHistory.input A V (j+1)) 0 a q (by intro h; have := h.1; omega),
      JetKernel.symbol_eq_zero_of_not_supported (N.add K) 0 a q (by intro h; have := h.1; omega)]
  | succ n =>
    have hEq := hTrim (n+1) a q hq
    change @JetKernel.symbol A.shell.p R (n+1) a q =
      @JetKernel.symbol A.shell.p (sourceRGRemainder s N) (n+1) a q at hEq
    rw [hInput, hL.symbol_add hR hκ.le hρ hs n a q, hEq,
      ← hL.symbol_add hRaw hκ.le hρ hs n a q, hAlgebra]

/-- The difference between the two periodized representatives is
exactly the normalized kinetic subtraction on the native active modes.
The raw and prepared chart are measured at the same receiving weights. -/
theorem physicalT3_nativeRegularPlanarRestart_of_finiteAt
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell (j+1)
    let I := PhysicalT2BulkHistory.input A V (j+1)
    let N := PhysicalT2BulkHistory.normalized A V (j+1)
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1
    ∀ (hI : I.FiniteAt κ ρ s) (hN : N.FiniteAt κ ρ s),
    let E := ExteriorAlgebra.map (G.projection D (j+1))
    let read := G.read D κ ρ (j+1)
    let B := bilinearForm G.modes (Matrix.diagonal fun i =>
      -(z / (1+z)) * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i))
    E (read (G.periodize D hκ.le hρ (j+1) I hI)) =
      E (read (G.periodize D hκ.le hρ (j+1) N hN) + B) := by
  classical
  intro D s I N z hI hN E read B
  let Γ := torusFirstStepModePeriodLattice T
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let τ := G.flavorTwist D
  have hτ : ∀ w x, ‖τ w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  let phase n (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) :=
    finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1
  have hphase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) (γ : Γ) :
      ‖phase n a i γ‖ = 1 := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one
    Γ D.shell.p θ hθ (a i.succ).1 γ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let K := physicalT3NativePlanarKinetic A (j+1) (z / (1+z))
  have hK : K.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hNK : (N.add K).FiniteAt κ ρ s := hN.add hK hs.le
  have hProj (a : Fin 4) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)
      (ha : ¬ momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ))) ≤ 2*s) :
      G.projection D (j+1) (finiteVolumeBBFGridField Γ G.grid a χ) = 0 := by
    let q := finiteVolumeBBFGridMomentum Γ τ ∘ G.grid
    let i := G.grid.symm (infraredLabelFlavor a, χ)
    have hq : q i = finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ) := by
      simp [q, i]
    have hmem : i ∉ coefficientRgRetainedCutoffModes D (j+1) q := by
      intro hi
      have hh := coefficientRgRetainedCutoffModes_subset_adaptedActiveModes D (j+1) q hi
      exact ha (hq ▸ (Finset.mem_filter.mp hh).2)
    change finiteVolumeActiveModeProjection (coefficientRgRetainedCutoffModes D (j+1) q)
      (if a.val % 2 = 0 then (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ • blackVector i else whiteVector i) = 0
    split_ifs <;> simp [hmem]
  have hClass := lastMode_periodizedChart_activeReadout_eq_of_actionClass Γ D (j+1) τ hτ
    G.grid (G.projection D (j+1)) hProj hκ.le hρ hs hI hNK
    (PhysicalT2BulkHistory.receivingClass_of_finiteAt A V j κ ρ hκ hρ hN hI)
  change E (read (G.periodize D hκ.le hρ (j+1) I hI)) =
      E (read (G.periodize D hκ.le hρ (j+1) (N.add K) hNK)) at hClass
  have hAdd : G.periodize D hκ.le hρ (j+1) (N.add K) hNK =
      G.periodize D hκ.le hρ (j+1) N hN + G.periodize D hκ.le hρ (j+1) K hK :=
    witnessLastMode_periodizedChart_add N K Γ phase hphase κ ρ s hκ.le hρ hs hN hK hNK
  let L : JetLocalCoefficients := ⟨0, fun w a =>
    -z * linearDispersion D.shell w (jetMomentumBasis a) / (1+z), 0⟩
  let L₀ : JetLocalCoefficients := ⟨0, 0, 0⟩
  have hKLoc : (JetKernel.localize D.shell.p s L).add
      ((JetKernel.localize D.shell.p s L₀).smul (-1)) = K := by
    apply JetKernel.ext_value
    funext n a x
    simp only [K, physicalT3NativePlanarKinetic, JetKernel.localize, L, L₀,
      JetKernel.add, JetKernel.smul, JetKernel.finSum, Pi.zero_apply, mul_zero]
    simp only [jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
    simp only [mul_zero, zero_mul, ite_self, dite_eq_ite,
      Finset.sum_const_zero, add_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp only [div_eq_mul_inv] <;> ring
  obtain ⟨hLoc, hPeriod⟩ := localizedKineticCorrection_periodized D z L L₀ Γ τ hτ
    κ ρ s s hκ.le hρ hs (fun _ => rfl) rfl (fun w a => by simp [L, L₀]) hphase
  let W := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s (z / (1+z))
  have hCorr : G.periodize D hκ.le hρ (j+1) K hK =
      witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs W := by
    simpa only [CoefficientRgSampledPhysicalGrid.periodize, finiteVolumeBBFGridRowPhase, hKLoc, W, τ, Γ, s] using hPeriod
  obtain ⟨hBal, hRead, _⟩ := lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ
    G.grid κ ρ hρ (j+1) (z / (1+z))
  have hW : read (G.periodize D hκ.le hρ (j+1) K hK) = B := by
    rw [hCorr]
    exact (witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ G.grid κ ρ s hρ hs W
      ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs W).mp hBal) hτ).trans hRead
  rw [hAdd, show ∀ X Y, read (X+Y) = read X + read Y from
    finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ G.grid κ ρ s, hW] at hClass
  exact hClass

end

end TiltedIsing.Impl.RG.Packet3
