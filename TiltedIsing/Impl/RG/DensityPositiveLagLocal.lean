-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPhysicalUnitMemory
public import TiltedIsing.Impl.RG.DensityMarkedOrdinaryBilinear
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalBlocks
import TiltedIsing.Impl.RG.DensityOuterAbsoluteMass
import TiltedIsing.Impl.RG.DensityPhysicalTrimPairing

public section

namespace TiltedIsing.Impl.RG

open Packet3

/-- At each fixed incoming degree and jet word, the disc weight is
bounded below by a positive constant independent of the positions. -/
theorem sourceRGRawRows_summable_of_discMass
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (U : SourceRGRawKernel)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖)
    (l : ℕ) (α : Fin (2 * l + 2) → JetLeg) : Summable (U (2 * l + 2) α) := by
  let n := 2 * l + 2
  let c := ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * s ^ jetWordOrder α * (s ^ 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let f (x : Fin n → ℤ × ℤ) : HmsosSampledSourceCoefficient := ⟨n, α, x⟩
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sigma.mk.inj h).2.eq
  have hmass : Summable (fun x => c * ‖U n α x‖) := by
    refine (hU.comp_injective hf).of_nonneg_of_le
      (fun x => mul_nonneg hc.le (norm_nonneg _)) (fun x => ?_)
    change c * ‖U n α x‖ ≤ hmsosSampledSourceDiscWeight κ ρ s 0 (f x) * ‖U n α x‖
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [show hmsosSampledSourceDiscWeight κ ρ s 0 (f x) =
      c * jetPositionWeight κ s (Fin.cons 0 x) by
        simp only [hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, f, c, mul_assoc]]
    apply le_mul_of_one_le_right hc.le
    unfold jetPositionWeight
    exact Real.one_le_exp (by positivity)
  exact ((summable_mul_left_iff hc.ne').mp hmass).of_norm

/-- Both pieces of the signed contraction have absolutely summable
black–white rows under the incoming marked disc mass. -/
theorem sourceRGRawMarkedContraction_bilinearRow_summable_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖)
    (w w' : Fin 2) :
    Summable (sourceRGRawMarkedContraction g V.value U 2
      ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]) := by
  have hSqrt : Real.sqrt (1 / 2 : ℝ) ≤ 11 / 15 := Real.sqrt_le_iff.mpr (by norm_num)
  have hSelfReserve : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5 := by
    linarith only [hSqrt, hReserve]
  have hSelf := (sourceRGRawSelfCorrection_absoluteMass_le_of_discMass
    G hρ hSelfReserve U w w' hU).1.of_norm
  have hBranch := (sourceRGRawMarkedBranching_absoluteMass_le_of_correctionMass
    G hρ hReserve V hV hSmall U w w' hU).1.of_norm
  exact hSelf.add hBranch

/-- At positive lag the incoming Item 5 local read vanishes. The local
operators on a centered representative therefore read the same entry as
the signed physical prefix contraction, using the adapted ordinary action
to pass from the prefix input to the matched input. -/
theorem Packet3.Item5PrimitivePrefix.unitMatrix_eq_localOperators_of_centeredPairing
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ K C c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hCausal : O.FlowIsCausal) (hNorm : O.HasCausalNormalization K)
    (hNormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    {j k : ℕ} (hk : k < j) (hρ : 0 < ρ) (hDegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hSmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (A : HmsosSampledOneSourceShellOperators D O κ ρ C j)
    (B : Item5PrimitivePrefix (physicalKernelChart D false)) (hz : (B.history 0).2 = 0)
    (e : CoefficientRgEdge) (he : anchor e = 0) (a b : Fin 2)
    (J : JetKernel D.shell.p) (W : SourceRGRawKernel) (v : SourceRGRawSourceSpace) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let U := (B.withUnitSource k e a b).sourcePrepared j [e]
    B.paired j = g → B.sourcePrepared j [] = J.value → 1 + B.outgoing j = ζ →
    (sourceRGActionSetoid D j).r J V →
    J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
    s ≤ 1 → V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    SourceRGRawExteriorField U → SourceRGRawExteriorField W →
    (∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, W n α x = 0) →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    HmsosSampledSourceCenteredPairingAt D j
      (fun n α x => U n α (fun l => x l + anchor e)) W →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ u w, B.unitMatrix j k e (u, w) (a, b) = (A.selfLocal v + A.branchLocal (0, v)) u w := by
  intro s ζ g V U hPair hOrd hOut hAction hJ hJsmall hs hV hVbound hReserve hLocalReserve
    hUext hWext hWdeg hU hCentered hv u w
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hVsmall := (mul_le_mul_of_nonneg_left hVbound
    (div_nonneg G.line_pos.le G.gram_pos.le)).trans hSmall
  have hΓ : sourceRGRawBilinearReadout U = 0 := by
    funext w w'
    have hLeg : (fun i => ((![jetBlackLabel w, jetWhiteLabel w'] : Fin 2 → Fin 4) i,
        JetMultiIndex.zero)) =
        ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] := by
      funext i
      fin_cases i <;> rfl
    have hZero (x : Fin 2 → Pt) : U 2
        ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x = 0 := by
      rw [← hLeg]
      exact B.withUnitSource_sourcePrepared_zeroDerivative_of_lt
        hk e a b ![jetBlackLabel w, jetWhiteLabel w'] x
    simp only [sourceRGRawBilinearReadout, hZero, tsum_zero, Pi.zero_apply]
  have hRows := sourceRGRawMarkedContraction_bilinearRow_summable_of_discMass
    G hρ hLocalReserve J hJ hJsmall U hU u w
  have hUrow := sourceRGRawRows_summable_of_discMass G.kappa_nonneg hρ G.scale_pos U hU
  have hOrd' := (B.withUnitSource_sourcePrepared_nil j k e a b).trans hOrd
  have hUnit := B.unitMatrix_eq_markedContraction_readout_of_lt hz hk e a b u w
  dsimp only at hUnit
  rw [hPair, hOrd', hOut] at hUnit
  rw [hUnit hRows, sourceRGRawMarkedContraction_bilinearReadout_eq_of_ordinaryAction_and_reserve
    D _ j H hs hρ hLocalReserve hAction hJ hV hJsmall hVsmall U hU u w]
  have hProjection := hmsosSampledOneSourcePhysicalLocalProjection_of_centeredPairing
    O hCausal hNorm hNormSmall j hρ hDegree hSmall hM H 0 U W v
    hUext hWext hWdeg hUrow (by simpa only [he] using hCentered) hs hV hVbound hReserve
    (by simpa only [add_zero] using hU) hv A.selfLocal A.branchLocal A.self_local_sum A.branch_local_sum
  rw [hΓ] at hProjection
  have hRead := congrFun (congrFun hProjection u) w
  have hPhase (x : SourceRGRawSourceSpace) : sourceRGRawSourcePhaseIsometry D.shell.p 0 x = x := by
    apply Subtype.ext
    funext i
    change x i * renormalizedLatticeCharacter _ 0 = x i
    simp [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]
  have hLocalPhase (x : Fin 2 → Fin 2 → ℂ) :
      sourceRGRawLocalPhaseIsometry D.shell.p 0 x = x := by
    funext a b
    change x a b * renormalizedLatticeCharacter _ 0 = x a b
    simp [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]
  have hProd :
      ((sourceRGRawLocalPhaseIsometry D.shell.p 0).toContinuousLinearMap.prodMap
        (sourceRGRawSourcePhaseIsometry D.shell.p 0).toContinuousLinearMap) (0, v) = (0, v) :=
    Prod.ext (hLocalPhase 0) (hPhase v)
  simpa only [sourceRGRawTransportSelfLocal, sourceRGRawTransportBranchLocal,
    ContinuousLinearMap.comp_apply, hProd,
    LinearIsometry.coe_toContinuousLinearMap, neg_zero, hPhase, hLocalPhase,
    Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hRead

open scoped ENNReal in
/-- At the same scale the marked disc mass contains the bilinear
mass used by the physical trim, with the positions relative to
the edge anchor. -/
theorem Packet3.sourceBilinearMass_lt_top_of_markedDiscMass
    (e : CoefficientRgEdge) (U : SourceRGRawKernel) {κ ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z *
        ‖U z.1 z.2.1 (fun i => z.2.2 i + anchor e)‖) :
    sourceBilinearMass κ s (bilinear e U) < ⊤ := by
  let I := ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → ℤ × ℤ)
  let f (z : I) : HmsosSampledSourceCoefficient := ⟨2, (fun i => (z.1.1 i, z.1.2 i)), z.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a, m⟩, x⟩ ⟨⟨b, n⟩, y⟩ h
    have ht := (Sigma.mk.inj h).2.eq
    have hz := congrArg Prod.fst ht
    have ha : a = b := funext fun i => congrArg Prod.fst (congrFun hz i)
    have hm : m = n := funext fun i => congrArg Prod.snd (congrFun hz i)
    have hx : x = y := congrArg (Prod.snd : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ) → _) ht
    subst b n y
    rfl
  let c := ((ρ * Real.sqrt s) ^ 2 / (Nat.factorial 2 : ℝ)) * (s ^ 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let B := bilinear e U
  let w (z : I) := s ^ (∑ i, (z.1.2 i).order) *
    jetPositionWeight κ s (sourceBilinearAnchor z.2).val
  have hw (z : I) : 0 ≤ w z := by unfold w jetPositionWeight; positivity
  have hsum : Summable (fun z : I => c * (w z * ‖B z.1.1 z.1.2 z.2‖)) := by
    refine (hU.comp_injective hf).congr ?_
    intro z
    have hAnchor : (sourceBilinearAnchor z.2).val = Fin.cons 0 z.2 := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [Function.comp_apply, f, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight,
      jetWordOrder, w, hAnchor, B, bilinear, c]
    ring
  have hnonneg (z : I) : 0 ≤ w z * ‖B z.1.1 z.1.2 z.2‖ :=
    mul_nonneg (hw z) (norm_nonneg _)
  change (∑' z : I, ENNReal.ofReal (w z) * ‖B z.1.1 z.1.2 z.2‖ₑ) < ⊤
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (hw _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg ((summable_mul_left_iff hc.ne').mp hsum)]
  exact ENNReal.ofReal_lt_top

/-- The incoming marked disc mass pays all the raw rows and the
bilinear mass required by the centered pairing. -/
theorem Packet3.physicalSourceR_centeredPairing_of_markedDiscMass
    (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ {κ ρ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      ∀ (j : ℕ) (e : CoefficientRgEdge) (K : SourceRGRawKernel),
        SourceRGRawExteriorField K →
        (Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 z *
            ‖K z.1 z.2.1 (fun i => z.2.2 i + anchor e)‖) →
        HmsosSampledSourceCenteredPairingAt D (j + 1)
          (fun n α x => (physicalKernelChart A false).sourceR (j + 1) e K n α
            (fun i => x i + anchor e))
          (fun n α x => K n α (fun i => x i + anchor e)) := by
  intro D
  obtain ⟨κ₀, hκ₀, hTrim⟩ := physicalSourceR_centeredPairing_of_bilinearMass A
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ ρ hκ hCap hρ j e K hExt hMass
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hRows := sourceRGRawRows_summable_of_discMass hκ.le hρ hs
    (fun n α x => K n α (fun i => x i + anchor e)) hMass
  refine hTrim hκ hCap j e K hExt (fun k α => ?_)
    (sourceBilinearMass_lt_top_of_markedDiscMass e K hρ hs hMass)
  let shift := Equiv.addRight (fun _ : Fin (2 * k + 2) => -anchor e)
  refine ((hRows k α).comp_injective shift.injective).congr ?_
  intro x
  change K (2 * k + 2) α (fun i => x i + -anchor e + anchor e) = K (2 * k + 2) α x
  simp only [add_assoc, neg_add_cancel, add_zero]

end TiltedIsing.Impl.RG
