-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMarkedOrdinaryCentered
public import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalRemainderProjection
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfRemainderPairing
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingRawReadout
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningBranchProjection

public section

namespace TiltedIsing.Impl.RG

private theorem outgoingWeightedMass_of_jointWeightedMass
    {I : Type*} {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (R : SourceRGRawKernel) (C : I → SourceRGRawKernel) :
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
    let term (i : SourceRGRawSourceIndex) (a : I) :=
      (w i : ℂ) * C a (2 * i.1 + 2) i.2.1 i.2.2
    Summable (fun z : SourceRGRawSourceIndex × I =>
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖) →
    (∀ i, Summable (term i) →
      (w i : ℂ) * R (2 * i.1 + 2) i.2.1 i.2.2 = ∑' a, term i a) →
    Summable (fun i : SourceRGRawSourceIndex => w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖) := by
  intro w term hMass hSum
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hNorm (z : SourceRGRawSourceIndex × I) : ‖term z.1 z.2‖ =
      w z.1 * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖ := by
    rw [show ‖term z.1 z.2‖ = ‖(w z.1 : ℂ)‖ * ‖C z.2 (2 * z.1.1 + 2) z.1.2.1 z.1.2.2‖
      from norm_mul _ _, Complex.norm_real, Real.norm_of_nonneg (hw z.1)]
  have hJoint : Summable (fun z : SourceRGRawSourceIndex × I => ‖term z.1 z.2‖) :=
    hMass.congr fun z => (hNorm z).symm
  refine hJoint.prod.of_nonneg_of_le
    (fun i => mul_nonneg (hw i) (norm_nonneg _)) (fun i => ?_)
  change w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖ ≤ ∑' a, ‖term i a‖
  rw [← Real.norm_of_nonneg (hw i), ← Complex.norm_real, ← norm_mul,
    hSum i (hJoint.prod_factor i).of_norm]
  exact norm_tsum_le_tsum_norm (hJoint.prod_factor i)

private theorem normalizedMarkedContraction_offPositiveEven
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (n : ℕ) (hn : ∀ l, n ≠ 2 * l + 2)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V U) n α x = 0 := by
  have hZero {r : ℕ} (d : JetKernelOneStepColorDatum r) (Y : Fin r → SourceRGRawKernel) :
      sourceRGRawColorContraction g r d Y n α x = 0 := by
    have hne : n ≠ d.external := by
      intro he
      have h₂ : 2 ≤ d.external := d.nonconstant
      obtain ⟨m, hm⟩ := d.external_even
      exact hn (m - 1) (by omega)
    exact dite_eq_right hne
  simp only [sourceRGRawNormalize, sourceRGRawMarkedContraction, hZero,
    Finset.sum_const_zero, mul_zero, tsum_zero, add_zero]

/-- The normalized signed contraction has full incoming disc mass at
the successor scale. The weighted unary and branching series pay the
noncontact coordinates, and the finite contact sector completes the mass. -/
theorem sourceRGRawNormalizedMarkedContraction_halfDiscMass_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (ζ : ℂ) (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    let R := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V.value U)
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 z * ‖R z.1 z.2.1 z.2.2‖) := by
  intro R
  have hUnary := outgoingWeightedMass_of_jointWeightedMass hρ G.scale_pos
    (sourceRGRawNormalizedSelf g ζ U)
    (fun z : JetKernelOneStepCanonicalSelfIndex =>
      sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum (fun _ => U)))
    (sourceRGRawNormalizedSelf_datumMass G hκ hρ ζ hSelf U hU) (fun i _ => by
      simp only [sourceRGRawNormalizedSelf, sourceRGRawNormalize, ← tsum_mul_left])
  have hBranching := outgoingWeightedMass_of_jointWeightedMass hρ G.scale_pos
    (sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U))
    (sourceRGRawActiveOutgoingBranchKernel g ζ V.value U)
    (sourceRGRawActiveOutgoingBranchMass_of_ordinaryReserve G hκ hρ ζ hBranch V hV hSmall U hU)
    (fun i hi => hmsosSampledOneSourceOutgoingBranching_coordinate_eq_of_activeMass
      g ζ κ ρ s V.value U i hi)
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity [G.scale_pos]
  have hm : Summable (fun i : SourceRGRawSourceIndex => w i * ‖R (2 * i.1 + 2) i.2.1 i.2.2‖) := by
    refine (hUnary.add hBranching).of_nonneg_of_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) ?_
    intro i
    simp only [R, sourceRGRawNormalizedMarkedContraction_split, sourceRGRawAdd, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i)
  let v : SourceRGRawSourceSpace :=
    ⟨fun i => (w i : ℂ) * R (2 * i.1 + 2) i.2.1 i.2.2, memℓp_gen (by
      simpa only [ENNReal.toReal_one, Real.rpow_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw _)] using hm)⟩
  exact hmsosSampledSourceFullDiscMass_of_weightedCoordinates hρ (half_pos G.scale_pos)
    R v (normalizedMarkedContraction_offPositiveEven g ζ V.value U) (fun _ => rfl)

/-- In particular the normalized marked contraction is absolutely
summable in every positive even position row. -/
theorem sourceRGRawNormalizedMarkedContraction_rows_summable_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (ζ : ℂ) (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    ∀ l α, Summable (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V.value U)
      (2 * l + 2) α) :=
  sourceRGRawRows_summable_of_discMass hκ.le hρ (half_pos G.scale_pos) _
    (sourceRGRawNormalizedMarkedContraction_halfDiscMass_of_discMass
      G hκ hρ ζ hSelf hBranch V hV hSmall U hU)

private theorem normalizedMarkedContraction_exterior
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V : JetKernel p) {U : SourceRGRawKernel} (hU : SourceRGRawExteriorField U) :
    SourceRGRawExteriorField (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V.value U)) := by
  have hSelf (z : JetKernelOneStepCanonicalSelfIndex) :=
    sourceRGRawColorContraction_exteriorField_of_slots g z.datum (fun _ => U) (fun _ => hU)
  have hBranch (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :=
    sourceRGRawColorContraction_exteriorField_of_slots g d
      (Function.update (fun _ => V.value) i U) (fun l => by
        by_cases h : l = i
        · subst l
          simpa only [Function.update_self] using hU
        · simpa only [Function.update_of_ne h] using sourceRawExterior_of_jetKernel V)
  constructor
  · intro n α x π
    have hSign (r : ℕ) (z : ℂ) : (((r + 2).factorial : ℂ)⁻¹) * ((π.sign : ℂ) * z) =
        (π.sign : ℂ) * ((((r + 2).factorial : ℂ)⁻¹) * z) := mul_left_comm _ _ _
    simp only [sourceRGRawNormalize, sourceRGRawMarkedContraction,
      fun z => (hSelf z).1 n α x π, fun r d i => (hBranch r d i).1 n α x π, ← Finset.mul_sum]
    simp_rw [hSign, tsum_mul_left]
    ring
  · intro n α x h
    simp only [sourceRGRawNormalize, sourceRGRawMarkedContraction,
      fun z => (hSelf z).2 n α x h, fun r d i => (hBranch r d i).2 n α x h,
      Finset.sum_const_zero, mul_zero, tsum_zero, add_zero]

/-- The projected remainder operators give the contracted representative
on the physical ordinary input. Adapted ordinary replacement holds at
the receiving shell after restoring the incoming contact. -/
theorem HmsosSampledOneSourceShellOperators.physicalRemainder_of_centeredPairing
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M C : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow} {j : ℕ}
    (A : HmsosSampledOneSourceShellOperators D O κ ρ C j)
    (hCausal : O.FlowIsCausal) (hNorm : O.HasCausalNormalization K)
    (hNormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hDegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hSmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (J : JetKernel D.shell.p) (U W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
    (hP : ∀ (κ' ρ' s' : ℝ) (Y : SourceRGRawKernel) (x : SourceRGRawSourceSpace),
      (∀ i, x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
        Y (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, P x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
        sourceRGRawExteriorProject Y (2 * i.1 + 2) i.2.1 i.2.2) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let contracted (Y : JetKernel D.shell.p) :=
      sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g Y.value U)
    s ≤ 1 → ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (sourceRGActionSetoid D j).r J V →
    J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    SourceRGRawExteriorField U → SourceRGRawExteriorField W →
    (∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, W n α x = 0) →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    HmsosSampledSourceCenteredPairingAt D j U W →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    ∃ R : SourceRGRawKernel,
      HmsosSampledSourceCenteredPairingAt D (j + 1) (contracted J) R ∧
      (∀ i, P (A.selfRemainder v + A.branchRemainder (sourceRGRawBilinearReadout U, v)) i =
        (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
          R (2 * i.1 + 2) i.2.1 i.2.2) ∧
      SourceRGRawExteriorField R ∧
      ∀ n, (∀ l, n ≠ 2 * l + 2) → ∀ α x, R n α x = 0 := by
  intro s ζ g V contracted hs hCut hReserve hBranch hAction hJ hJsmall hV hVbound
    hUext hWext hWdeg hU hPair hv
  have hV0 : (V.recenterSource 0).value = V.value := by
    funext n α x
    simp only [JetKernel.recenterSource, add_zero]
  have hB : sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g
      (V.recenterSource 0).value U) = contracted V := by
    rw [hV0]
  have hBext : SourceRGRawExteriorField (contracted V) :=
    normalizedMarkedContraction_exterior g ζ V hUext
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hVsmall := (mul_le_mul_of_nonneg_left hVbound
    (div_nonneg G.line_pos.le G.gram_pos.le)).trans hSmall
  have hBrow := sourceRGRawNormalizedMarkedContraction_rows_summable_of_discMass
    G hκ hρ ζ hReserve hBranch V hV hVsmall U hU
  have hUrow := sourceRGRawRows_summable_of_discMass hκ.le hρ G.scale_pos U hU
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
  obtain ⟨R, hR, hCoord, hExt, hDeg⟩ :=
    hmsosSampledOneSourcePhysicalRemainderProjection_of_centeredPairing
      O hCausal hNorm hNormSmall j hκ hρ hDegree hSmall hM hCut H 0 U W v hUext hWext
      hWdeg hUrow P hP hPair hs hV hVbound hReserve hU hv (hB.symm ▸ hBext)
      (hB.symm ▸ hBrow) A.selfRemainder A.branchRemainder A.contact A.column
      A.self_rem_sum A.branch_contact A.branch_nonmarginal A.branch_quadratic A.branch_rem_sum
  have hOrd := sourceRGRawMarkedContraction_centeredPairing_of_ordinaryAction_and_reserves
    D _ j hκ hρ hs H ζ hReserve hBranch hAction hJ hV hJsmall hVsmall U hU
  dsimp only at hR hCoord
  rw [hB] at hR
  simp only [neg_zero, hPhase, hLocalPhase] at hCoord
  exact ⟨R, hOrd.trans hR, hCoord, hExt, hDeg⟩

end TiltedIsing.Impl.RG
