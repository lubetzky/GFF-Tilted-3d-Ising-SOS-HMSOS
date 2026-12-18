-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedUniformDiscMass
public import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps

/-! # Selected initial density calibration from absolute disc masses -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance packet8DiscCalibrationFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The zero-jet bilinear row is an absolutely summable slice of the full
anchored disc mass. Its reciprocal weight is bounded by `2 * s / ρ^2`. -/
theorem sourceRGRawBilinear_absoluteMass_le_of_discMass
    (U : SourceRGRawKernel) (u v : Fin 2) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)]
    let mass (i : HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖
    Summable mass →
    Summable (fun z => ‖U 2 A z‖) ∧
      (∑' z, ‖U 2 A z‖) ≤ (2 * s / ρ^2) * ∑' i, mass i := by
  intro A mass hMass
  let index (z : Fin 2 → ℤ × ℤ) : HmsosSampledSourceCoefficient := ⟨2, A, z⟩
  have hInjective : Function.Injective index := by
    intro x y h
    change (⟨2, (A, x)⟩ : HmsosSampledSourceCoefficient) = ⟨2, (A, y)⟩ at h
    exact congrArg (fun q : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ) => q.2)
      ((Sigma.mk.inj h).2.eq)
  have hNonneg (i : HmsosSampledSourceCoefficient) : 0 ≤ mass i := by
    unfold mass hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  let c := 2 * s / ρ^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hOrder : jetWordOrder A = 0 := by
    simp [A, jetWordOrder, Fin.sum_univ_two, JetMultiIndex.order, JetMultiIndex.zero]
  have hWeight z : 1 ≤ c * hmsosSampledSourceDiscWeight κ ρ s 0 (index z) := by
    change 1 ≤ c * (((ρ * Real.sqrt s)^2 / (Nat.factorial 2 : ℝ)) *
      s ^ jetWordOrder A * sourceAnchoredAreaWeight κ s 0 z)
    rw [hOrder, pow_zero, mul_one, sourceAnchoredAreaWeight, mul_pow, Real.sq_sqrt hs.le]
    have hCancel : c * (ρ^2 * s / (Nat.factorial 2 : ℝ) * (s^2)⁻¹) = 1 := by
      norm_num [c]
      field_simp
    rw [← mul_assoc (ρ^2 * s / _) _, ← mul_assoc c, hCancel, one_mul]
    unfold jetPositionWeight
    exact Real.one_le_exp (by positivity)
  have hBound z : ‖U 2 A z‖ ≤ c * mass (index z) := by
    exact ((one_mul ‖U 2 A z‖).symm.trans_le
      (mul_le_mul_of_nonneg_right (hWeight z) (norm_nonneg _))).trans_eq (mul_assoc ..)
  have hComp : Summable (fun z => mass (index z)) := hMass.comp_injective hInjective
  have hSum := Summable.of_nonneg_of_le (fun z => norm_nonneg (U 2 A z)) hBound
    (hComp.mul_left c)
  refine ⟨hSum, (hSum.tsum_le_tsum hBound (hComp.mul_left c)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hMass hNonneg hInjective) hc

/-- The signed bare-phase error is bounded by the complete disc masses of
the singleton defect and the full singleton, and by the compensated
ordinary input on the same outer shell. -/
theorem Packet8NativeTrajectoryAt.density_zero_close_of_discMasses
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hT : P188.Corrected T a c K R)
    (hσ : 0 < σ) (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (r : Fin 3) (ω : Fin 2) {κ ρ c₁ cΓ A B I : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hBranch : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSelf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5) :
    let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y)
      (T.packetOne.K T.weight) T.parameter T.packetOne.packingSize
      (T.packetOne.packing T.weight) T.sites (hmsosSampledPlanarSourceEdge (0, r))
    let M (V : Finset FieldOccurrence) := T.bulk V (Finsupp.single (0, r) 1)
    let lift V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel V T.outer.shell.p)
    let s := infraredScale T.outer.shell 0
    let mass (V : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖V i.1 i.2.1 i.2.2‖
    Nonempty (JetKernelTreeShellControl (sourceRGShellPairing T.outer
      (movingNativeCorrectionSymbol T.outer)) κ s c₁ cΓ) →
    T.outerInput.FiniteAt κ ρ s →
    (c₁ / cΓ) * (T.outerInput.normAt κ ρ s).toReal ≤ 1/2 →
    (T.outerInput.normAt κ ρ s).toReal ≤ A * d →
    (Summable (mass (sourceRGRawSub (lift M) (lift U))) ∧
      (∑' i, mass (sourceRGRawSub (lift M) (lift U)) i) ≤ B * d) →
    (Summable (mass (lift M)) ∧ (∑' i, mass (lift M) i) ≤ I) →
    ‖T.density 0 r ω - (coefficientRgLiquidEdgeWeight w r : ℂ) *
      Complex.exp (Complex.I * (Height.heightTestAngle
        (packet8ModeMomentum (WithLp.toLp 2 ![(T.native.shell.p ω).1, (T.native.shell.p ω).2]))
        (honeycombNeighborCoord (0, 0) r) : ℂ))‖ ≤
      ((2 * s / ρ^2) * B +
        (4 / ρ^2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2 * s * B +
        s / ρ^2 * (2 * (c₁ / cΓ)) * A * I) * d := by
  intro U M lift s mass hG hFin hSmall hOrd hDefect hFull
  have hs : 0 < s := by rw [show s = T.scale.val from T.outerScale_zero_eq]; exact T.scale.property
  obtain ⟨hDefectSum, hDefectRow⟩ :=
    sourceRGRawBilinear_absoluteMass_le_of_discMass (sourceRGRawSub (lift M) (lift U)) ω ω
      hκ hρ hs hDefect.1
  obtain ⟨hOuterSum, hOuterRow⟩ :=
    T.initialOuterCorrection_absoluteMass_le_of_discMasses r ω hρ hBranch hSelf hG
      hFin hSmall hOrd hDefect.1 hDefect.2 hFull.1 hFull.2
  have hRaw : (∑' z, ‖sourceRGRawSub (lift M) (lift U) 2
      ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω, JetMultiIndex.zero)] z‖) ≤
      ((2 * s / ρ^2) * B) * d :=
    hDefectRow.trans ((mul_le_mul_of_nonneg_left hDefect.2 (by positivity)).trans_eq (by ring))
  refine (T.density_zero_close_of_initialRowMass hR hT hσ hMarked r ω
    hDefectSum hOuterSum hRaw hOuterRow).trans_eq ?_
  ring

end TiltedIsing.Impl.RG
