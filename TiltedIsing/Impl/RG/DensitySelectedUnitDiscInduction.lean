-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedUnitDiscStep
import TiltedIsing.Impl.RG.DensityIncomingSelfMass
import TiltedIsing.Impl.RG.DensityIncomingBranchMass
import TiltedIsing.Impl.RG.DensityPhysicalUnitContact
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalRemainderProjection

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The signed contraction and the normalized carry both have finite
incoming bilinear mass on the marked origin. This is the mass used
by the trim before progressing to the receiving scale. -/
theorem sourceBilinearMass_of_incomingContraction
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖))
    (e : CoefficientRgEdge) (he : anchor e = 0) (birth : Prop) [Decidable birth] :
    let C := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V.value U)
    let Z := if birth then C else sourceRGRawAdd (sourceRGRawNormalize ζ U) C
    sourceBilinearMass κ s (bilinear e Z) < ⊤ := by
  intro C Z
  let X := (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)
  let w (u : X) := jetPositionWeight κ s (Fin.cons 0 u.2) * s ^ jetWordOrder u.1
  have hw (u : X) : 0 ≤ w u := by dsimp [w, jetPositionWeight]; positivity [G.scale_pos]
  have hUnary := sourceRGRawNormalizedSelf_incomingBilinearMass_of_discMass G hρ ζ hSelf U hU
  have hBranching := sourceRGRawNormalizedBranching_incomingBilinearMass_of_discMass
    G hρ ζ hBranch V hV hSmall U hU
  have hC : Summable fun u : X => w u * ‖C 2 u.1 u.2‖ := by
    refine (hUnary.add hBranching).of_nonneg_of_le (fun u => mul_nonneg (hw u) (norm_nonneg _)) ?_
    intro u
    change w u * ‖C 2 u.1 u.2‖ ≤ w u * ‖sourceRGRawNormalizedSelf g ζ U 2 u.1 u.2‖ +
      w u * ‖sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U) 2 u.1 u.2‖
    simp only [C, sourceRGRawNormalizedMarkedContraction_split, sourceRGRawAdd]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw u)
  let b := ((ρ * Real.sqrt s) ^ 2 / (Nat.factorial 2 : ℝ)) * (s ^ 2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity [G.scale_pos]
  have hMarked : Summable fun u : X => w u * ‖U 2 u.1 u.2‖ := by
    apply (summable_mul_left_iff hb.ne').mp
    refine (hU.comp_injective (i := fun u : X => (⟨2, u⟩ : HmsosSampledSourceCoefficient))
      (fun _ _ hu => (Sigma.mk.inj hu).2.eq)).congr ?_
    intro u
    simp only [Function.comp_apply, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, b, w]
    ring
  have hCarry : Summable fun u : X => w u * ‖sourceRGRawNormalize ζ U 2 u.1 u.2‖ := by
    refine (hMarked.mul_left ‖ζ⁻¹‖).congr ?_
    intro u
    simp only [sourceRGRawNormalize, norm_mul, norm_pow,
      show 2 / 2 = (1 : ℕ) by decide, pow_one]
    ring
  have hZ : Summable fun u : X => w u * ‖Z 2 u.1 u.2‖ := by
    by_cases h : birth
    · simpa only [Z, ite_eq_left h] using hC
    · simp only [Z, ite_eq_right h]
      refine (hCarry.add hC).of_nonneg_of_le (fun u => mul_nonneg (hw u) (norm_nonneg _)) ?_
      intro u
      change w u * ‖sourceRGRawNormalize ζ U 2 u.1 u.2 + C 2 u.1 u.2‖ ≤
        w u * ‖sourceRGRawNormalize ζ U 2 u.1 u.2‖ + w u * ‖C 2 u.1 u.2‖
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw u)
  let E : X ≃ ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → ℤ × ℤ) :=
    Equiv.prodCongr (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Fin 4)
      (fun _ => JetMultiIndex)) (Equiv.refl _)
  have hEq : sourceBilinearMass κ s (bilinear e Z) =
      ∑' u : X, ENNReal.ofReal (w u * ‖Z 2 u.1 u.2‖) := by
    unfold sourceBilinearMass
    rw [← E.tsum_eq]
    apply tsum_congr
    intro u
    have hAnchor : (sourceBilinearAnchor u.2).val = Fin.cons 0 u.2 := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change ENNReal.ofReal (s ^ jetWordOrder u.1 *
      jetPositionWeight κ s (sourceBilinearAnchor u.2).val) *
      ‖Z 2 (fun i => ((u.1 i).1, (u.1 i).2)) (fun i => u.2 i + anchor e)‖ₑ = _
    rw [hAnchor, mul_comm (s ^ jetWordOrder u.1)]
    simp only [he, add_zero, Prod.eta, ← ofReal_norm]
    change ENNReal.ofReal (w u) * ENNReal.ofReal ‖Z 2 u.1 u.2‖ = _
    rw [← ENNReal.ofReal_mul (hw u)]
  rw [hEq, ← ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (hw u) (norm_nonneg _)) hZ]
  exact ENNReal.ofReal_lt_top

set_option backward.isDefEq.respectTransparency false in
/-- The physical chart propagates sampled unit disc mass at a
spatial cap chosen before the prefix and the birth index. -/
theorem Item5PrimitivePrefix.unitDiscMass_of_preparedBounds :
    ∃ cap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData)
      (B : Item5PrimitivePrefix (physicalKernelChart A false)),
    let D := physicalNativeShellChart A
    (B.history 0).2 = 0 →
    ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ →
    50 * Real.sqrt cΓ ≤ ρ →
    ∀ (J : ℕ → JetKernel D.shell.p),
    (∀ j,
      let s := infraredScale D.shell j
      Nonempty (JetKernelTreeShellControl (B.paired j) κ s c₁ cΓ) ∧
      B.sourcePrepared j [] = (J j).value ∧ (B.history (j + 1)).2 = B.outgoing j ∧
      ‖(1 + B.outgoing j)⁻¹‖ ≤ 17 / 16 ∧
      (J j).FiniteAt κ ρ s ∧ (c₁ / cΓ) * ((J j).normAt κ ρ s).toReal ≤ 1 / 2) →
    ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {k j : ℕ}, k ≤ j →
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      SourceRGRawExteriorField U ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 z * ‖U z.1 z.2.1 z.2.2‖ := by
  obtain ⟨cap, hcap, hStep⟩ := Item5PrimitivePrefix.unitDiscMass_succ_of_bilinearMass_uniform
  refine ⟨cap, hcap, ?_⟩
  intro A B D hz κ ρ c₁ cΓ hκ hκcap hρ hGram J hBounds e he a b k j hkj
  have hGram' : Real.sqrt cΓ / ρ ≤ 1 / 50 :=
    (div_le_iff₀ hρ).2 (by linarith)
  induction j, hkj using Nat.le_induction with
  | base =>
    rw [B.withUnitSource_sourcePrepared_birth hz k e a b]
    exact ⟨sourceLocal_exteriorField e _,
      sourceLocal_discMass_summable e _ κ ρ (infraredScale D.shell k)⟩
  | succ j hkj ih =>
    obtain ⟨⟨G⟩, hOrd, hHist, hζ, hFinite, hSmall⟩ := hBounds j
    have hSqrt : Real.sqrt (‖(1 + B.outgoing j)⁻¹‖ / 2) ≤ 3 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hζ]⟩
    have hSelf : Real.sqrt (‖(1 + B.outgoing j)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 := by
      linarith only [hSqrt, hGram']
    have hBranch : Real.sqrt (‖(1 + B.outgoing j)⁻¹‖ / 2) +
        4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
      linarith only [hSqrt, hGram']
    exact hStep A B hz hκ hκcap hρ hkj e he a b (J j) G hOrd hHist hSelf hBranch
      (hζ.trans (by norm_num)) hFinite hSmall ih.1 ih.2
      (sourceBilinearMass_of_incomingContraction G hρ (1 + B.outgoing j)
        hSelf hBranch (J j) hFinite hSmall _ ih.2 e he (k = j))

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}

set_option backward.isDefEq.respectTransparency false in
/-- The unit step on the matched physical prefix propagates the full
disc mass, including the incoming bilinear slice needed. -/
theorem p8YPhysical_unitDiscMass_succ_of_shellBounds_uniform :
    ∃ κ₀ > (0 : ℝ),
    ∀ {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched),
    let A := movingNativeChart T.outer
    let D := T.native
    let B := (packet8NativeRunYPhysical T).toPrimitive
    ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      ∀ {j k : ℕ}, k ≤ j → ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2),
      let s := infraredScale D.shell j
      let ζ := T.prescription.normalization j
      let J := PhysicalT2BulkHistory.input A T.compensated j
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      SourceRGShellBounds D j κ c₁ cΓ (T.shells j) →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ‖ζ⁻¹‖ ≤ 2 →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      SourceRGRawExteriorField U →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      SourceRGRawExteriorField ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e]) ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
          ‖(B.withUnitSource k e a b).sourcePrepared (j + 1) [e] z.1 z.2.1 z.2.2‖ := by
  classical
  obtain ⟨κ₀, hκ₀, hStep⟩ := p8YPhysical_unitDiscMass_succ_of_bilinearMass_uniform
  refine ⟨κ₀, hκ₀, ?_⟩
  intro F β x y d hb hx w T hT A D B κ ρ c₁ cΓ hκ hCap hρ j k hkj e he a b s ζ J U
    hShell hSelf hBranch hζ hJ hSmall hExt hU
  apply hStep T hT hκ hCap hρ hkj e he a b hShell hSelf hBranch hζ hJ hSmall hExt hU
  obtain ⟨G⟩ := hShell.1.2
  exact sourceBilinearMass_of_incomingContraction G hρ ζ hSelf hBranch J hJ hSmall U hU e he (k = j)

/-- The uniform disc-mass bound specialized to the matched member. -/
theorem p8YPhysical_unitDiscMass_succ_of_shellBounds
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) :
    let A := movingNativeChart T.outer
    let D := T.native
    let B := (packet8NativeRunYPhysical T).toPrimitive
    ∃ κ₀ > (0 : ℝ), ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      ∀ {j k : ℕ}, k ≤ j → ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2),
      let s := infraredScale D.shell j
      let ζ := T.prescription.normalization j
      let J := PhysicalT2BulkHistory.input A T.compensated j
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      SourceRGShellBounds D j κ c₁ cΓ (T.shells j) →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ‖ζ⁻¹‖ ≤ 2 →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      SourceRGRawExteriorField U →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      SourceRGRawExteriorField ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e]) ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
          ‖(B.withUnitSource k e a b).sourcePrepared (j + 1) [e] z.1 z.2.1 z.2.2‖ := by
  obtain ⟨cap, hcap, h⟩ := p8YPhysical_unitDiscMass_succ_of_shellBounds_uniform
  exact ⟨cap, hcap, h T hT⟩

/-- After a unit is born, all receiving shells of the same physical
prefix retain exterior symmetry and absolute disc mass. The trim
radius and the coefficient weights are fixed before the birth shell. -/
theorem p8YPhysical_unitDiscMass_of_shellBounds_uniform :
    ∃ κ₀ > (0 : ℝ),
    ∀ {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched),
    let A := movingNativeChart T.outer
    let D := T.native
    let B := (packet8NativeRunYPhysical T).toPrimitive
    ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      (∀ j,
        let s := infraredScale D.shell j
        let ζ := T.prescription.normalization j
        let J := PhysicalT2BulkHistory.input A T.compensated j
        SourceRGShellBounds D j κ c₁ cΓ (T.shells j) ∧
        Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 ∧
        Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
        ‖ζ⁻¹‖ ≤ 2 ∧ J.FiniteAt κ ρ s ∧ (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2) →
      ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
        let U := (B.withUnitSource k e a b).sourcePrepared j [e]
        SourceRGRawExteriorField U ∧
        Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 z * ‖U z.1 z.2.1 z.2.2‖ := by
  obtain ⟨κ₀, hκ₀, hStep⟩ := p8YPhysical_unitDiscMass_succ_of_shellBounds_uniform
  refine ⟨κ₀, hκ₀, ?_⟩
  intro F β x y d hb hx w T hT A D B κ ρ c₁ cΓ hκ hCap hρ hBounds e he a b j k hjk
  induction j, hjk using Nat.le_induction with
  | base =>
    rw [B.withUnitSource_sourcePrepared_birth (packet8NativeRunYPhysical_initialRatio T) k e a b]
    exact ⟨sourceLocal_exteriorField e _,
      sourceLocal_discMass_summable e _ κ ρ (infraredScale D.shell k)⟩
  | succ j hjk ih =>
    obtain ⟨hShell, hSelf, hBranch, hζ, hJ, hSmall⟩ := hBounds j
    exact hStep T hT hκ hCap hρ hjk e he a b hShell hSelf hBranch hζ hJ hSmall ih.1 ih.2

/-- The uniform disc-mass bound specialized to the matched member. -/
theorem p8YPhysical_unitDiscMass_of_shellBounds
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) :
    let A := movingNativeChart T.outer
    let D := T.native
    let B := (packet8NativeRunYPhysical T).toPrimitive
    ∃ κ₀ > (0 : ℝ), ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      (∀ j,
        let s := infraredScale D.shell j
        let ζ := T.prescription.normalization j
        let J := PhysicalT2BulkHistory.input A T.compensated j
        SourceRGShellBounds D j κ c₁ cΓ (T.shells j) ∧
        Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 ∧
        Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
        ‖ζ⁻¹‖ ≤ 2 ∧ J.FiniteAt κ ρ s ∧ (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2) →
      ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
        let U := (B.withUnitSource k e a b).sourcePrepared j [e]
        SourceRGRawExteriorField U ∧
        Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 z * ‖U z.1 z.2.1 z.2.2‖ := by
  obtain ⟨cap, hcap, h⟩ := p8YPhysical_unitDiscMass_of_shellBounds_uniform
  exact ⟨cap, hcap, h T hT⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
