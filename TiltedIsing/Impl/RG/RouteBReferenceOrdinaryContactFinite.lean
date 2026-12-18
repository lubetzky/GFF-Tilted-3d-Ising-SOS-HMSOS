-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryContacts
import TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.RG.RouteBReferenceBulkReceivingFinite
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonalZero
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Trim
import TiltedIsing.Impl.RG.JetKernelTruncation

/-! # Finiteness on the ordinary receiving prefix -/

public section

open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

private theorem ordinaryContact_undoNormalize_finiteAt {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {κ ρ s : ℝ} {ζ : ℂ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (hζ : ‖ζ‖ ≤ 2) (hK : K.FiniteAt κ ρ s) :
    (K.normalize ζ⁻¹).FiniteAt κ (ρ/2) s := by
  apply lt_of_le_of_lt _ hK
  rw [JetKernel.normAt_eq_coefficientMass, JetKernel.normAt_eq_coefficientMass]
  apply ENNReal.tsum_le_tsum
  intro i
  let n := i.1 + 2
  let W := s ^ ((i.1 + 2 : ℝ) / 2 - 2)
  let M := s ^ jetWordOrder i.2.1 * jetPositionWeight κ s i.2.2.val
  have hW : 0 ≤ W := Real.rpow_nonneg hs _
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le
  have hFactor : (ρ/2)^n * ‖ζ‖^(n/2) ≤ ρ^n := by
    have hpow : ‖ζ‖^(n/2) ≤ (2 : ℝ)^n :=
      (pow_le_pow_left₀ (norm_nonneg ζ) hζ _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n 2))
    calc
      _ ≤ (ρ/2)^n * 2^n := mul_le_mul_of_nonneg_left hpow (pow_nonneg (by positivity) _)
      _ = ρ^n := by rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
  simp only [JetKernel.coefficientNormMass, JetKernel.normalize, inv_inv, norm_mul, norm_pow]
  change ENNReal.ofReal ((ρ/2)^n * W) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (‖ζ‖^(n/2) * ‖K.value n i.2.1 i.2.2.val‖ * M) ≤
    ENNReal.ofReal (ρ^n * W) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (‖K.value n i.2.1 i.2.2.val‖ * M)
  rw [mul_right_comm, mul_right_comm (ENNReal.ofReal (ρ^n * W)),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by positivity) _) hW),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ _) hW)]
  refine mul_le_mul_left ?_ _
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((ρ/2)^n * ‖ζ‖^(n/2)) * (W * (‖K.value n i.2.1 i.2.2.val‖ * M)) := by ring
    _ ≤ ρ^n * (W * (‖K.value n i.2.1 i.2.2.val‖ * M)) :=
      mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ = _ := by ring

private theorem ordinaryContact_trim_finiteAt_of_normalized [JetSamplingKernel]
    (D : InfraredShellData) (B K : JetKernel D.p) (j : ℕ) {κ ρ s : ℝ} {ζ : ℂ}
    (hBK : B = K)
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hζ : ζ ≠ 0) (hζb : ‖ζ‖ ≤ 2)
    (hK : K.FiniteAt κ ρ s) (hTrim : ((K.normalize ζ).trim D j).FiniteAt κ ρ s) :
    B.FiniteAt κ (ρ/2) s ∧ (B.trim D j).FiniteAt κ (ρ/2) s := by
  subst B
  have hOne : K.normalize (1 : ℂ)⁻¹ = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hUndo : (((K.normalize ζ).trim D j).normalize ζ⁻¹) = K.trim D j := by
    rw [physicalT2_trim_normalize]
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.normalize, inv_inv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ,
      one_pow, one_mul]
  exact ⟨hOne ▸ ordinaryContact_undoNormalize_finiteAt K hρ hs
      (show ‖(1 : ℂ)‖ ≤ 2 by norm_num) hK,
    hUndo ▸ ordinaryContact_undoNormalize_finiteAt _ hρ hs hζb hTrim⟩

private theorem ordinaryContact_rawIntegration_eq_of_ratio
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) hfin :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let ν : OrdinaryEndpoint := fun f a =>
      if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
        routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    ∀ j,
      (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
        ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val)
          (Q.ordinaryPrefix j)) =
        (sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)).integration j
          (bulk D (fun _ => ν) g j) := by
  intro D Z Q ν hRatio j
  apply JetKernel.ext_value
  exact (Q.orderedField_nil_eq_ordinaryIntegration j).symm.trans
    (packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio A band g c F hfin hRatio j).2

private theorem ordinaryContact_finiteAt_of_bulkBounds
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) hfin (ν' : ℂ → OrdinaryEndpoint)
    (C : JetFlowConstants) (hGram : 50 * Real.sqrt C.cΓ ≤ C.ρ) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let ν : OrdinaryEndpoint := fun f a =>
      if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
        routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    ν = ν' g →
    (∀ j,
      let σ := infraredScale D.shell j
      let J := bulk D ν' g j
      ‖nativeStepRatio D g j‖ ≤ 1/201 ∧
      nativeDivisor D g j ≠ 0 ∧ ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
      SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D (nativeStepRatio D g) true j) ∧
      J.FiniteAt C.κ C.ρ σ ∧ (C.c₁/C.cΓ) * (J.normAt C.κ C.ρ σ).toReal ≤ 1/2) →
    ∀ j,
      letI : JetSamplingKernel := jetF54SamplingKernel D
      let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
        ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val)
          (Q.ordinaryPrefix j))
      let R := infraredScale D.shell (j+1)
      B.FiniteAt C.κ (C.ρ/2) R ∧ (B.trim D.shell (j+1)).FiniteAt C.κ (C.ρ/2) R := by
  intro D Z Q ν hν hAt j B R
  let : JetSamplingKernel := jetF54SamplingKernel D
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_,hSharp⟩ := compactDiagonal_gramReserves hρ hGram
  have hz k : ‖nativeStepRatio D g k‖ ≤ 1/201 := (hAt k).1
  have hRatio (k : ℕ) : 1 + routeBReferenceIncoming D g k ≠ 0 := by
    cases k with
    | zero => simp [routeBReferenceIncoming]
    | succ k => exact (hAt (k+1)).2.1
  let G := sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)
  let K := G.integration j (bulk D ν' g j)
  have hRaw : B = G.integration j (bulk D (fun _ => ν) g j) :=
    ordinaryContact_rawIntegration_eq_of_ratio A band g c F hfin hRatio j
  have hBK : B = K := hRaw.trans (congrArg
    (fun endpoint : OrdinaryEndpoint => G.integration j (bulk D (fun _ => endpoint) g j)) hν)
  let ζ := nativeDivisor D g (j+1)
  have hζ : ζ ≠ 0 := (hAt (j+1)).2.1
  have hζb : ‖ζ‖ ≤ 2 := by
    change ‖nativeDivisor D g (j+1)‖ ≤ 2
    rw [nativeDivisor_eq_one_add_stepRatio]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [hz (j+1)])
  have hFin : K.FiniteAt C.κ C.ρ R ∧
      ((K.normalize ζ).trim D.shell (j+1)).FiniteAt C.κ C.ρ R := by
    have h := routeB_bulk_integration_finiteAt_succ_of_bounds D ν' g j C.κ C.ρ C.c₁ C.cΓ
      C.κ_pos hρ C.c₁_pos C.cΓ_pos ((hz (j+1)).trans (by norm_num)) hSharp
      (hAt j).2.2.2.1.1.2.some (hAt j).2.2.2.2.1 (hAt (j+1)).2.2.2.2.1
      ((hAt j).2.2.2.2.2.trans (by norm_num))
    exact ⟨h.1,h.2.2⟩
  have hR : 0 ≤ R := div_nonneg D.shell.dStar.property.le (by positivity)
  exact ordinaryContact_trim_finiteAt_of_normalized D.shell B K (j+1) hBK
    hρ.le hR hζ hζb hFin.1 hFin.2

/-- At the selected native history, both ordinary receiving kernels
are finite at the outgoing scale, including the trim before field division. -/
theorem packet9RouteB_selectedOrdinaryContactFinite_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ δ κ ρ : ℝ, 0 < δ ∧ 0 < κ ∧ 0 < ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (band : ℝ) (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ),
        F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        ∀ j : ℕ,
          letI : JetSamplingKernel := jetF54SamplingKernel D
          let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
            ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val)
              (Q.ordinaryPrefix j))
          let R := infraredScale D.shell (j+1)
          B.FiniteAt κ ρ R ∧ (B.trim D.shell (j+1)).FiniteAt κ ρ R := by
  obtain ⟨S,hS,H⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  refine ⟨S,hS,?_⟩
  intro W b s P hs
  obtain ⟨r,M,hr,hM,hLinear⟩ := H P hs
  obtain ⟨C,δ,hδ,_,hGram,hBounds⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P one_pos hr hM.le hLinear
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  refine ⟨δ,C.κ,C.ρ/2,hδ,C.κ_pos,half_pos hρ,?_⟩
  intro i g hg A D band F hfin c hPin Z Q
  have hg' : ‖(g : ℂ)‖ < δ := by simpa only [Complex.norm_real] using hg
  exact ordinaryContact_finiteAt_of_bulkBounds A band g c F hfin (selectedOrdinaryUVEndpoint P i)
    C hGram (packet9RouteBReferenceSeed_ordinaryEndpoint_eq_selected_of_pinnedViaUV P i g F _ hPin)
    (hBounds i (g : ℂ) hg')

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
