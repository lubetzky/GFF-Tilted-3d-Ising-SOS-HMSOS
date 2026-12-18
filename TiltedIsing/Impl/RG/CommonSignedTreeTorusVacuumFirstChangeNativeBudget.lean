-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalBounds
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
import TiltedIsing.Impl.RG.CoefficientRgSmallOuterComplexShellJets
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerUniformShell
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
import all TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterComplexShell
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartEndpoint
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Common primitive budgets for the first native bulk pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter
open scoped ContDiff ENNReal Topology

/-- The fixed outer-to-native covariance correction has common
pointwise, line and Gram bounds at the outer scale on any chart family
with the numerical inverse and Gevrey caps. -/
theorem physicalVacuumFirstChange_outerPairingBudgets_of_rescaledJets
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData)
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hs : ∀ i, infraredScale (O i).shell 0 ≤ 1)
    (hJets : ∀ i w, ShellRescaledGevreyJets (movingNativeCorrectionSymbol (O i) w)
      (infraredScale (O i).shell 0) A B) :
    ∃ κ Ci Cg Cp : ℝ, 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧
      ∀ i, let s := infraredScale (O i).shell 0
      let g := sourceRGShellPairing (O i) (movingNativeCorrectionSymbol (O i))
      Nonempty (JetKernelTreeShellControl g κ s Ci Cg) ∧
      (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
        Cp * s^(1 + (a.1.2.order + b.1.2.order))) := by
  obtain ⟨κ,Ci,Cg,Cp,hκ,hCi,hCg,hCp,hPair⟩ :=
    sourceRGShellPairing_mergerBounds_of_rescaledJets I A B hI hA hB
  refine ⟨κ,Ci,Cg,Cp,hκ,hCi,hCg,hCp,?_⟩
  intro i
  obtain ⟨hBounds,hpoint⟩ := hPair (O i) 0 (movingNativeCorrectionSymbol (O i))
    (hinv i) (hs i) (fun w => (movingNativeCorrection_regular (O i) w).1)
    (fun w => (movingNativeCorrection_regular (O i) w).2) (hJets i)
  exact ⟨hBounds.1.2,hpoint⟩

/-- A common positive outer scale gives a common temperature threshold
for smallness of the compensated ordinary endpoint. The cold bound
comes from the zero-source slice of the actual marked kernel. The
moving chart parameter consumes the other half of the numerical
ordinary budget. -/
theorem physicalVacuumFirstChange_outerNormCap_of_markedNorm
    (ε : ConditionalRGDegreeParameter) (κ c : {x : ℝ // 0 < x})
    (s b η ρ x₀ B q : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hb : 0 ≤ b) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹) (hc : 4 / ε.val ≤ c.val)
    (hx : 0 < x₀) (hB : 0 ≤ B) (hq : 0 < q)
    (hcap : (6*ρ^2+ρ^4)*(b*s) ≤ x₀/2) :
    ∀ᶠ β : ℝ in atTop, ∀ [LinearOrder FieldOccurrence]
      {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {hβ : β ∈ D.betaRange}
      {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ Lozenge.HexCoord)
      {C : FirstStepFamilyConstants} (K : FirstStepFamilyData (DressedSourceParameter s b) C)
      (z : DressedSourceParameter s b) (O : AdaptedInfraredCutoffData)
      (a : {x : ℝ // 0 < x}) (hscale : O.shell.dStar.val = s)
      (hspatial : 2*κ.val*Real.sqrt s + η ≤ a.val),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L T sites z) a c 0 ≤
        ENNReal.ofReal (B * Real.exp (-q * Real.rpow β (2/5))) →
      ∃ (hp : ∀ i j, i ≠ j →
          2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p i) (O.shell.p j))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≠ ⊤),
        let W := movingFirstStepPhysicalInteraction Q L T K z sites a c (movingNativeScale O.shell.dStar)
          O.shell.p hp hK
        (coefficientRgCompensatedInitialInteraction W.toJetKernel s z.val).normAt κ.val ρ s ≤
          ENNReal.ofReal x₀ := by
  let A := 16 * (1 + 4/η^2 + 24/η^4) * (s^2)⁻¹
  have hlim : Tendsto (fun β : ℝ => B * Real.exp (-q * Real.rpow β (2/5))) atTop (𝓝 0) := by
    change Tendsto (fun β : ℝ => B * Real.exp (-q * β ^ (2/5 : ℝ))) atTop (𝓝 0)
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hq)).const_mul B
    simpa only [Function.comp_def, mul_zero, neg_mul] using h
  have hlim' : Tendsto (fun β : ℝ => A * (B * Real.exp (-q * Real.rpow β (2/5)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul A
  filter_upwards [hlim'.eventually (gt_mem_nhds (half_pos hx))] with β hβ'
  intro inst Ξ instΞ D hβ ξ hξ Q L T sites C K z O a hscale hspatial hMarked
  obtain ⟨hp,hK,_,_,_,_⟩ := movingNativeEndpoint_of_markedNorm Q L T sites K z O
    (hscale.symm ▸ hs₁) a c ε hc _ hMarked
  have hraw : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≤
      ENNReal.ofReal (B * Real.exp (-q * Real.rpow β (2/5))) := by
    rwa [firstBulkSourceMarkedNorm_zero, show (fun S => movingFirstStepBulkKernel Q K L T sites z S 0) =
      movingFirstStepSignedKernel Q K L T 1 sites z from
      funext (movingFirstStepBulkKernel_zero_index Q K L T sites z)] at hMarked
  have hnorm : ‖z.val‖ ≤ b*s := by
    apply le_trans _ z.property
    have hsum : 0 ≤ ‖z.val.1‖^2 + ‖z.val.2.1‖^2 + ‖z.val.2.2‖^2 := by positivity
    unfold physicalChartParameterNorm
    simp only [Prod.norm_def,max_le_iff]
    exact ⟨(Real.le_sqrt (norm_nonneg _) hsum).mpr (by linarith [sq_nonneg ‖z.val.2.1‖,sq_nonneg ‖z.val.2.2‖]),
      (Real.le_sqrt (norm_nonneg _) hsum).mpr (by linarith [sq_nonneg ‖z.val.1‖,sq_nonneg ‖z.val.2.2‖]),
      (Real.le_sqrt (norm_nonneg _) hsum).mpr (by linarith [sq_nonneg ‖z.val.1‖,sq_nonneg ‖z.val.2.1‖])⟩
  have h := physicalNativeUVOuterInput_norm_le_of_anchored Q L T sites K z O a c hp hK ε κ η ρ
    (B * Real.exp (-q * Real.rpow β (2/5))) (b*s) (hscale.symm ▸ hs₁) hη
    (by rwa [hscale]) hc hρ hρε (by positivity) hnorm hraw
  rw [hscale] at h
  refine ⟨hp,hK,h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hβreal : A * (B * Real.exp (-q * Real.rpow β (2/5))) < x₀/2 := hβ'
  dsimp only [A] at hβreal
  linarith

/-- The first generated bulk pairing inherits common line, Gram and
pointwise bounds directly from the rescaled Gevrey jets of the actual
native multiplier. The common pointwise constant is independent of
the lower scale bound. The first generated scalar history is zero,
regardless of the prescribed local vector. -/
theorem physicalVacuumFirstChange_nativePairingBudgets_of_supportBound
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ cap κ Ci Cg Cp lam : ℝ,
      0 < cap ∧ 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧ 0 < lam ∧
      max (Cp/Cg) (Ci/Cg) ≤ lam ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ bound → F.s₀.val ≤ cap →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          ∀ (V : JetKernel O.shell.p) (v : ℕ → JetFlowLocalVector),
            let D := physicalKernelChart (movingNativeChart O) false
            let s := infraredScale D.shell 0
            let g := D.pair (D.generated V v 0).1
            Nonempty (JetKernelTreeShellControl g κ s Ci Cg) ∧
            (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
              Cp * s^(1 + (a.1.2.order + b.1.2.order))) := by
  obtain ⟨I,J,S,_,_,E,Q,hI,hJ,hS,_,_,hE,hQ,hPhysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound bound hbound
  let Index := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ bound ∧ x.2.1.s₀.val ≤ S ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let D (i : Index) := physicalNativeShellChart (movingNativeChart i.val.2.2.2)
  have hChart (i : Index) := hPhysical i.val.1 i.val.2.1 i.property.1 i.property.2.1
    i.property.2.2.1 i.val.2.2.1 i.val.2.2.2 i.property.2.2.2
  have hScale (i : Index) : (D i).shell.dStar.val = i.val.2.2.2.shell.dStar.val/2 := rfl
  have hDeriv (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n+2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2 := by
    refine ((hChart i).2.2.1 n q).trans ?_
    rw [hScale]
    have hs := i.val.2.2.2.shell.dStar.property
    gcongr
    linarith
  obtain ⟨Er,Qr,hEr,hQr,hRem⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (D i).shell) hE hQ (by positivity : 0 ≤ 2*max I 1) hDeriv
  obtain ⟨α,t,A,B,hα,_,ht,hA,hB,hJets⟩ := coefficientRgSmallOuterComplexShell_uniformJets
    D TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
    hJ hI hEr hQr (fun i => (hChart i).2.1) (fun i => (hChart i).1) hRem
  obtain ⟨κ,Ci,Cg,Cp,hκ,hCi,hCg,hCp,hPair⟩ :=
    sourceRGShellPairing_mergerBounds_of_rescaledJets I A B hI hA hB
  let cap := min S (min t 1)
  have hcap : 0 < cap := lt_min hS (lt_min ht one_pos)
  let lam := max (Cp/Cg) (Ci/Cg)
  refine ⟨cap,κ,Ci,Cg,Cp,lam,hcap,hκ,hCi,hCg,hCp,?_,le_rfl,?_⟩
  · exact (div_pos hCi hCg).trans_le (le_max_right _ _)
  intro w F hw hF hcapF z O hO V v D₀ s g
  let i : Index := ⟨⟨w,F,z,O⟩,hw,hF,hcapF.trans (min_le_left _ _),hO⟩
  let hist := (D₀.generated V v 0).1
  let g₀ := criticalComplexShells (D i) (physicalShellRatio hist) false 0
  have hs : 0 < s := by change 0 < infraredScale (D i).shell 0; exact div_pos (D i).shell.dStar.property (by positivity)
  have hsf : s = F.s₀.val/2 := by
    change infraredScale (D i).shell 0 = _
    simp only [infraredScale,pow_zero,div_one]
    rw [hScale i]
    exact congrArg (fun z : {x : ℝ // 0 < x} => z.val/2) hO.1
  have hst : s ≤ min t 1 := by
    rw [hsf]
    exact (show F.s₀.val/2 ≤ F.s₀.val by linarith [F.s₀.property]).trans
      (hcapF.trans (min_le_right _ _))
  have hscalar : physicalShellRatio hist 0 = 0 := physicalShellRatio_at_last _
  have hμ : ‖(s : ℂ) / criticalComplexCumulativeNormalization (physicalShellRatio hist) (0-1)‖ ≤ t := by
    simp only [Nat.zero_sub,criticalComplexCumulativeNormalization,
      div_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact hst.trans (min_le_left _ _)
  have hjet (w : Fin 2) : ContDiff ℝ ∞ (shellRescaledMultiplier (g₀ w) s) ∧
      ShellRescaledGevreyJets (g₀ w) s A B := by
    unfold ShellRescaledGevreyJets
    have hh := (hJets i 0 w (physicalShellRatio hist 0) _
      (by rw [hscalar,norm_zero]; exact hα.le) hμ).1
    have hfull := coefficientRgComplexShells_rescaled (D i) (physicalShellRatio hist) false 0 w
    dsimp only [Bool.false_eq_true,ite_false] at hfull
    change shellRescaledMultiplier (g₀ w) s = _ at hfull
    rw [hfull]
    exact hh
  have hsupp (w : Fin 2) : Function.support (g₀ w) ⊆ adaptedInfraredMomentumAnnulus (D i) 0 :=
    jetWickAdaptedRunningMultiplier_support (D i) 0 w _ _ _ false
  obtain ⟨hBounds,hpoint⟩ := hPair (D i) 0 g₀ (hChart i).1
    (hst.trans (min_le_right _ _)) (fun w => contDiff_of_shellRescaledMultiplier hs (hjet w).1)
    hsupp (fun w => (hjet w).2)
  exact ⟨hBounds.1.2,hpoint⟩

/-- On the compact-support class used by the moving chart selector,
the absorbed outer correction and first native pairing have common
pointwise, integrated and Gram constants. They spend one common
positive spatial exponent. -/
theorem physicalVacuumFirstChange_pairingBudgets_of_supportBound
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ cap κ Ci Cg Co Cn Gn Cp : ℝ,
      0 < cap ∧ 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Co ∧ 0 < Cn ∧ 0 < Gn ∧ 0 < Cp ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ bound → F.s₀.val ≤ cap →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          let s := infraredScale O.shell 0
          let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
          (Nonempty (JetKernelTreeShellControl gc κ s Ci Cg) ∧
            (∀ a b : JetLeg × Pt, ‖gc.value a b‖ * jetKernelOneStepLineWeight κ s (a.2-b.2) ≤
              Co * s^(1 + (a.1.2.order + b.1.2.order)))) ∧
          ∀ (V : JetKernel O.shell.p) (v : ℕ → JetFlowLocalVector),
            let D := physicalKernelChart (movingNativeChart O) false
            let sn := infraredScale D.shell 0
            let g := D.pair (D.generated V v 0).1
            Nonempty (JetKernelTreeShellControl g κ sn Cn Gn) ∧
            (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ sn (a.2-b.2) ≤
              Cp * sn^(1 + (a.1.2.order + b.1.2.order))) := by
  obtain ⟨I,J,S,A,B,E,Q,hI,_,hS,hA,hB,_,_,hPhysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound bound hbound
  let cap₀ := min S 1
  let Index := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ bound ∧ x.2.1.s₀.val ≤ cap₀ ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : Index) := i.val.2.2.2
  have hChart (i : Index) := hPhysical i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (i.property.2.2.1.trans (min_le_left _ _)) i.val.2.2.1 (O i) i.property.2.2.2
  have hscale (i : Index) : infraredScale (O i).shell 0 ≤ 1 := by
    simp only [infraredScale,pow_zero,div_one]
    rw [i.property.2.2.2.1]
    exact i.property.2.2.1.trans (min_le_right _ _)
  obtain ⟨κ₀,Ci,Cg,Co,hκ₀,hCi,hCg,hCo,hOuter⟩ :=
    physicalVacuumFirstChange_outerPairingBudgets_of_rescaledJets O I A B hI hA hB
      (fun i => (hChart i).1) hscale (fun i => (hChart i).2.2.2)
  obtain ⟨cap₁,κ₁,Cn,Gn,Cp,lam,hcap₁,hκ₁,hCn,hGn,hCp,_,_,hNative⟩ :=
    physicalVacuumFirstChange_nativePairingBudgets_of_supportBound bound hbound
  let κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  refine ⟨min cap₀ cap₁,κ,Ci,Cg,Co,Cn,Gn,Cp,lt_min (lt_min hS one_pos) hcap₁,
    hκ,hCi,hCg,hCo,hCn,hGn,hCp,?_⟩
  intro w F hw hF hcap z O' hO s gc
  let i : Index := ⟨⟨w,F,z,O'⟩,hw,hF,hcap.trans (min_le_left _ _),hO⟩
  have hweight {κ' : ℝ} (hle : κ ≤ κ') (s : ℝ) (x : Pt) :
      jetKernelOneStepLineWeight κ s x ≤ jetKernelOneStepLineWeight κ' s x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  obtain ⟨⟨control₀⟩,hPoint₀⟩ := hOuter i
  refine ⟨⟨⟨control₀.shrinkSpatialExponent hκ.le (min_le_left _ _)⟩,
    fun a b => (mul_le_mul_of_nonneg_left (hweight (min_le_left _ _) s (a.2-b.2))
      (norm_nonneg _)).trans (hPoint₀ a b)⟩,?_⟩
  intro V v D sn g
  obtain ⟨⟨control₁⟩,hPoint₁⟩ := hNative w F hw hF (hcap.trans (min_le_right _ _)) z O' hO V v
  exact ⟨⟨control₁.shrinkSpatialExponent hκ.le (min_le_right _ _)⟩,
    fun a b => (mul_le_mul_of_nonneg_left (hweight (min_le_right _ _) sn (a.2-b.2))
      (norm_nonneg _)).trans (hPoint₁ a b)⟩

end TiltedIsing.Impl.RG.Packet3

