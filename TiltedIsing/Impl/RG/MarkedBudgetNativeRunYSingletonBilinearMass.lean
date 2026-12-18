-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYDiscAnchor
public import TiltedIsing.Impl.RG.DensityIncomingSelfMass
public import TiltedIsing.Impl.RG.DensityIncomingBranchMass
public import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import TiltedIsing.Impl.RG.DensityInitialContractions
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import Mathlib.Tactic

/-! # The incoming-weight bilinear mass for singleton restoration -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private def translatedOrdinary {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (t : Pt) : JetKernel p where
  value n α x := V.value n α (fun i => x i + t)
  antisymmetric n α x π := V.antisymmetric n α (fun i => x i + t) π
  support n α h x := V.support n α h _
  translate n α x u := by
    change V.value n α (fun i => x i + u + t) = _
    simp only [add_right_comm _ u t]
    exact V.translate n α (fun i => x i + t) u

private theorem translatedOrdinary_normAt {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (t : Pt)
    (κ ρ s : ℝ) : (translatedOrdinary V t).normAt κ ρ s = V.normAt κ ρ s := by
  have hh (n : ℕ) (α : Fin (n + 1) → JetLeg) :
      (translatedOrdinary V t).sectorNorm κ s n α = V.sectorNorm κ s n α := by
    rw [JetKernel.sectorNorm_eq_at _ _ _ _ _ 0, JetKernel.sectorNorm_eq_at V κ s n α t]
    simp only [translatedOrdinary, add_zero]
  simp only [JetKernel.normAt, JetKernel.degreeNorm, hh]

private theorem centeredSingleton_incomingBilinearRows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2) (U : Raw)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    Summable fun z : (Fin 2 → JetLeg) × (Fin 2 → Pt) =>
      jetPositionWeight κ s (Fin.cons 0 z.2) * s ^ jetWordOrder z.1 *
        ‖sourceRGRawNormalize ζ (sourceRGRawAdd U (sourceRGRawMarkedContraction g V.value U))
          2 z.1 z.2‖ := by
  let X := (Fin 2 → JetLeg) × (Fin 2 → Pt)
  let w (z : X) := jetPositionWeight κ s (Fin.cons 0 z.2) * s ^ jetWordOrder z.1
  let M := (ρ * Real.sqrt s) ^ 2 / (Nat.factorial 2 : ℝ) * (s ^ 2)⁻¹
  have hs := G.scale_pos
  have hM : 0 < M := by unfold M; positivity
  let pack (z : X) : HmsosSampledSourceCoefficient := ⟨2, z⟩
  have hp : Function.Injective pack := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hC : Summable fun z : X => w z * ‖U 2 z.1 z.2‖ := by
    apply (summable_mul_left_iff hM.ne').mp
    refine (hU.comp_injective hp).congr ?_
    intro z
    simp only [Function.comp_apply, pack, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, M, w]
    ac_rfl
  have hC' : Summable fun z : X => w z * ‖sourceRGRawNormalize ζ U 2 z.1 z.2‖ := by
    refine (hC.mul_left ‖ζ⁻¹ ^ (2 / 2 : ℕ)‖).congr ?_
    intro z
    simp only [sourceRGRawNormalize, norm_mul]
    ac_rfl
  have hS := sourceRGRawNormalizedSelf_incomingBilinearMass_of_discMass G hρ ζ hSelf U hU
  have hB := sourceRGRawNormalizedBranching_incomingBilinearMass_of_discMass G hρ ζ hBranch V hV hSmall U hU
  let C := sourceRGRawNormalize ζ U
  let S := sourceRGRawNormalizedSelf g ζ U
  let B := sourceRGRawNormalize ζ (sourceRGRawPositiveBranching g V.value U)
  have hw (z : X) : 0 ≤ w z := by unfold w jetPositionWeight; positivity
  refine ((hC'.add hS).add hB).of_nonneg_of_le (fun z => mul_nonneg (hw z) (norm_nonneg _)) ?_
  intro z
  have hEq : sourceRGRawNormalize ζ (sourceRGRawAdd U (sourceRGRawMarkedContraction g V.value U))
      2 z.1 z.2 = C 2 z.1 z.2 + S 2 z.1 z.2 + B 2 z.1 z.2 := by
    simp only [C, S, B, sourceRGRawNormalize, sourceRGRawAdd, sourceRGRawNormalizedSelf,
      sourceRGRawPositiveBranching, sourceRGRawMarkedContraction, mul_add, add_assoc]
  rw [hEq]
  simpa only [w, C, S, B, mul_add] using
    mul_le_mul_of_nonneg_left ((norm_add_le (C 2 z.1 z.2 + S 2 z.1 z.2) (B 2 z.1 z.2)).trans
      (add_le_add (norm_add_le (C 2 z.1 z.2) (S 2 z.1 z.2)) le_rfl)) (hw z)

/-- The untrimmed normalized singleton has finite bilinear mass at the
incoming scale and at the actual edge anchor. -/
theorem orderedField_singleton_incomingBilinearMass_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (e : CoefficientRgEdge) (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2) (U : SourceWord → Raw)
    (hU₀ : U [] = V.value)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U [e] z.1 z.2.1 z.2.2‖) :
    sourceBilinearMass κ s (bilinear e (sourceRGRawNormalize ζ (orderedField g U [e]))) < ⊤ := by
  let t := anchor e
  let W := translatedOrdinary V t
  let C : Raw := fun n α x => U [e] n α (fun i => x i + t)
  have hC := hmsosSampledSourceDiscMass_center_of_discMass G.kappa_nonneg hρ G.scale_pos (U [e]) t hU
  have hW : W.FiniteAt κ ρ s := by
    unfold JetKernel.FiniteAt
    rw [translatedOrdinary_normAt]
    exact hV
  have hSmallW : c₁ / cΓ * (W.normAt κ ρ s).toReal ≤ 1 / 2 := by
    rw [translatedOrdinary_normAt]
    exact hSmall
  have hR := centeredSingleton_incomingBilinearRows G hρ ζ hSelf hBranch W hW hSmallW C hC
  let K := sourceRGRawNormalize ζ (orderedField g U [e])
  have he (α : Fin 2 → JetLeg) (x : Fin 2 → Pt) :
      K 2 α (fun i => x i + t) =
        sourceRGRawNormalize ζ (sourceRGRawAdd C (sourceRGRawMarkedContraction g W.value C)) 2 α x := by
    simp only [K, orderedField_singleton_eq_carry_add_marked, hU₀, sourceRGRawNormalize, sourceRGRawAdd,
      sourceRGRawMarkedContraction_translate_inputs g V.value (U [e]) t, C, W, translatedOrdinary]
  let I := ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → Pt)
  let pack (z : I) : (Fin 2 → JetLeg) × (Fin 2 → Pt) := (fun i => (z.1.1 i,z.1.2 i), z.2)
  have hp : Function.Injective pack := by
    rintro ⟨⟨a,m⟩,x⟩ ⟨⟨b,n⟩,y⟩ h
    have ha := congrArg (fun z : (Fin 2 → JetLeg) × (Fin 2 → Pt) => z.1) h
    have hx := congrArg (fun z : (Fin 2 → JetLeg) × (Fin 2 → Pt) => z.2) h
    exact Prod.ext (Prod.ext
      (funext fun i => congrArg Prod.fst (congrFun ha i))
      (funext fun i => congrArg Prod.snd (congrFun ha i))) hx
  let f (z : I) := s ^ (∑ i, (z.1.2 i).order) *
    jetPositionWeight κ s (sourceBilinearAnchor z.2).val
  have hf (z : I) : 0 ≤ f z := by unfold f jetPositionWeight; positivity [G.scale_pos]
  have hF : Summable fun z : I => f z * ‖bilinear e K z.1.1 z.1.2 z.2‖ := by
    refine (hR.comp_injective hp).congr ?_
    intro z
    have hAnchor : (sourceBilinearAnchor z.2).val = Fin.cons 0 z.2 :=
      funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    simp only [Function.comp_apply, pack, f, hAnchor, bilinear, jetWordOrder, he, t]
    ac_rfl
  change (∑' z : I, ENNReal.ofReal (f z) * ‖bilinear e K z.1.1 z.1.2 z.2‖ₑ) < ⊤
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (hf _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (hf z) (norm_nonneg _)) hF]
  exact ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG
