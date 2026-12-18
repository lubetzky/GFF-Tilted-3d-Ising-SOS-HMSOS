-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
public import TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # Flavor neutrality of the physical bulk input at every shell

The selected ordinary UV orders vanish off the neutral chirality sector (the geometric cutoff and
volume limits of the producer force it), hence so do the selected endpoint, its pretrim endpoint,
its sampled seed, and, by the algebraic induction of the reference flow, the actual input `bulk`
at every shell, for every coupling. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The selected ordinary UV orders of positive order vanish on every color word with nonzero
chirality charge in some color. -/
theorem selectedOrdinaryUVOrders_succ_eq_zero_of_chirality
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (f : ℕ) (hf : 2 ≤ f)
    (α : Fin f → Bool × Bool) (r : ℕ) (ω : Bool)
    (hα : (∑ k, if (α k).1 = ω then (if (α k).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    selectedOrdinaryUVOrders P i f hf α (r + 1) = 0 := by
  classical
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
  let hd := hq.choose_spec.2
  let hC := hd.choose_spec.2
  let V := hC.choose_spec.2.choose
  have hspec := hC.choose_spec.2.choose_spec
  obtain ⟨U, B, δ, hB, hδ, hCut, hVol, _⟩ := hspec.1 f 0 hf Fin.elim0 α
  exact packet7C3PlaneOrdinary_eq_zero_of_geometricLimits (K := K) hpos α
    (.inl ⟨0, by omega⟩) U (fun w r => V f 0 hf Fin.elim0 α w r) hB hδ hCut hVol
    ⟨packet7InitialRadius (packet7C3SelectedChart P i) / 2,
      (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩ (Nat.succ_pos r) ω hα

/-- The selected endpoint vanishes on every color word with nonzero chirality charge. -/
theorem selectedOrdinaryUVEndpoint_eq_zero_of_chirality
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (f : ℕ)
    (α : Fin f → Bool × Bool) (ω : Bool)
    (hα : (∑ k, if (α k).1 = ω then (if (α k).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    selectedOrdinaryUVEndpoint P i g f α = 0 := by
  classical
  unfold selectedOrdinaryUVEndpoint
  dsimp only
  by_cases hf : 2 ≤ f
  · simp only [hf, dite_true]
    split_ifs with h
    · rw [referenceUV_sumCoefficients_eq_zero _ h
        (fun r => by
          rw [selectedOrdinaryUVOrders_succ_eq_zero_of_chirality P i f hf α r ω hα, smul_zero]),
        smul_zero]
    · rfl
  · simp only [hf, dite_false]

/-- The sampled ordinary seed of the selected endpoint conserves each flavor, at every coupling
and every normalization. -/
theorem selectedOrdinaryUVSeed_referenceFlavorNeutral
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g ζ : ℂ) :
    (packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
      (selectedOrdinaryUVEndpoint P i g) ζ).ReferenceFlavorNeutral := by
  classical
  let G := packet7C3SelectedChart P i
  have hpre := packet7C3PretrimEndpoint_referenceFlavorNeutral_of_chiralitySupport G
    (selectedOrdinaryUVEndpoint P i g)
    (fun f α ω hα => selectedOrdinaryUVEndpoint_eq_zero_of_chirality P i g f α ω hα)
  rw [packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint]
  let : JetSamplingKernel := jetF54SamplingKernel G
  apply JetKernel.ReferenceFlavorNeutral.trim
  intro n a x h
  change ζ⁻¹ ^ (n / 2) * _ = 0
  rw [hpre n a x h, mul_zero]

private theorem refNeutral_add {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (hK : K.ReferenceFlavorNeutral) (hL : L.ReferenceFlavorNeutral) :
    (K.add L).ReferenceFlavorNeutral := by
  intro n a x h
  simp only [JetKernel.add, hK n a x h, hL n a x h, add_zero]

/-- Flavor neutrality of the flow input at every shell follows from that of the initial remainder,
for any normalized shell history and any prescribed history; no smallness is used. -/
theorem sourceRGFlowInput_referenceFlavorNeutral [JetSamplingKernel]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (hV₀ : V₀.ReferenceFlavorNeutral) (k : ℕ) :
    ((sourceRGIntegration D g).flowInput D.shell H V₀ k).ReferenceFlavorNeutral := by
  let G := sourceRGIntegration D g
  have hL (k : ℕ) : (JetKernel.localize D.shell.p (infraredScale D.shell k)
      (H.localCoefficients k)).ReferenceFlavorNeutral :=
    JetKernel.localize_referenceFlavorNeutral _ _ _
  have hI (k : ℕ) : (G.irrelevantFlow D.shell H V₀ k).ReferenceFlavorNeutral := by
    induction k with
    | zero => exact hV₀.trim D.shell 0
    | succ k ih =>
      have hV : (G.flowInput D.shell H V₀ k).ReferenceFlavorNeutral :=
        refNeutral_add (hL k) ih
      have hS := sourceRGGaussianStep_referenceFlavorNeutral D g k hV
      have hU : (G.flowOutput D.shell H V₀ k).ReferenceFlavorNeutral := by
        intro n a x h
        change (H.normalization k)⁻¹ ^ (n / 2) *
          (sourceRGGaussianStep D g k (G.flowInput D.shell H V₀ k)).value n a x = 0
        rw [hS n a x h, mul_zero]
      exact hU.trim D.shell (k + 1)
  exact refNeutral_add (hL k) (hI k)

/-- The actual physical bulk input of the selected endpoint conserves each flavor at every shell
and every coupling. -/
theorem bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (k : ℕ) :
    (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g k).ReferenceFlavorNeutral := by
  let G := packet7C3SelectedChart P i
  let : JetSamplingKernel := jetF54SamplingKernel G
  exact sourceRGFlowInput_referenceFlavorNeutral G
    (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)
    (packet7C3NativeOrdinaryHistory G g) _
    (selectedOrdinaryUVSeed_referenceFlavorNeutral P i g _) k

end TiltedIsing.Impl.Reference.Packet7R1
