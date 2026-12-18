-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkEvolution
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickInitial
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkInitialMass
import Mathlib.Tactic

/-! # The actual running field series on the support-indexed ball -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

set_option backward.isDefEq.respectTransparency false in
/-- Starting with the marked first integration, the sampled field
recursion has the same support-indexed Taylor radius at every scale.
Its fixed-tuple coefficient norm is propagated by the scalar envelope
in inverse-length units. This is the field estimate used at a
source-only root. -/
theorem sourceRGSourceFieldDifference_allScales_of_markedNorm_and_countedBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] [TopologicalSpace ι] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 < Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (α c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ)
    {R : ℝ} (hR : 0 < R) (hRσ : R < σ)
    (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R) (hrσ : ∀ E, radius E ≤ σ)
    {U₀ B₀ lin growth η : ℝ} (hB₀ : 0 ≤ B₀) (hlin : 0 ≤ lin)
    (hg : 0 ≤ growth) (hg₂ : growth ≤ 2)
    (hη : η ≤ 1 / 2) (hReserve : lin + 2 * η ≤ growth) :
    let s := infraredScale D.shell
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let W := firstBulkSourceMarkedNorm w α c σ
    let τ := Real.sqrt Cgram / ρ
    let θ₀ := (Cpoint / Cint) * s 0
    let ratio := Cint / Cgram
    let u (j : ℕ) := ((sourceRGSourceFreeInput D g H V j).normAt κ ρ (s j)).toReal
    let d := 2 * ρ * Real.sqrt (s 0) / min 1 c.val
    let t := R / (σ : ℝ)
    W < ⊤ → κ * Real.sqrt (s 0) ≤ α.val → s 0 ≤ 1 → d < 1 →
    (4 * W.toReal / s 0) * (d ^ 2 / (1 - d)) * (t / (1 - t)) ≤ B₀ →
    ratio / 2 * (U₀ + θ₀ * B₀) ≤ η →
    (∀ j, (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (s j) ∧
      u j ≤ U₀ ∧ ratio * u j ≤ 1 / 4) →
    (∀ j, let ζ := H.normalization j
      let a := 1 / Real.sqrt (2 * ‖ζ‖)
      (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        ‖ζ‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ lin) →
    ∀ j,
      (∀ (E : Finset CoefficientRgEdge) n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun z : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
          (coefficientRgFirstStepSourceField w D.shell.p) j z n a x) p 0 (radius E)) ∧
      (∀ {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
        let f := sourceRGFixedMarkWordRow D g H V w j κ ρ e
        Summable f ∧ (∑' z, f z) * R ^ m ≤ growth ^ j * B₀) ∧
      SourceRGFixedMarkWordStepAt D g H V w j κ ρ := by
  classical
  intro s w W τ θ₀ ratio u d t hW hκs hs₁ hd hInitial hSmall hU hζ
  have hₛ : 0 < s 0 := (G 0).scale_pos
  have hκ := (G 0).kappa_nonneg
  have hci := (G 0).line_pos
  have hcg := (G 0).gram_pos
  let base (n m : ℕ) :=
    (s 0)⁻¹ * ρ ^ (n + 2) * (Real.sqrt (s 0)) ^ (n + 2) *
      (sourceRGInitialMarkedChildBudget c σ W (n + 2) m / ((n + 2).factorial : ℝ)) * R ^ m
  let b₀ (m : ℕ) := ∑' n, base n m
  have hbase (n m : ℕ) : 0 ≤ base n m := by
    unfold base sourceRGInitialMarkedChildBudget
    have hc := c.property
    positivity
  have h₀ := sourceRGInitialFixedMarkMajorant_tsum hₛ hρ hR.le c σ hσ W hd hRσ
  have hbS : Summable (fun m => b₀ (m + 1)) :=
    ((summable_prod_of_nonneg fun z : ℕ × ℕ => hbase z.2 (z.1 + 1)).mp h₀.1.prod_symm).2
  have hb₀ : (∑' m, b₀ (m + 1)) ≤ B₀ := by
    calc
      _ = ∑' z : ℕ × ℕ, base z.2 (z.1 + 1) := h₀.1.prod_symm.tsum_prod.symm
      _ = ∑' z : ℕ × ℕ, base z.1 (z.2 + 1) := (Equiv.prodComm ℕ ℕ).tsum_eq (fun z => base z.1 (z.2 + 1))
      _ = ∑' n, ∑' m, base n (m + 1) := h₀.1.tsum_prod
      _ ≤ _ := h₀.2.trans_le hInitial
  obtain ⟨b, hbZ, hb, hStep, hScalar⟩ := sourceRGFixedMarkSeriesBudget_of_initial
    (div_nonneg hci.le hcg.le) (show 0 < θ₀ by unfold θ₀; positivity) hB₀ hlin hg hg₂ hη
    hReserve hSmall u (fun j => ⟨ENNReal.toReal_nonneg, (hU j).2.1⟩)
    b₀ (fun m => tsum_nonneg (fun n => hbase n m)) hbS hb₀
  let series (j : ℕ) := ∀ (E : Finset CoefficientRgEdge) n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
    (fun z : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) j z n a x) p 0 (radius E)
  let budget (j : ℕ) (c : ℕ → ℝ) := ∀ {m : ℕ}, m ≠ 0 → ∀ (e : Fin m → CoefficientRgEdge),
    let E := coefficientRgSourceTupleSupport e
    let e' (k : Fin m) : E := ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    let f := sourceRGFixedMarkWordRow D g H V w j κ ρ e'
    Summable f ∧ (∑' z, f z) * R ^ m ≤ c m
  have hθ (j : ℕ) : (Cpoint / Cint) * infraredScale D.shell j = θ₀ / (2 : ℝ) ^ j := by
    simp only [s, infraredScale, θ₀, pow_zero, div_one, mul_div_assoc]
  have hOne (j : ℕ) (hj : series j ∧ budget j (b j)) :
      series (j + 1) ∧
      budget (j + 1) (fun m => (‖H.normalization j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2) *
        b j m + ∑' k, (((Cint / Cgram) / 2) ^ (k + 1) / ((k + 2 : ℕ) * (k + 1 : ℕ))) *
          sourceRGFixedMarkAllocationRow ((Cpoint / Cint) * infraredScale D.shell j) (u j) (b j) (k + 2) m) ∧
      SourceRGFixedMarkWordStepAt D g H V w j κ ρ := by
    obtain ⟨hζ₁, hSelf, hBranch, hLin⟩ := hζ j
    have hAS := (hScalar j).2.2
    exact sourceRGSourceFieldDifference_step_of_countedTaylor Q Kf L M sites y
      D g H V j hρ hCpoint.le (G j) (hpoint j) (b j) (hb j)
      R hR radius hr hPack (hU j).1 (hU j).2.2 hζ₁ hSelf hBranch
      (hScalar j).1 (by simpa only [hθ, u] using hAS) hj.1 hj.2
  have hFlow (j : ℕ) : series j ∧ budget j (b j) := by
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro E n a x
        obtain ⟨p, hp⟩ := coefficientRgFirstStepSourceField_hasPowerSeriesOnBall_of_markedNorm
          w α c σ hσ hW D.shell.p E n a x
        exact ⟨p, hp.mono (by exact_mod_cast hr E) (by exact_mod_cast hrσ E)⟩
      · intro m hm e E e' f
        rw [hbZ]
        exact sourceRGFixedMarkWordMass_zero_le_of_markedNorm Q Kf L M sites y D g H V
          α c σ hσ hκ hρ hR hκs hs₁ hd hRσ hm e hW
    | succ j ih =>
      have hLin := (hζ j).2.2.2
      have h := hOne j ih
      refine ⟨h.1, ?_⟩
      intro m hm e E e' f
      have hs := h.2.1 hm e
      refine ⟨hs.1, hs.2.trans ?_⟩
      rw [hStep j m]
      exact add_le_add (mul_le_mul_of_nonneg_right hLin (hb j m))
        (by simp only [hθ, u, s, le_refl])
  intro j
  refine ⟨(hFlow j).1, ?_, (hOne j (hFlow j)).2.2⟩
  intro m hm E e f
  let T := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  let eT (k : Fin m) : T := ⟨(e k).val, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have he : sourceRGFixedMarkWordRow D g H V w j κ ρ eT = f := by
    funext z
    obtain ⟨p, hp⟩ := (hFlow j).1 E z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    exact sourceRGFixedMarkWordRow_eq_on_tupleSupport_of_series D g H V w j κ ρ e z p hp
  have hw := (hFlow j).2 hm (Subtype.val ∘ e)
  change Summable (sourceRGFixedMarkWordRow D g H V w j κ ρ eT) ∧
    (∑' z, sourceRGFixedMarkWordRow D g H V w j κ ρ eT z) * R ^ m ≤ b j m at hw
  rw [he] at hw
  refine ⟨hw.1, hw.2.trans ?_⟩
  simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)] using
    (((hScalar j).1.le_tsum (m - 1) (fun k _ => hb j (k + 1))).trans (hScalar j).2.1)

end TiltedIsing.Impl.RG

end
