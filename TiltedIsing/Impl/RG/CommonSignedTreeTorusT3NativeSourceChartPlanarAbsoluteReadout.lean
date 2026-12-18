-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteMarginal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteAlternating
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarConvergence
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarDecode

/-! # Retained-lift mass readout of the absolute planar chart -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The coordinate of the absolute lift chart bounds the mass of one
ordered retained fibre with the full physical normalization. -/
theorem JetKernelOneStepColorDatum.absoluteLiftMixedChart_decode_le_of_fibres
    {r n : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (hn : d.external = n + 2)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (e : Fin m₀ → ℤ × ℤ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (κ ρ cg : ℝ) (hρ : 0 < ρ) (hcg : 0 < cg) (ζ : ℂ)
    (V : Fin (r + 1) → JetKernel D.shell.p) (S : Fin (r + 1) → SourceRGRawKernel)
    (m : Fin (r + 1) → ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let B := fun i => if m i = 0 then (V i).value else S i
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let K i := d.liftedSourcedInput (fun f => B i (f + 2)) χ ρ s i
    let a := α ∘ Fin.cast hn
    let y := x ∘ Fin.cast hn
    let b := ((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)
    let raw := jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external)
      d.family (sourceRGShellPairing D g).value (sourceRGRawMaskedInput d.family d.mask B)
    (∀ w, Summable (fun v : SourcedWordFiber Γ w =>
      ‖finiteVolumeBBFLiftedWordBulk d.family K G v.val‖)) →
    let f (v : Transfer.HmsosSampledShellPositionLifts Γ y) :=
      ‖b * ((∏ j, χ (a j) (v.val j)) * raw a v.val)‖
    Summable f ∧ (∑' v, f v) ≤
      ‖sourcedJetChartDecode Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
        (d.absoluteLiftMixedChart Γ e D k g θ κ ρ cg hρ ζ V (fun i f => S i (f + 2)) m)
        n α x‖ := by
  intro s τ χ B G K a y b raw hF f
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let C : ℂ :=
    ((ρ ^ (d.pairs + d.pairs + d.external) * Real.sqrt s ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ) *
      (((cg * s : ℝ) : ℂ)⁻¹) ^ d.pairs * (s : ℂ) ^ jetWordOrder a
  have hC : C ≠ 0 := by
    have h₁ : 0 < ρ ^ (d.pairs + d.pairs + d.external) *
        Real.sqrt s ^ (d.pairs + d.pairs + d.external) := by positivity
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h₁.ne')
      (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hcg hs).ne'))))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  let Y := Transfer.HmsosSampledShellPositionLifts Γ y
  let L (v : Y) := jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external)
    d.family G K a v.val
  have hNorm (v : Y) : f v = ‖b‖ * ‖C⁻¹‖ * ‖L v‖ := by
    have hl : L v = C * ((∏ j, χ (a j) (v.val j)) * raw a v.val) :=
      (d.liftedSourcedContraction_eq_raw (p := D.shell.p) B D τ g ρ s cg hs a v.val).trans
        (mul_assoc _ _ _)
    rw [hl, mul_assoc ‖b‖, ← norm_mul C⁻¹, ← mul_assoc C⁻¹, inv_mul_cancel₀ hC, one_mul, ← norm_mul]
  have hSum : Summable (fun v => ‖L v‖) :=
    sourcedNormalizedContraction_lift_summable_of_fibres Γ d.family K G a y (fun z => hF _)
  refine ⟨(hSum.mul_left _).congr (fun v => (hNorm v).symm), ?_⟩
  simp_rw [hNorm, tsum_mul_left]
  have hLe := sourcedNormalizedContraction_absolute_lift_le_of_fibres Γ d.family K G a y
    (fun z => hF _)
  refine (mul_le_mul_of_nonneg_left hLe (mul_nonneg (norm_nonneg b) (norm_nonneg C⁻¹))).trans_eq ?_
  dsimp only [JetKernelOneStepColorDatum.absoluteLiftMixedChart]
  rw [d.mixedInput_eq_rawLift τ ρ s V S m]
  let R (l : Fin d.external → JetLeg) (v : Fin d.external → Q[Γ]) : ℂ :=
    jetKernelOneStepDatumNormalization d.family *
      (((∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
        ∑' u : SourcedWordFiber Γ (Fin.append z (fun i => (l i, v i))),
          ‖finiteVolumeBBFLiftedWordBulk d.family K G u.val‖) : ℝ) : ℂ)
  change _ = ‖sourcedJetChartDecode Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
    (sourcedBBFRescaledRowChart Γ (fun i => (e i : Q[Γ])) κ ρ s cg hρ hs ζ
      (r := r) (q := d.pairs) (by omega) R) n α x‖
  rw [sourcedBBFRescaledRowChart_decode_at_degree Γ (r := r) (q := d.pairs)
    (fun i => (e i : Q[Γ])) κ ρ s cg hρ hs ζ hn R α x]
  let C' : ℂ :=
    ((ρ ^ (2 * d.pairs + (n + 2)) * Real.sqrt s ^ (2 * d.pairs + (n + 2)) : ℝ) : ℂ) *
      (((cg * s : ℝ) : ℂ)⁻¹) ^ d.pairs * (s : ℂ) ^ jetWordOrder α
  change _ = ‖b * (C'⁻¹ * R a y)‖
  have ho : jetWordOrder a = jetWordOrder α :=
    Equiv.sum_comp (finCongr hn) (fun j => (α j).2.order)
  have he : d.pairs + d.pairs + d.external = 2 * d.pairs + (n + 2) := by omega
  have hC' : C' = C := by simp only [C', C, he, ho]
  have hR : ‖R a y‖ = ‖jetKernelOneStepDatumNormalization d.family‖ *
      ∑ z : Fin (d.pairs + d.pairs) → JetLeg × Q[Γ],
        ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (a i, y i))),
          ‖finiteVolumeBBFLiftedWordBulk d.family K G v.val‖ := by
    dsimp only [R]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _)]
  rw [hC', norm_mul b, norm_mul C⁻¹, hR, mul_assoc]
  rfl

end TiltedIsing.Impl.RG
