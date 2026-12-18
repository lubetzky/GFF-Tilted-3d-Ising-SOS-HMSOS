-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarDecode
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarFibreMass
import Mathlib.Tactic

/-! # The physical selected planar output on the signed representative -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The fixed-degree mixed planar datum reads the signed physical
contraction at the same receiving word. All child and retained lifts
use the unit factors of the matched chart. -/
theorem JetKernelOneStepColorDatum.periodizedMixedChart_alternating_decode_of_fibres
    {r n : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (hn : d.external = n + 2)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (e : Fin m₀ → ℤ × ℤ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (κ ρ cg : ℝ) (hρ : 0 < ρ) (hcg : 0 < cg) (ζ : ℂ)
    (V : Fin (r + 1) → JetKernel D.shell.p) (S : Fin (r + 1) → SourceRGRawKernel)
    (m : Fin (r + 1) → ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let B := fun i => if m i = 0 then (V i).value else S i
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let K i := d.liftedSourcedInput (fun f => B i (f + 2)) χ ρ s i
    let U := d.periodizedMixedChart Γ e D k g θ κ ρ cg hρ ζ V
      (fun i f => S i (f + 2)) m
    let a := α ∘ Fin.cast hn
    let y := x ∘ Fin.cast hn
    (∀ w, Summable (fun v : SourcedWordFiber Γ w =>
      ‖finiteVolumeBBFLiftedWordBulk d.family K G v.val‖)) →
    sourcedJetChartDecode Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2) hρ (half_pos hs) U) n α x =
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ∑' v : Transfer.HmsosSampledShellPositionLifts Γ y,
          (∏ j, χ (a j) (v.val j)) *
            sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d B d.external a v.val := by
  intro s hs τ χ B G K U a y hF
  let b : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)
  let C (l : Fin d.external → JetLeg) :=
    ((ρ ^ (d.pairs + d.pairs + d.external) * Real.sqrt s ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ) *
      (((cg * s : ℝ) : ℂ)⁻¹) ^ d.pairs * (s : ℂ) ^ jetWordOrder l
  let raw := jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external)
    d.family (sourceRGShellPairing D g).value (sourceRGRawMaskedInput d.family d.mask B)
  let Urow (l : Fin d.external → JetLeg) (v : Fin d.external → Q[Γ]) :=
    ∑' z : Transfer.HmsosSampledShellPositionLifts Γ v,
      jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external) d.family G K l z.val
  have hU : U = sourcedBBFRescaledRowChart Γ (fun i => (e i : Q[Γ])) κ ρ s cg hρ hs ζ
        (r := r) (q := d.pairs) d.nonconstant Urow := by
    dsimp only [U, JetKernelOneStepColorDatum.periodizedMixedChart]
    rw [d.mixedInput_eq_rawLift τ ρ s V S m]
    rfl
  have hDec (l : Fin (n + 2) → JetLeg) (v : Fin (n + 2) → Q[Γ]) :
      sourcedJetChartDecode Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2) U n l v =
        b * ((C (l ∘ Fin.cast hn))⁻¹ * Urow (l ∘ Fin.cast hn) (v ∘ Fin.cast hn)) := by
    rw [hU]
    have h := sourcedBBFRescaledRowChart_decode_at_degree Γ (r := r) (q := d.pairs)
      (fun i => (e i : Q[Γ])) κ ρ s cg hρ hs ζ hn Urow l v
    refine h.trans ?_
    have ho : jetWordOrder (l ∘ Fin.cast hn) = jetWordOrder l :=
      Equiv.sum_comp (finCongr hn) (fun j => (l j).2.order)
    simp only [C, b, hn, ho, two_mul]
  have hNorm (l : Fin d.external → JetLeg) : C l ≠ 0 := by
    have h₁ : 0 < ρ ^ (d.pairs + d.pairs + d.external) *
        Real.sqrt s ^ (d.pairs + d.pairs + d.external) := by positivity
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h₁.ne')
      (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hcg hs).ne'))))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  have hSum (π : Equiv.Perm (Fin d.external)) : Summable
      (fun z : Transfer.HmsosSampledShellPositionLifts Γ (y ∘ π) =>
        (∏ j, χ ((a ∘ π) j) (z.val j)) * raw (a ∘ π) z.val) := by
    have hs₁ := (sourcedNormalizedContraction_lift_summable_of_fibres Γ d.family K G
      (a ∘ π) (y ∘ π) (fun w => hF _)).of_norm
    apply (summable_mul_left_iff (hNorm (a ∘ π))).mp
    refine hs₁.congr fun z => ?_
    exact (d.liftedSourcedContraction_eq_raw (p := D.shell.p) B D τ g ρ s cg hs
      (a ∘ π) z.val).trans (mul_assoc _ _ _)
  rw [sourcedJetChartAlternating_decode]
  have hDec' : sourcedJetChartDecode Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2) U n =
      fun l v => b * ((C (l ∘ Fin.cast hn))⁻¹ * Urow (l ∘ Fin.cast hn) (v ∘ Fin.cast hn)) :=
    funext fun l => funext (hDec l)
  change jetKernelOneStepAlternating
    (sourcedJetChartDecode Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2) U n) α x = _
  rw [hDec', sourcedAlternating_mul, sourcedAlternating_cast hn (fun l v => (C l)⁻¹ * Urow l v) α x]
  exact congrArg (b * ·) (d.periodizedSourcedSelected_alternating_eq_raw_of_summable
    D Γ τ g ρ s cg hρ hs hcg B a y hSum)

/-- On the physical parent-line budgets the mixed planar chart reads the raw
contraction without a separate absolute convergence assumption. -/
theorem JetKernelOneStepColorDatum.periodizedMixedChart_alternating_decode_of_pinned_norm
    {r n : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (hn : d.external = n + 2)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m₀ : ℕ} (eOut : Fin m₀ → ℤ × ℤ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ)
    (V : Fin (r + 1) → JetKernel D.shell.p) (S : Fin (r + 1) → SourceRGRawKernel)
    (m : Fin (r + 1) → ℕ) (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (root : Fin (r + 1)) (hroot : 0 < m root)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    (∀ i, (V i).FiniteAt (κ + c) ρ s) →
    (∀ i, m i ≠ 0 → planarSourcedJetRowNorm (e i) (fun f => S i (f + 2)) 2 (κ + c) ρ s < ⊤) →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let B := fun i => if m i = 0 then (V i).value else S i
    let U := d.periodizedMixedChart Γ eOut D k g θ κ ρ cg hρ ζ V (fun i f => S i (f + 2)) m
    let a := α ∘ Fin.cast hn
    let y := x ∘ Fin.cast hn
    sourcedJetChartDecode Γ (fun i => (eOut i : Q[Γ])) 2 κ ρ (s / 2)
      (sourcedJetChartAlternating Γ (fun i => (eOut i : Q[Γ])) 2 κ ρ (s / 2) hρ
        (half_pos hs) U) n α x =
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ∑' v : Transfer.HmsosSampledShellPositionLifts Γ y,
          (∏ j, χ (a j) (v.val j)) *
            sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d B d.external a v.val := by
  intro s hs τ G hV hS hPoint χ B U a y
  refine d.periodizedMixedChart_alternating_decode_of_fibres hn Γ eOut D k g θ κ ρ cg
    hρ hcg ζ V S m α x ?_
  have hF := d.periodizedMixed_fibre_summable_of_pinned_norm Γ D k g θ hθ κ c ρ cg c₁ cΓ P
    hκ hc hρ hcg hc₁ hcost hP hg V m e (fun i f => S i (f + 2)) root hroot pivot eOut hOut
    hV hS hPoint
  rw [d.mixedInput_eq_rawLift (finiteVolumeBBFFlavorTwist D.shell.p θ) ρ
    (infraredScale D.shell k) V S m] at hF
  exact hF

end TiltedIsing.Impl.RG
