-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteAlternating
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarDecode

/-! # Retained-lift mass of the signed raw colour coefficient -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A fixed raw colour contributes a summable retained-lift row. Its
absolute sum is controlled by the absolute chart norm with a factor
depending only on the prescribed receiving coordinate and its permutations. -/
theorem JetKernelOneStepColorDatum.absoluteLiftMixedChart_raw_mass_le_of_fibres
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
      ‖b * ((∏ j, χ (a j) (v.val j)) *
        sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d B d.external a v.val)‖
    let W (π : Equiv.Perm (Fin d.external)) :=
      ‖(sourcedJetChartWeight Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
        ⟨n, (a ∘ π) ∘ Fin.cast hn.symm, (y ∘ π) ∘ Fin.cast hn.symm⟩ : ℂ)‖⁻¹
    Summable f ∧ (∑' v, f v) ≤
      ((d.external.factorial : ℝ)⁻¹ * ∑ π, W π) *
        ‖d.absoluteLiftMixedChart Γ e D k g θ κ ρ cg hρ ζ V (fun i f => S i (f + 2)) m‖ := by
  intro s τ χ B G K a y b raw hF f W
  let U := d.absoluteLiftMixedChart Γ e D k g θ κ ρ cg hρ ζ V (fun i f => S i (f + 2)) m
  let F (α : Fin d.external → JetLeg) (v : Fin d.external → ℤ × ℤ) :=
    b * ((∏ j, χ (α j) (v j)) * raw α v)
  let Y (x : Fin d.external → Q[Γ]) := Transfer.HmsosSampledShellPositionLifts Γ x
  have hDec (π : Equiv.Perm (Fin d.external)) :
      Summable (fun v : Y (y ∘ π) => ‖F (a ∘ π) v.val‖) ∧
        (∑' v : Y (y ∘ π), ‖F (a ∘ π) v.val‖) ≤ W π * ‖U‖ := by
    let α' := (a ∘ π) ∘ Fin.cast hn.symm
    let x' := (y ∘ π) ∘ Fin.cast hn.symm
    have ha : α' ∘ Fin.cast hn = a ∘ π := by
      funext j
      simp [α']
    have hx : x' ∘ Fin.cast hn = y ∘ π := by
      funext j
      simp [x']
    have h := d.absoluteLiftMixedChart_decode_le_of_fibres hn Γ e D k g θ κ ρ cg hρ hcg ζ
      V S m α' x' hF
    dsimp only at h
    rw [ha, hx] at h
    refine ⟨h.1, h.2.trans ?_⟩
    let i : SourcedJetIndex Γ := ⟨n, α', x'⟩
    let w : ℂ := sourcedJetChartWeight Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2) i
    change ‖U i / w‖ ≤ ‖w‖⁻¹ * ‖U‖
    rw [norm_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) U i) (norm_nonneg w)
  have hAlt := sourcedLift_absolute_alternating_le_of_summable Γ F a y (fun π => (hDec π).1)
  have hrow (v : Y y) : f v = ‖jetKernelOneStepAlternating F a v.val‖ := by
    have hRaw : sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d B
        d.external a v.val = jetKernelOneStepAlternating raw a v.val := by
      change (if h : d.external = d.external then _ else 0) = _
      rw [dite_eq_left rfl]
      rfl
    dsimp only [f, F]
    rw [hRaw, sourcedAlternating_mul, sourcedLift_alternating_phase (fun l z => χ l z) raw a v.val]
  rw [show f = _ from funext hrow]
  refine ⟨hAlt.1, hAlt.2.trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => (hDec π).2) (by positivity)

end TiltedIsing.Impl.RG
