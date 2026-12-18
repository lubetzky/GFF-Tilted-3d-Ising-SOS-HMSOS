-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeWindingColour
import Mathlib.Tactic

/-! # The native two-slot hybrid at the diagonal: assembly of all native reserves

One theorem, `twoSlotDiag_eq_retained_add_winding_of_nativeBounds`, instantiating
`twoSlotDiag_eq_retained_add_winding_of_reserves` with every reserve supplied by its
native provider:

* `hMarked`, `hSeries` ← `nativeSeries_and_marked_of_allScales`;
* `hRadius` ← `jetWickAdaptedRadius_lt_pi`;
* `hShell` ← the shell bound `hShell` (supplied on cold trajectories by
 `nativeShellBounds_of_supportBound`);
* `hAnalytic`, `hMass` ← `nativeVacuumAnalyticMass_of_fixedMarkBudgets`;
* `hMeasured` ← `nativeMeasured_of_wordBudget`;
* `hWind` ← `nativeWindingColour_summable`.

Weights and radii. The word budget (`hAll`, the form of
`runningSourceFieldDifference_allScales_of_seed_and_shellBudgets`) is at weights `κw, ρw`, source
radius `radius E` and budget radius `Rw`, with `card E · radius E ≤ Rw / 2`; the winding profile
uses the source-free input at the same weights (`hUw`). The chart is at `κ, ρ` (`hV`). The
analytic-mass provider has its own weights `κa, ρa`; its source radius is `rad ≤ radius E`, and
`‖X‖ < rad`.

Threshold. The only torus-size premise is `nativeWindingThreshold Hs E ≤ S.scale`: it depends on
`E` and the shape bound `Hs` only, so it fills the `N₀` slot (`N₀` after `E`
and `hβ`, before `ξ` and the torus).
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Dimers Lozenge Grassmann Packet3
open scoped Classical NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **Two-slot diagonal readout from the native bounds.** At every shell `j`, on a matched native
trajectory, the diagonal two-slot hybrid is the retained vacuum order plus the principal and long
winding readouts, from the native word budget, the native shell and point bounds, and the
native fixed-mark budgets of the vacuum channel. -/
theorem twoSlotDiag_eq_retained_add_winding_of_nativeBounds
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (S : RGTorusShape) {Hs : ℝ} (hHs : 1 ≤ Hs) (hS : rgTorusShapeNorm S ≤ Hs)
    (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {κw ρw Rw : ℝ} (hκw : 0 < κw) (hρw : 0 < ρw) (hRw : 0 < Rw)
    (radius : Finset CoefficientRgEdge → ℝ≥0) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ Rw / 2) (b : ℕ → ℝ)
    (hAll : ∀ j, (∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun t => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField (F := E) j t n α x) p 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j κw ρw e) ∧
        (∑' z, T.runningSourceWordRow j κw ρw e z) * Rw ^ m ≤ b j)
    (hUw : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κw ρw (infraredScale T.native.shell j))
    {K c₁ cΓ Cp : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hCp : 0 < Cp)
    {I lo : ℝ} (hI : 1 ≤ I) (hInv : ‖jetAdaptedMomentumInverse T.native‖ ≤ I) (hlo : 0 < lo)
    (hStop : lo ≤ (S.scale : ℝ) * infraredScale T.native.shell j)
    (hShell : SourceRGShellBounds T.native j K c₁ cΓ (T.shells j))
    (hPoint : ∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
          Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order)))
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κa ρa Cint Cgram Cpoint : ℝ} (hρa : 0 < ρa) (hCpoint : 0 ≤ Cpoint)
    (Gc : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κa
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κa (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hUa : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κa ρa (infraredScale T.native.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ f m, 0 ≤ B f m)
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρa)
    {Cmark Ra damp : ℝ} (hCmark : 0 ≤ Cmark) (hRa : 0 ≤ Ra) (hdamp : 0 < damp)
    (hdamp₁ : damp ≤ 1)
    (hDegree : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^ (n + 2) *
        B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ (Cmark * damp) * Ra ^ m)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κa ρa
        (infraredScale T.native.shell j)).toReal ≤ 1 / 4)
    (hCap : ∀ f l (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l)
    (hInput : ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0)
    (hFix : T.RunningVacuumFixedMarkBudget j κa Bfix) :
    ∃ cMin : ℝ, cMin = lastMode_physicalShellGramCost Hs I lo c₁ cΓ ∧ cΓ ≤ cMin ∧
    ∀ cg : ℝ, cMin ≤ cg →
    4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρw)) ≤ 1 / 4 →
    ∀ (E : Finset CoefficientRgEdge), nativeWindingThreshold Hs E ≤ S.scale →
    ∀ {n : ℕ} (_site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
      (rad : ℝ≥0), 0 < rad → rad ≤ radius E →
      4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * Ra * (E.card : ℝ) * rad < 1 →
    ∀ (X : CoefficientRgFiniteSource E), ‖X‖ < rad →
    let Γ := torusFirstStepModePeriodLattice S
    let τ := G.flavorTwist T.native
    let coef := hmsosSampledShell_seedWindingTaylorCoefficient Γ T.native T.shells
      T.prescription T.compensated T.seed τ j ρ cg
    let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef part G.modes (Subtype.val ∘ e) r
    T.twoSlotDiag G j X =
      ∑' r, (T.nativeRetainedVacuumOrder G j X r + read .principal r + read .long r) := by
  let ψ : AddChar (ℤ × ℤ) ℂ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hψ (z : ℤ × ℤ) : ‖ψ z‖ = 1 := by
    simp only [ψ, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hA : ∀ (f : ℕ) (E : Finset CoefficientRgEdge) (α : Fin f → JetLeg) (z : Fin f → ℤ × ℤ),
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A f α z) 0 := by
    intro f E α z
    obtain ⟨p, hp⟩ := (hAll j).1 E f α z
    exact hp.analyticAt
  obtain ⟨cMin, hcMinEq, hcΓMin, hWindAll⟩ := T.nativeWindingColour_summable S hHs hS ψ hψ j hK hc₁ hcΓ
    hCp hκw hρw hρ hRw hI hInv hlo hStop hShell hPoint hUw hA (hAll j).2
  refine ⟨cMin, hcMinEq, hcΓMin, fun cg hcg ht E hN n site rad hrad hradE hC X hX => ?_⟩
  intro Γ τ coef read
  have hcg₀ : 0 < cg := hcΓ.trans_le (hcΓMin.trans hcg)
  have hXr : ‖X‖ < (radius E : ℝ) := hX.trans_le (by exact_mod_cast hradE)
  have hCardX : (E.card : ℝ) * ‖X‖ < Rw := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hXr.le (Nat.cast_nonneg _)) ?_
    exact (hPack E).trans_lt (half_lt_self hRw)
  obtain ⟨hSeries, hMarked⟩ := T.nativeSeries_and_marked_of_allScales hκw.le hρw hRw radius hr
    (fun E => (hPack E).trans (half_le_self hRw.le)) b hAll j E Γ
  have hSeedAn : ∀ n α x, AnalyticOnNhd ℂ
      (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated (T.seed E) j A n α x) (Metric.ball 0 (rad : ℝ)) := by
    intro n α x A hA'
    obtain ⟨p, hp⟩ := (hAll j).1 E n α x
    have hNorm : ‖A‖ < (radius E : ℝ) := by
      have := mem_ball_zero_iff.mp hA'
      exact this.trans_le (by exact_mod_cast hradE)
    have hEb : A ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (radius E) := by
      rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
      exact hNorm
    exact hp.analyticAt_of_mem hEb
  obtain ⟨hAnalytic, hMass⟩ := T.nativeVacuumAnalyticMass_of_fixedMarkBudgets j σ hσ hMarkedNorm
    hρa hCpoint Gc hpoint hUa B hB Bfix hOrdinary hCmark hRa hdamp hdamp₁ hDegree hSmall hCap E
    hInput hFix hSeedAn hC
  have hMeasured := T.nativeMeasured_of_wordBudget G j (cg := cg) hκ hρ hV X hκw.le hρw
    (hr E) hRw (hPack E) (fun z => (hAll j).1 E z.1.val _ _) (hAll j).2 hXr
  have hWind := hWindAll cg hcg ht E hN X hCardX
  exact T.twoSlotDiag_eq_retained_add_winding_of_reserves hM G j hκ hρ hcg₀
    (hcΓMin.trans hcg) hV site X rad hrad hX hMarked hSeries (jetWickAdaptedRadius_lt_pi T.native j)
    hShell hAnalytic hMass hMeasured hWind

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

