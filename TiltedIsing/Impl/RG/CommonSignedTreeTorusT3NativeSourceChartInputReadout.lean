-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridPhase
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorInput
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport

/-! # Absolute chart input on the physical grid

The incoming marked word uses the same characters and divisor as the
periodized sourced rows of the one-shell comparison.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Recover the phased site-word coefficient from the absolute chart
periodization, with the input factorial paid once. -/
theorem GridModes.sourceWordRow_eq_planarSourcedPeriodization
    {d : ℕ} (F : GridModes d) (K : Raw) :
    letI := F.sites
    ∀ w : HmsosSampledShellAbsoluteWord F.period d,
    let n := 2 * w.1.val
    let a := fun i : Fin (n + 2) => (w.2 (Fin.cast (by omega) i)).1
    let x := fun i : Fin (n + 2) => (w.2 (Fin.cast (by omega) i)).2
    let χ := canonicalLegCharacter F.twist
    let U := planarSourcedPeriodization F.period
      (fun _ b j => (χ (b j)).compAddMonoidHom F.period.subtype) (fun n => K (n + 2))
    F.sourceWordRow K w =
      ((n + 2).factorial : ℂ)⁻¹ *
        ((∏ j, χ (a j) (infraredTorusImageEquiv F.period (x j, 0))) * U n a x) := by
  let _ := F.sites
  intro w n a x χ U
  have hχ (l : JetLeg) :
      (χ l).compAddMonoidHom F.period.subtype = F.legBoundaryCharacter l.1 := rfl
  have hg (l : JetLeg) (z : Q[F.period]) :
      χ l (infraredTorusImageEquiv F.period (z, 0)) =
        finiteVolumeBBFLegGauge F.period F.twist l.1 z := by
    rw [F.canonicalLegCharacter_image]
    simp
  have htransport (len : ℕ) (h : n + 2 = len) (v : Fin len → JetLeg × Q[F.period]) :
      (len.factorial : ℂ)⁻¹ *
        (finiteVolumeRelativePeriodization F.period
          (fun i => F.legBoundaryCharacter (v i).1.1) (K len (fun i => (v i).1))
          (fun i => (v i).2) * ∏ i, finiteVolumeBBFLegGauge F.period F.twist (v i).1.1 (v i).2) =
      ((n + 2).factorial : ℂ)⁻¹ *
        ((∏ i : Fin (n + 2), χ (v (Fin.cast h i)).1
          (infraredTorusImageEquiv F.period ((v (Fin.cast h i)).2, 0))) *
          U n (fun i => (v (Fin.cast h i)).1) (fun i => (v (Fin.cast h i)).2)) := by
    subst len
    simp only [U, planarSourcedPeriodization, hχ, hg, Fin.cast_refl, id_eq]
    ring
  exact htransport _ (by dsimp [n]; omega) w.2

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Restore the unit factors of the absolute input on one colour sector.
The decoded coefficient already has the absolute leg phases. -/
theorem sourcedBBFRescaledInput_eq_scaled_physical
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : SourcedJetChart Γ) (n : ℕ) (heven : Even (n + 2))
    (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    sourcedBBFRescaledInput Γ e κ s u n b α x =
      ((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ) *
        (s : ℂ) ^ jetWordOrder α *
          (if jetKernelOneStepWordColorMask b α then sourcedJetChartDecode Γ e 2 κ ρ s u n α x
            else 0) := by
  let f := n + 2
  let W := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x)))
  let P : ℝ := ρ ^ f * (Real.sqrt s) ^ f
  let i : SourcedJetIndex Γ := ⟨n, α, x⟩
  have hnorm : ‖(P : ℂ)‖ = P := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    dsimp [P]
    positivity
  have hpow := jetKernelOneStep_input_engineering f heven ρ s hρ hs
  rw [show ((ρ ^ f * (Real.sqrt s) ^ f : ℝ) : ℂ) = (P : ℂ) from rfl, hnorm] at hpow
  have hpow' : (s ^ 2)⁻¹ * P = ρ ^ f * s ^ (((n : ℝ) + 2) / 2 - 2) := by
    simpa only [f, Nat.cast_add, Nat.cast_ofNat] using hpow
  have hweight : (s ^ 2 * (f.factorial : ℝ) / W) *
      sourcedJetChartWeight Γ e 2 κ ρ s i = P * s ^ jetWordOrder α := by
    change (s ^ 2 * (f.factorial : ℝ) / W) *
      ((ρ ^ f * s ^ (((n : ℝ) + 2) / 2 - 2) / (f.factorial : ℝ)) *
        (s ^ jetWordOrder α * W)) = _
    rw [← hpow']
    field_simp [show W ≠ 0 from (Real.exp_pos _).ne']
  have hweight' :
      (((s ^ 2 * (f.factorial : ℝ) / W : ℝ) : ℂ)) *
        (sourcedJetChartWeight Γ e 2 κ ρ s i : ℂ) =
        (P : ℂ) * (s : ℂ) ^ jetWordOrder α := by exact_mod_cast hweight
  have hw : (sourcedJetChartWeight Γ e 2 κ ρ s i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sourcedJetChartWeight_pos Γ e 2 κ ρ s hρ hs i).ne'
  simp only [sourcedBBFRescaledInput, sourcedJetChartDecode]
  split_ifs
  · rw [show (P : ℂ) * (s : ℂ) ^ jetWordOrder α = _ from hweight'.symm]
    let A : ℂ := ((s ^ 2 * (f.factorial : ℝ) / W : ℝ) : ℂ)
    let w : ℂ := sourcedJetChartWeight Γ e 2 κ ρ s i
    change A * u i = (A * w) * (u i / w)
    field_simp [show w ≠ 0 from hw]
  · simp

end TiltedIsing.Impl.RG
