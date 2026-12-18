-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftSum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedInputMass

/-! # Zero-source slots use the existing pinned bulk mass -/

public section

namespace TiltedIsing.Impl.RG

/-- Adding an empty source tuple leaves the ordinary fermion diameter. -/
theorem planarTupleDiameter_empty_sources {n : ℕ} (e : Fin 0 → ℤ × ℤ)
    (x : Fin n → ℤ × ℤ) :
    planarTupleDiameter (Sum.elim e x) = jetPositionDiameter x := by
  rw [planarTupleDiameter_sum_elim_eq_diam, jetKernelOneStep_diameter_eq_range]
  have he : Set.range (fun j : Fin 0 => rgIntegerDisplacement (e j)) = ∅ := by simp
  rw [he, Set.empty_union]

/-- Translating the occurrence positions changes the bulk child only by
unit phases. Its weighted mass at each anchor is the original pinned mass. -/
theorem JetKernelOneStepColorDatum.liftedInput_weighted_norm_at_anchor
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : Fin r → JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (i : Fin r)
    (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) (t : ℤ × ℤ) (e : Fin 0 → ℤ × ℤ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim e (fun j => x j + t)))) *
      ‖d.liftedInput V τ ρ s i α (fun j => x j + t)‖ =
      (s ^ 2)⁻¹ * jetPositionWeight κ s x * ‖d.liftedInput V τ ρ s i α x‖ := by
  intro τ
  rw [planarTupleDiameter_empty_sources, jetPositionDiameter_translate,
    d.liftedInput_translate V θ ρ s i α x t]
  rfl

end TiltedIsing.Impl.RG
