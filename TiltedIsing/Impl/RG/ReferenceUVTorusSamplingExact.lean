-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSamplingRow
public import TiltedIsing.Impl.RG.JetKernelSamplingMeasure
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffProjection
import Mathlib.Tactic

/-! # Exact circular sampling on the torus momentum grid -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The Fourier character of a sampled plane wave, using physical momentum. -/
@[expose] noncomputable def referenceUV_samplingCharacter (q : ℝ × ℝ) : AddChar (ℤ × ℤ) ℂ where
  toFun y := UnitAddTorus.mFourier ![y.1,y.2]
    ![(q.1/(2*Real.pi) : UnitAddCircle), (q.2/(2*Real.pi) : UnitAddCircle)]
  map_zero_eq_one' := by
    have h : (![0,0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
    simp only [Prod.fst_zero, Prod.snd_zero, h, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  map_add_eq_mul' y z := by
    have h : (![(y+z).1,(y+z).2] : Fin 2 → ℤ) = ![y.1,y.2]+![z.1,z.2] := by
      ext i
      fin_cases i <;> rfl
    exact h ▸ UnitAddTorus.mFourier_add

/-- The actual circular plateau sampler reproduces every retained
plane wave on the commensurate quotient. Its image sum uses the
wave's restriction to the period group as its boundary twist. -/
theorem referenceUV_torusSampling_planeWave
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (D : InfraredShellData) (h : ℕ) (x q : ℝ × ℝ)
    (hπ : ‖q‖ ≤ Real.pi) (hq : ‖q‖ ≤ 2*infraredScale D h) :
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
    let χ := referenceUV_samplingCharacter q
    (∑ a, referenceUV_torusTwistedSamplingRow Γ (fun b => χ b.val) k x a *
      χ (infraredTorusImageEquiv Γ (a,0))) =
        Complex.exp (Complex.I * (momentumPairing q x : ℂ)) := by
  intro k χ
  have hχ (y : ℤ × ℤ) : ‖χ y‖ = 1 := by
    change ‖UnitAddTorus.mFourier ![y.1,y.2]
      ![(q.1/(2*Real.pi) : UnitAddCircle), (q.2/(2*Real.pi) : UnitAddCircle)]‖ = 1
    rw [jetSampling_character]
    simp [Complex.norm_exp]
  have hk := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun y : ℤ × ℤ => ‖k (x-rgIntegerDisplacement y)‖)).mp (jetSampling_summable D h x)
  have hs := jetSampling_planeWave D h x q hπ
  rw [renormalizedExternalCutoff_one D h q hq, one_mul] at hs
  have he (y : Fin 2 → ℤ) : (![y 0,y 1] : Fin 2 → ℤ) = y := by ext i; fin_cases i <;> rfl
  let F (y : ℤ × ℤ) := k (x-rgIntegerDisplacement y)*χ y
  let t : UnitAddTorus (Fin 2) :=
    ![(q.1/(2*Real.pi) : UnitAddCircle), (q.2/(2*Real.pi) : UnitAddCircle)]
  have hEq : F ∘ (finTwoArrowEquiv ℤ) =
      fun y : Fin 2 → ℤ => k (x-((y 0 : ℝ),(y 1 : ℝ)))*UnitAddTorus.mFourier y t := by
    funext y
    change k (x-((y 0 : ℝ),(y 1 : ℝ)))*UnitAddTorus.mFourier ![y 0,y 1] t =
      k (x-((y 0 : ℝ),(y 1 : ℝ)))*UnitAddTorus.mFourier y t
    rw [he y]
  have hrec := ((finTwoArrowEquiv ℤ).hasSum_iff (f := F)).mp (by rw [hEq]; exact hs)
  exact referenceUV_torusTwistedSamplingRow_pair Γ χ hχ k x _ hk hrec

end TiltedIsing.Impl.RG
