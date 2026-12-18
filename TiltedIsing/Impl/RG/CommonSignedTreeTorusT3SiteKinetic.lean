-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteEmission
import TiltedIsing.Impl.Grassmann.Relabel

/-! # The signed kinetic insertion in the same ordered quotient site basis -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The native black slot followed by the native white slot of a
quadratic insertion. -/
@[expose] def physicalT3KineticModeWord {d : ℕ} (i j : Fin d) : Fin 2 → Fin (2 * d) :=
  ![colorSumEquiv d (.inl i), colorSumEquiv d (.inr j)]

/-- Absolute receiving sites of this kinetic occurrence. -/
@[expose] noncomputable def physicalT3KineticSiteWord {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (i j : Fin G.modes) (x : Fin 2 → Q[T]) :
    Fin 2 → JetLeg × Q[T] :=
  fun b => ((physicalT3AssignedSlotLabel G (physicalT3KineticModeWord i j b),
    JetMultiIndex.zero), x b)

private theorem pair_eq_modeWord {d : ℕ} (i j : Fin d) :
    pair i j = ExteriorAlgebra.ιMulti ℂ 2
      (fun b => Pi.single (physicalT3KineticModeWord i j b) (1 : ℂ)) := by
  simp [physicalT3KineticModeWord, pair, psiB, psiW, colorSumEquiv_inl, colorSumEquiv_inr,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]
  rfl

/-- The ordered kinetic word uses the original matrix coefficient
and the charged inverse Fourier matrix element of each slot. This
word is already in the incoming site basis. -/
theorem physicalT3Kinetic_eq_siteWordSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (K : Matrix (Fin G.modes) (Fin G.modes) ℂ) :
    bilinearForm G.modes K =
      ∑ i, ∑ j, ∑ x : Fin 2 → Q[T],
        (K i j * ∏ b, physicalT3AssignedSlotSiteCoefficient G (physicalT3KineticModeWord i j b) (x b)) •
          ExteriorAlgebra.ιMulti ℂ 2
            (physicalT3SiteGenerator G A ∘ physicalT3KineticSiteWord G i j x) := by
  unfold bilinearForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_eq_modeWord, physicalT3AssignedWord_eq_siteSum G A, Finset.smul_sum]
  simp only [smul_smul, physicalT3KineticSiteWord, Function.comp_def]

private theorem preparation_preserves_pair {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ) (z : ℂ) (i j : Fin G.modes) :
    ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z) (pair i j) =
      ((if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) ^ 2 : ℂ) • pair i j := by
  by_cases hk : k = 0
  · simp [physicalT3PreparationFieldMap, hk]
  · have hb (s : ℂ) : diracScalarGeneratorMap s id id (blackVector i) = s • blackVector i := by
      simp [diracScalarGeneratorMap]
    have hw (s : ℂ) : diracScalarGeneratorMap s id id (whiteVector j) = s • whiteVector j := by
      simp [diracScalarGeneratorMap]
    simp only [physicalT3PreparationFieldMap, ite_eq_right hk, pair, psiB, psiW, map_mul,
      ExteriorAlgebra.map_apply_ι]
    change ExteriorAlgebra.ι ℂ (diracScalarGeneratorMap _ id id (blackVector i)) *
        ExteriorAlgebra.ι ℂ (diracScalarGeneratorMap _ id id (whiteVector j)) = _
    rw [hb, hw, map_smul, map_smul, smul_mul_smul_comm, ← sq]
    rfl

/-- The kinetic insertion in the first and all later incoming units,
after the one field conversion. The signed matrix is passed unchanged
to the Fourier expansion apart from that conversion. -/
theorem physicalT3PreparationFieldMap_bilinear_eq_siteWordSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (K : Matrix (Fin G.modes) (Fin G.modes) ℂ) :
    let s : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
    ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z) (bilinearForm G.modes K) =
      ∑ i, ∑ j, ∑ x : Fin 2 → Q[T],
        ((s ^ 2 * K i j) * ∏ b,
          physicalT3AssignedSlotSiteCoefficient G (physicalT3KineticModeWord i j b) (x b)) •
          ExteriorAlgebra.ιMulti ℂ 2
            (physicalT3SiteGenerator G A ∘ physicalT3KineticSiteWord G i j x) := by
  intro s
  calc
    _ = bilinearForm G.modes ((s ^ 2) • K) := by
      simp only [s, bilinearForm, map_sum, map_smul, preparation_preserves_pair, smul_smul,
        Matrix.smul_apply, smul_eq_mul, mul_comm (s ^ 2)]
    _ = _ := physicalT3Kinetic_eq_siteWordSum G A ((s ^ 2) • K)

end TiltedIsing.Impl.RG.Packet3

