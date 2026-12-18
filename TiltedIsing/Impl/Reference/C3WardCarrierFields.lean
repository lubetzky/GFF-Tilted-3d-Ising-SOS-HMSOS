-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCarrierGaussian
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import Mathlib.Tactic

/-! # The active C.3 field labels in the original Ward units

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The finite field transport keeps the
antiperiodic mode and chirality, with one factor of Δ⁻¹/⁴ per generator.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardFieldMap_bare_generator {m n : ℕ}
    (A : Fin m → Option (Fin n)) (a : ℂ) (i : Fin m) (j : Fin n)
    (h : A i = some j) (p : Bool) :
    let M i k := if A i = some k then a else 0
    ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap M M)
      (gmt20NativeUVBareColourMap m (phi p i)) =
      a • (if p then psiW j else psiB j) := by
  intro M
  rw [bareColourMap_phi]
  cases p
  · change ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap M M)
      (ExteriorAlgebra.ι ℂ (blackVector i)) = a • ExteriorAlgebra.ι ℂ (blackVector j)
    rw [ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_black]
    simp only [M, h, Option.some.injEq, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, map_smul]
  · change ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap M M)
      (ExteriorAlgebra.ι ℂ (whiteVector i)) = a • ExteriorAlgebra.ι ℂ (whiteVector j)
    rw [ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_white]
    simp only [M, h, Option.some.injEq, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, map_smul]

/-- Each native field at an active mode becomes the corresponding
canonical Ward generator with its own colour and the common field scale. -/
theorem packet7C3WardCarrierFieldMap_phiMode
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
    (N : ℕ) (p : Bool)
    (n : ReferenceLatticeRetainedMode G.shell.referenceLatticeProfile (L • 1) hB N)
    (ω : ℤˣ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let E := referenceLatticeCarrierFieldModeEquiv D
    let b := gmt20NativeUVRadius N
    let j := E (decide (ω = 1), n)
    ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)
        (gmt20NativeUVBareColourMap (irDim b L) (phiMode b L p n.val ω)) =
      (Real.sqrt P.sqrtDisc : ℂ)⁻¹ • (if p then psiW j else psiB j) := by
  classical
  intro P D E b j
  have hn : n.val ∈ irModes b L :=
    ((packet7C3WardActiveMode_mem_irModes G hχ L hL N n.val).mp n.property).1
  let i := irEquiv b L (⟨n.val,hn⟩,ω)
  have hi : packet7C3WardCarrierAddress G L hB N i = some j := by
    have hmem : n.val ∈ D.modes := n.property
    simp only [packet7C3WardCarrierAddress, i, b, Equiv.symm_apply_apply]
    change (if h : n.val ∈ D.modes then some (E (decide (ω = 1), ⟨n.val, h⟩))
      else none) = some j
    rw [dite_eq_left hmem]
    rfl
  rw [phiMode, dite_eq_left hn]
  exact wardFieldMap_bare_generator _ ((Real.sqrt P.sqrtDisc : ℂ)⁻¹) i j hi p

end TiltedIsing.Impl.Reference
