-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumForest
public import TiltedIsing.Impl.RG.CommonSignedTreeStepLattice
import TiltedIsing.Impl.RG.DiracParityWickGraphs
import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction

/-! # Connected matchings of a complete Route B vacuum row -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open Packet3

/-- At a fixed placement the signed vacuum forest equals the finite sum
over connected Wick matchings. The original ordered and masked child
product is common to the matchings, and the vacuum has no exterior factor. -/
theorem sourceRGVacuumForestRow_eq_connectedMatchings
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (K : Fin (r + 1) → SourceRGRawKernel)
    (z : Fin (vacuumPairs d + vacuumPairs d) → JetLeg × (ℤ × ℤ)) :
    let A := d.family
    let C := jetKernelOneStepCovariance g.value z
    sourceRGVacuumForestRow g d K z =
      jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A d.mask K)
        (jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
          (fun i => (Fin.cast d.vacuum i).elim0)) *
        (A.wickSign * ∑ σ : Equiv.Perm (Fin (vacuumPairs d)),
          if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
            gaussianMomentCoefficient C σ else 0) := by
  classical
  intro A C
  have heven (i : Fin (r + 1)) : Even (A.words i).length := d.length i ▸ d.even i
  have hscalar (n : ℕ) (hn : n = 0) (c : ℂ) : (monomialBasis n).coord
      (renormalizedExternalMonomial n)
      (c • ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n)) = c := by
    subst n
    rw [ExteriorAlgebra.ιMulti_zero_apply, map_smul]
    simp [renormalizedExternalMonomial, ← monomialBasis_empty]
  unfold sourceRGVacuumForestRow
  rw [← renormalizedVertexCumulant_eq_forest A heven C]
  unfold renormalizedVertexCumulant
  rw [diracBerezinCumulant_wick_graph_sum A _ _ _ C heven]
  rw [Matrix.submatrix_id_id, hscalar _ d.vacuum]
  rfl

end TiltedIsing.Impl.RG
