-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SourceTransportComparison

/-! # Annular comparison from its finite-cutoff suppliers

The finite-cutoff field below is the combined telescope/Block A, majorant,
and pair-on-band output. The existing converter invokes the nested-zero theorem.
-/

@[expose] public section

open Filter MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The named finite-cutoff output produces the comparison on the same
law and response; the existing conversion applies the limit. -/
theorem packet9_largeScaleComparison_of_namedFiniteCutoffFields
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (hS₀ : S₀ ∈ K)
    (V₀ : ℝ) (hV₀ : 1 ≤ V₀)
    (hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0)
    (hFiniteCutoff : ∀ (c : Fin 3 → Bool → ℂ) (g : ℂ),
      Packet9FiniteCutoffSignedDensity ν B P χ
        (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g) :
    Packet9AnnularLargeScaleComparisonInput ν B := by
  have hP213 := packet9_largeScaleComparison_of_finiteCutoffSignedDensity ν B P
    hP hδ hw χ K hK hvol
  obtain ⟨ε, hε, hAt⟩ := hP213
  have hzero : (0 : ℂ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  exact hAt (fun _ => S₀) (fun _ => hS₀) (fun _ => V₀) (fun _ => hV₀)
    (fun _ => hB₀) (fun _ _ => 0) 0 hzero (hFiniteCutoff (fun _ _ => 0) 0)

#print Packet9FiniteCutoffSignedDensity
#print Packet9AnnularLargeScaleComparisonInput
#print packet9_largeScaleComparison_of_namedFiniteCutoffFields

end TiltedIsing.Impl.RG.Weak51
