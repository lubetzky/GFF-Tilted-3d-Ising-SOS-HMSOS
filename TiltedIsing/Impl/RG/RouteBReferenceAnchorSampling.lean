-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferencePoissonSummation

/-! # Sampling a product of ordered source tests at its common anchor -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

/-- For a positive-length list of position-space tests given by their spectral
symbols, the sum over their common lattice anchor equals the plane pairing.
The test symbols may already include the phases from fixed relative offsets.
The support criterion uses the total source bandwidth, allowing arbitrary
source order in the tested shell readout of the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. -/
theorem packet9RouteB_sourceAnchor_hasSum
    (f : 𝓢(ReferenceSamplingPlane, ℂ)) (fs : List (𝓢(ReferenceSamplingPlane, ℂ)))
    (R : ℝ) (hsmall : ((fs.length + 1 : ℕ) : ℝ) * R < 1)
    (hf : Function.support f ⊆ Metric.closedBall 0 R)
    (hfs : ∀ g ∈ fs, Function.support g ⊆ Metric.closedBall 0 R) :
    HasSum (fun z : Fin 2 → ℤ => referenceVertexAmplitude f fs (referenceLatticePoint z))
      (∫ x : ReferenceSamplingPlane, referenceVertexAmplitude f fs x) := by
  have hsupp := referenceVertexSpectrum_support f fs R hf hfs
  have hzero (x : Fin 2 → ℝ) (hx : ∃ i, 1 ≤ |x i|) :
      referenceVertexSpectrum f fs (WithLp.toLp 2 x) = 0 := by
    obtain ⟨i, hi⟩ := hx
    by_contra hn
    have hnorm : ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ ≤
        ((fs.length + 1 : ℕ) : ℝ) * R := by
      simpa using hsupp hn
    have hcoord : |x i| ≤ ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 x) i
    exact (not_lt_of_ge (hi.trans (hcoord.trans hnorm))) hsmall
  obtain ⟨hs, heq⟩ := referenceSampling_poisson (referenceVertexSpectrum f fs) hzero
  simpa only [referenceVertexAmplitude_eq_fourier] using hs.hasSum_iff.mpr heq

end TiltedIsing.Impl.RG.Weak51
