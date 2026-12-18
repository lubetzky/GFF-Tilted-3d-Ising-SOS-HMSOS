-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellPlanarHistoryTest

/-! # The planar tested density in the unfolded translation coordinates -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Shift each complete incoming tuple once, so every occurrence moves
with its owner. The fixed signed output test sees the translated retained slots. -/
theorem nativeUVC3ShellPlanarHistoryTest_shift
    {b q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (b+1)))) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (χ ψ : Fin q → Bool)
    (f g : Fin (b+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (ho : ∀ k, a.owner k = (pick k).1)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (z : Fin (b+1) → ℝ × ℝ) :
    let p (k : Fin (q+q+n)) := v (pick k).1 (.inl (pick k).2) + z (a.owner k)
    let x (i : Fin q) := p (Fin.castAdd n (Fin.castAdd q i))
    let y (i : Fin q) := p (Fin.castAdd n (Fin.natAdd q i))
    let out : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i : Fin n => p (Fin.natAdd (q+q) i)) Fin.elim0
    let P := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-u)) χ ψ x y
    let s := (a.wickSign * (contractionHistorySign H : ℂ)) *
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)
    nativeUVC3ShellPlanarHistoryTest a e u S H L h χ ψ f g pick j F (fun i k => v i k + z i) =
      s * nativeUVC3TestedMixedHistory a S H L j F out P P := by
  intro p x y out P s
  simp only [nativeUVC3ShellPlanarHistoryTest, x, y, out, P, p, ho, s]

end TiltedIsing.Impl.Reference
