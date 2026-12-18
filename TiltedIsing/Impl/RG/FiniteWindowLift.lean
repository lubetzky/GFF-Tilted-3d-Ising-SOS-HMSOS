-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteCutoffTelescope
public import TiltedIsing.Impl.RG.FiniteCutoffModeRestriction
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
public import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusSelections
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
public import TiltedIsing.Impl.RG.TruncatedExpectationConnected
import Mathlib.Tactic

/-! # Finite-window lift: statement

This module formalizes the finite-window lift as new sibling definitions. Source: Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`].
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped BigOperators MvPowerSeries

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The physical torus and UV cutoff whose own kernels feed one finite-window history. -/
structure Window where
  D : AdaptedInfraredCutoffData
  L : ℝ
  pos : 0 < L
  M : ℕ

instance instWindowPositive (w : Window) : Fact (0 < w.L) := ⟨w.pos⟩

abbrev Slots (f q : ℕ) := Fin f ⊕ Fin q
abbrev Pos (f q : ℕ) := Slots f q → ℝ × ℝ
abbrev VM (f q : ℕ) := VectorMeasure (Pos f q) ℂ

/-- The signed finite torus coefficient and its candidate plane lift at one ordered order.
Compatibility is the statement `referenceUV_wrappedCoefficientReanchor w.L o K.plane = K.torus`; the bare carrier does not assert that identity. -/
structure Lift (f q : ℕ) where
  torus : VM f q
  plane : VM f q

/-- The actual finite-window native covariance kernel in adapted position coordinates. -/
@[expose] noncomputable def nativeLine (w : Window) (b : Bool) (x : ℝ × ℝ) : ℂ :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let χ := packet7C3UVProfile
  let d := gmt20NativeUVRadius (w.M : ℤ)
  (w.L : ℂ)⁻¹ ^ 4 * ∑ i : Fin (irDim d w.L),
    let a := (irEquiv d w.L).symm i
    if decide (a.2 = 1) = b ∧ χ.cutoff P w.L (w.M : ℤ) a.1.1 ≠ 0 then
      gmt20NativeUVCovariance P χ c w.L (w.M : ℤ) i *
        Complex.exp (-Complex.I * (dot (adaptedMode w.L a.1.1) x : ℂ))
    else 0

/-- One ordered finite-torus coefficient measure, including the selected-log coefficient and its
two factorials (Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
@[expose] noncomputable def ordered (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q) : VM f q :=
  let P := packet7C3Parameters w.D
  let χ := packet7C3UVProfile
  let v := referenceUV_gaussianTorusPotential w.L
  (((-(P.Z : ℂ)⁻¹)^q) / ((r.factorial : ℂ) * q.factorial)) •
    ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord η s = β),
      let a := referenceUV_bareSelectedCoefficient w.L v η s o
      let F := fun x =>
        let C := Matrix.of fun i k => if a.blackChirality i = a.whiteChirality k then
          nativeLine w (a.blackChirality i) (a.blackPosition x i - a.whitePosition x k) else 0
        (monomialBasis a.probeSize).coord a.monomial
          ((MvPowerSeries.coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))))
            (referenceUV_finiteLog (r+q) (referenceUV_gaussianPartitionSeries C
              (a.occurrences.insertion
                (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))
              (a.occurrences.insertion_parityMap _ a.evenWords) - 1)) :
              Grassmann.Algebra.even a.probeSize) : Grassmann.Algebra a.probeSize)
      (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
        (referenceUV_reanchor o ∘ a.positions)

/-- The finite set of image assignments considered when pinning one output site. -/
@[expose] noncomputable def images {f q : ℕ} (o : Slots f q) :=
  let n : ℤ := f + q
  let b := Finset.Icc (-n) n
  (Fintype.piFinset fun _ : Slots f q => b ×ˢ b).filter fun a => a o = 0

/-- Move a planar configuration by a selected lattice image. -/
@[expose] def moved {f q : ℕ} (L : ℝ) (a : Slots f q → ℤ × ℤ) (x : Pos f q) : Pos f q :=
  fun i => x i + referenceUV_imageDisplacement L (a i)

/-- The length of a spanning-tree image configuration. -/
@[expose] noncomputable def cost {f q : ℕ}
    (T : Finset (ForestPair (Fin (f+q)))) (x : Pos f q) : ℝ :=
  let y := x ∘ finSumFinEquiv.symm
  ∑ e ∈ T, Real.sqrt (planeNorm (y e.val.1 - y e.val.2))

/-- All image assignments attaining a least spanning-tree cost. -/
@[expose] noncomputable def best {f q : ℕ} (L : ℝ) (o : Slots f q) (x : Pos f q) :=
  let ts := wickSpanningTrees (V := Fin (f+q))
  (images o).filter fun a => ∃ t ∈ ts, ∀ b ∈ images o, ∀ u ∈ ts,
    cost t (moved L a x) ≤ cost u (moved L b x)

/-- Average the signed pushforwards of a coefficient over all minimizing image assignments. -/
@[expose] noncomputable def treeLift {f q : ℕ} (L : ℝ) (o : Slots f q) (μ : VM f q) : VM f q :=
  ∑ a ∈ images o, (μ.withDensity (fun x => if a ∈ best L o x then
    referenceUV_liftSign a / ((best L o x).card : ℂ) else 0)
    (ContinuousLinearMap.mul ℝ ℂ)).map (moved L a)

/-- Symmetrize the finite torus measure and average its signed tree lift.  This is the deterministic
candidate construction; the wrapped equality, including collisions and symmetry, is a later proof
obligation rather than a field of a freely chosen input. -/
@[expose] noncomputable def lift (w : Window) (r : ℕ) {f q : ℕ} (η : Fin q → Bool)
    (β : Fin f → Bool × Bool) (o : Slots f q) : Lift f q :=
  let T := fun η β k => referenceUV_wrappedCoefficientReanchor w.L k (ordered w r η β k)
  ⟨referenceUV_symmetrizeCoefficient T η β o,
   referenceUV_symmetrizeCoefficient (fun η β j => ((f+q : ℕ) : ℂ)⁻¹ •
     ∑ k : Slots f q, (treeLift w.L k (T η β k)).map (referenceUV_reanchor j)) η β o⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
