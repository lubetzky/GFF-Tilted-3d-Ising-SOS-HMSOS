-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumPinnedPair
public import TiltedIsing.Impl.Reference.SquareChartPlacementLimit
public import TiltedIsing.Impl.Reference.LatticeUnaryRows
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareReanchor
public import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
import Mathlib.Tactic

/-! # Position-space Wick rows for the shells -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The geometry of a signed row determines its differentiated covariance,
relative tree translation measure, and choice of pinned output coordinates. -/
structure NativePositionShellGeometry where
  covariance : ∀ {q : ℕ}, (Fin q → Bool) → (Fin q → Bool) →
    (Fin q → ℝ × ℝ) → (Fin q → ℝ × ℝ) →
    (Fin q → List (Fin 2)) → (Fin q → List (Fin 2)) → Matrix (Fin q) (Fin q) ℂ
  translations : ∀ k : ℕ, Measure (Fin k → ℝ × ℝ)
  reanchor : ∀ {f m : ℕ}, (Fin f ⊕ Fin m) → ((Fin f ⊕ Fin m) → ℝ × ℝ) →
    ((Fin f ⊕ Fin m) → ℝ × ℝ)
  phase : ∀ {f m : ℕ}, (Fin f ⊕ Fin m) → ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ

/-- The torus instance uses central tree displacements and the fermion
image character on the wrapped output slots. -/
@[expose] noncomputable def nativePositionShellGeometryT
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] : NativePositionShellGeometry where
  covariance := nativeOrdinaryLabelledPlacementCovariance D g j L
  translations k := Measure.pi fun _ : Fin k =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 ((packet7InitialRadius D / 2 * L) / 2))
  reanchor := referenceUV_wrapReanchor (packet7InitialRadius D / 2 * L)
  phase anchor x := referenceUV_liftSign (referenceUV_wrapImages (packet7InitialRadius D / 2 * L) anchor x)

/-- The plane instance integrates the same tree displacements over the full
plane and uses ordinary relative positions at the retained anchor. -/
@[expose] noncomputable def nativePositionShellGeometryP
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) : NativePositionShellGeometry where
  covariance := nativeSquarePlanarPlacementCovariance D g j
  translations k := Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))
  reanchor := referenceUV_reanchor
  phase _ _ := 1

/-- A proper-subset unary Wick row. The contracted pairs receive the
incoming factor and the surviving fermions receive the specified field
factor. The retained contraction already acts on arbitrary signed measures. -/
@[expose] noncomputable def nativePositionUnaryRow
    {f m q : ℕ} (geometry : NativePositionShellGeometry) (K : NativeUnarySubset f)
    (keep : Fin K.val.card → Fin f) (black white : Fin q → Fin f)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (η ζ sign : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin K.val.card ⊕ Fin m) → ℝ × ℝ) ℂ :=
  nativeJetLatticeUnaryRow K keep ζ U fun x => (η ^ q * sign) *
    (geometry.covariance χ ψ (fun i => x (.inl (black i)))
      (fun i => x (.inl (white i))) d e).det

/-- Scalar signed BBF density on an already placed history. The order of
the external Grassmann word is encoded by the Wick sign, so the coefficient
measure can be used with any receiving readout. -/
@[expose] noncomputable def nativePositionHistoryDensity
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) : ℂ :=
  (A.wickSign * (contractionHistorySign H : ℂ)) *
    contractionCovarianceProduct C H *
    ∫ v in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S A.blackVertex A.whiteVertex C v H).det

/-- The same signed history density supplies the finite-volume marked test
when multiplied by the readout of the ordered exterior word. -/
theorem referenceUV_markedDensity_eq_nativePositionHistoryDensity
    {V : Type*} [Fintype V] [LinearOrder V] {q t d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) :
    referenceUV_markedDensity A id id e C u S H =
      nativePositionHistoryDensity A C S H *
        (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e) := by
  have hC : C.submatrix id id = C := by ext; rfl
  rw [referenceUV_markedDensity, hC, map_smul]
  rfl

/-- A connected coefficient row before the outgoing Taylor trim. The fixed
placement map assigns positions to the incoming slots for each set of
tree displacements. The same covariance is used on the selected lines and
in the residual determinant. -/
@[expose] noncomputable def nativePositionConnectedHistoryRow
    {V : Type*} [Fintype V] [LinearOrder V] {X : Type*} [MeasurableSpace X]
    {q t m : ℕ}
    (geometry : NativePositionShellGeometry)
    (A : GaussianOccurrenceFamily V (q+q+t))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (anchor : Fin t ⊕ Fin m)
    (black white : X × (Fin S.toList.length → ℝ × ℝ) → Fin q → ℝ × ℝ)
    (retained : X × (Fin S.toList.length → ℝ × ℝ) → (Fin t ⊕ Fin m) → ℝ × ℝ)
    (U : VectorMeasure X ℂ) (factor : ℂ) :
    VectorMeasure ((Fin t ⊕ Fin m) → ℝ × ℝ) ℂ :=
  pinnedHistoryPushforward U (geometry.translations S.toList.length)
    (fun p => geometry.phase anchor (retained p) *
      (factor * nativePositionHistoryDensity A (geometry.covariance χ ψ (black p) (white p) d e) S H))
    (fun p => geometry.reanchor anchor (retained p))

end TiltedIsing.Impl.Reference.Packet7R1
