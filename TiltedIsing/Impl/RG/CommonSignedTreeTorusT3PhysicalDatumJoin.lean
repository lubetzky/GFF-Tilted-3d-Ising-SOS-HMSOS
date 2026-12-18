-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CutoffPreparedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeCutoffSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOuter
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CutoffSignedJoin

/-! # Joining the finite physical prefix bindings at a native datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- P-3b at a fixed depth on the plane side. The independent input `V`
is the truncation of the selected member's physical prepared prefix, with
the same correction, formal orders, internal windows and Taylor trims.
The equality concerns raw ordered coefficients prior to the upper contraction. -/
@[expose] def PhysicalT3PlanePreparedBinding
    (D : KernelChart) (F : PhysicalT3PlanePrefixCutoff) (H : (j : ℕ) → Hist j)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p)
    (outer : SourceWord → Raw) (k : ℕ) (V : SourceWord → Raw) : Prop :=
  ∀ w n a x, physicalT3PlanePrepared D F H l gc outer k w n a x = V w n a x

/-- Finite signed comparison at a common native production datum,
including the second contraction at depth one. S-10 identifies the
masked torus children. P-3b identifies the nested plane preparation
with the independently truncated physical input. Both covariances use
the same physical chart and shell history. The short equivalence acts
on addresses in the supplied geometric classes. -/
theorem physicalT3FiniteDatumSub_eq_classSums_of_S10_and_P3b_and_shortEquiv
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (D₀ : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (weights : LiquidHoneycombWeights)
    {nSite dSite : ℕ} (C : Matrix (Fin nSite) (Fin nSite) ℂ)
    (loc : HexVertex → Fin nSite) (emit : GeneratorSpace nSite →ₗ[ℂ] GeneratorSpace dSite)
    (A : Finset TorusFirstTreesPlanarInput) (orders : Finset ℕ) (sites : ℕ ≃ HexCoord)
    (O : AdaptedInfraredCutoffData) (F : PhysicalT3PlanePrefixCutoff) (H : (j : ℕ) → Hist j)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (J : JetKernel O.shell.p) (gc : JetKernelOneStepPairingData O.shell.p)
    (k : ℕ) (Vplane : SourceWord → Raw)
    (hP3b : PhysicalT3PlanePreparedBinding (physicalKernelChart O false) F H l gc
      (physicalT3PlaneOuterRaw J sites orders (physicalT3PlaneOuterOrder D₀ β ξ weights C loc emit A))
      k Vplane)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    {m : ℕ} (source : Fin (m+1) → CoefficientRgEdge) (image : Fin m → rgPeriodLattice T.basis)
    (S : Finset (Fin (q + q) → JetLeg × Q[T]))
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg × Q[T]) → Prop)
    (K : SourceWord → PhysicalT3AbsoluteQuotientWord Γ[T] → ℂ)
    (Fibre : SourceWord → PhysicalT3AbsoluteQuotientWord Γ[T] → Type*)
    [∀ w v, Fintype (Fibre w v)] (amplitude : ∀ w v, Fibre w v → ℂ)
    (hS10 : PhysicalT3PreparedQuotientBinding K Fibre amplitude)
    (α : Fin n → JetLeg) (x : Fin n → Q[T]) (xPlane : Fin n → Pt)
    (maskPlane : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop) :
    let D := physicalKernelChart O false
    let g := physicalTorusPairing Γ[T] (G.flavorTwist O) O k (H k)
    let word := List.ofFn source
    let planeWord := List.ofFn (vacuumLiftedSourceEdge T source image)
    let Splane := (F.shell k).internal q
    let gPlane := (D.pair (H k)).value
    let upper := physicalT3PlaneOuterOrderRows D₀ β ξ weights C loc emit A
    let R := physicalT3PlanePreparedRows D F H l gc (physicalT3PlaneOuterRawRows J sites orders upper) k
    let plane := physicalT3PlaneVertexRows a planeWord Splane maskPlane gPlane (fun _ => R) α xPlane
    let child := physicalT3PreparedChildWordAt Γ[T] a word S α x
    let N := Σ p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ[T] S),
      (i : Fin (s + 1)) → {h : Fibre (subword word p.1 i) (child p i) // mask i (child p i).2}
    let value (row : N) :=
      let p := row.1
      let p' := physicalT3QuotientProductionEquiv Γ[T] a word S p
      (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g p'.2.2.1.val)
          p.2.2.2.1.val p.2.2.2.2.val) *
        ∏ i, amplitude (subword word p.1 i) (child p i) (row.2 i).val
    letI planeFinite : Fintype plane.Index := plane.finite
    ∀ (lengthN : N → Option ℝ) (lengthP : plane.Index → Option ℝ)
      (short : {p // physicalT3TorusClass T (lengthN p) = .matchedShort} ≃
        {p // physicalT3PlaneClass T (lengthP p) = .matchedShort}),
    physicalT3FiniteQuotientContraction Γ[T] a word S g
        (fun i w v => if mask i v then K w ⟨(a.words i).length,v⟩ else 0) α x -
        physicalT3PlaneFiniteVertex a planeWord Splane maskPlane gPlane (fun _ => Vplane) α xPlane =
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .matchedShort},
        (value p.val - plane.amplitude (short p).val)) +
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .longTorus}, value p.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .longPlane}, plane.amplitude p.val) +
      (∑ p : {p // physicalT3TorusClass T (lengthN p) = .firstExceptional}, value p.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .omitted}, plane.amplitude p.val) := by
  intro D g word planeWord Splane gPlane upper R plane child N value lengthN lengthP short
  have hOuter := physicalT3PlaneOuterRawRows_total_of_orderTotals J sites orders
    (physicalT3PlaneOuterOrder D₀ β ξ weights C loc emit A) upper
    (physicalT3PlaneOuterOrderRows_total D₀ β ξ weights C loc emit A)
  have hPlane : plane.total =
      physicalT3PlaneFiniteVertex a planeWord Splane maskPlane gPlane (fun _ => Vplane) α xPlane := by
    apply physicalT3PlaneVertexRows_total_of_childTotals a heven
    intro i w d b y
    exact (physicalT3PlanePreparedRows_total_of_outerTotals D F H l gc _ _ hOuter k w d b y).trans
      (hP3b w d b y)
  rw [← hPlane]
  exact physicalT3FiniteQuotientSub_eq_classSums_of_preparedBinding_and_shortEquiv
    Γ[T] a heven word S g mask K Fibre amplitude hS10 α x plane lengthN lengthP short

end TiltedIsing.Impl.RG.Packet3

