-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Finite-mode sampling and reassembly with the vacuum scalar

The spatial recursion uses full kernels.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3
open Classical Lozenge Filter Topology Grassmann
open scoped BigOperators ENNReal

noncomputable section

variable (D : KernelChart)

abbrev ExteriorMap (n m : ℕ) := GeneratorSpace n →ₗ[ℂ] GeneratorSpace m
def finiteOutput {n m d} (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : ExteriorMap n m) (ψ : ExteriorMap n d) (V : Algebra n) :=
  let Z := finiteVolumeShellMoment C ξ ψ (IsNilpotent.exp V)
  let v := grassmannScalarPart d Z
  (finiteVolumeConnectedInteraction (v⁻¹ • Z), v)

structure GridModes (n : ℕ) where
  period : AddSubgroup Pt
  [sites : Fintype (Pt ⧸ period)]
  twist : Fin 2 → AddChar Pt ℂ
  unitary : ∀ w z, ‖twist w z‖ = 1
  index : Fin n ≃ FiniteVolumeBBFGrid period
  chart : AdaptedInfraredCutoffData
attribute [local instance] GridModes.sites
def GridModes.slow {n} (F : GridModes n) (j : ℕ) :=
  finiteVolumeAdaptedActiveModes F.chart j
    (fun i => finiteVolumeBBFGridMomentum F.period F.twist (F.index i))
def GridModes.bulk {n p} (F : GridModes n) (j : ℕ) (K : JetKernel p) : Algebra n :=
  ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j))
    (jetFiniteModePolynomial (M:=Fin 4 × AddChar (Pt ⧸ F.period) ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a.1,a.2))
      (fun a => finiteVolumeBBFGridField F.period F.index a.1 a.2)
      (fun k => (Fintype.card (Pt ⧸ F.period) : ℂ) / ((k+2).factorial : ℂ)) K)
def GridModes.source {n} (F : GridModes n) (j : ℕ) (K : Raw) : Algebra n :=
  let M := Fin 4 × AddChar (Pt ⧸ F.period) ℂ
  let q := fun a : M => finiteVolumeBBFGridMomentum F.period F.twist (infraredLabelFlavor a.1,a.2)
  let ψ := fun a : M => finiteVolumeBBFGridField F.period F.index a.1 a.2
  ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j))
    (∑ k ∈ Finset.range (2*n), ∑ a : Fin (k+2) → M,
      ((((k+2).factorial : ℂ)⁻¹ * ∑ m : Fin (k+2) → JetMultiIndex,
        (∑' x, K (k+2) (fun i => ((a i).1,m i)) x *
          jetSymbolPhase (Prod.fst ∘ a) (q ∘ a) x) * jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)) •
        ExteriorAlgebra.ιMulti ℂ (k+2) (ψ ∘ a)))
def GridModes.sourceValue {n} (F : GridModes n) (m j : ℕ) (S : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource S) (U : SourceWord → Raw) : Algebra n :=
  ∑ b : Finset (Fin (2*n)),
    (∑ k ∈ Finset.range m, ∑ e : Fin (k+1) → S, (∏ i, A (e i)) *
      ∑' v : (i : Fin k) → {a : CoefficientRgEdge //
        a.2 = (e i.succ).val.2 ∧ anchor a - anchor (e i.succ).val ∈ F.period},
        (monomialBasis n).coord b (F.source j (U ((e 0).val :: List.ofFn (fun i => (v i).val))))) •
          (monomialBasis n) b
/-- Finite torus successor returning `D.advance`, the full-slope recursion.
A physical torus successor must use the same reference prefix as `referenceAdvance`.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
def GridModes.advance {n} (F : GridModes n) (m : ℕ) {j} (u : KernelState D j) (v : JetFlowLocalVector)
    (R : PosWord → Raw) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource S) (δ : Algebra n) :=
  let U := D.sourceInput u R l
  let B := D.step u.1 u.2
  let C := finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult j u.1)
  let a := (1 + KernelChart.z u.1) ^ (-(1/2 : ℂ))
  let before := F.bulk j (D.input u.1 u.2) + F.sourceValue m j S A U +
    ExteriorAlgebra.map (diracScalarGeneratorMap a id id) δ
  let Z := finiteOutput C LinearMap.id (finiteVolumeActiveModeProjection (F.slow (j+1))) before
  (D.advance u v, Z.1 - (F.bulk (j+1) B + F.sourceValue m (j+1) S A (orderedField (D.pair u.1) U)), Z.2)
/-- Finite torus defects propagated by the full-slope recursion `D.advance`.
A physical torus successor must use the same reference prefix as `referenceAdvance`.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
def GridModes.defects {n} (F : GridModes n) (m : ℕ) (V : JetKernel D.p) (v : ℕ → JetFlowLocalVector)
    (R₀ : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource S) (actual₀ : Algebra n) :
    ℕ → Algebra n
  | 0 => actual₀ - (F.bulk 0 V + F.sourceValue m 0 S A (fun e => match e with
      | [] => V.value | i::is => R₀ (i,is)))
  | j+1 =>
    let u := D.generated V v
    (GridModes.advance D F m (u j) (v (j+1)) (D.sourcePrefix u R₀ l j) (l j) A
      (defects F m V v R₀ l A actual₀ j)).2.1

/-- Ordered defect readout along the full-slope recursion `D.advance`.
A physical torus successor must use the same reference prefix as `referenceAdvance`.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
def GridModes.orderedDefect {n} (F : GridModes n) (V : JetKernel D.p) (v : ℕ → JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (actual : CoefficientRgFiniteSource S → Algebra n)
    {m} (e : Fin m → S) (j : ℕ) (b : Finset (Fin (2*n))) :=
  coefficientRgSourceTaylorReadout (fun A => (monomialBasis n).coord b
    (GridModes.defects D F m V v R l A (actual A) j)) e
/-- Ordered scalar readout along the full-slope recursion `D.advance`.
A physical torus successor must use the same reference prefix as `referenceAdvance`.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
def GridModes.orderedScalar {n} (F : GridModes n) (V : JetKernel D.p) (v : ℕ → JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (actual : CoefficientRgFiniteSource S → Algebra n)
    {m} (e : Fin (m+1) → S) (j : ℕ) :=
  let u := D.generated V v
  let Z := fun A => (GridModes.advance D F (m+1) (u j) (v (j+1)) (D.sourcePrefix u R l j) (l j) A
    (GridModes.defects D F (m+1) V v R l A (actual A) j)).2.2
  coefficientRgSourceTaylorReadout (fun A => Complex.log (Z A / Z 0)) e

theorem GridModes.history_from_bulk {n} (F : GridModes n) (m : ℕ) {j}
    (u : KernelState D j) (v : JetFlowLocalVector) (R : PosWord → Raw)
    (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource S) (δ : Algebra n) :
    (GridModes.advance D F m u v R l A δ).1 = D.advance u v := rfl

theorem GridModes.finite_reassembly {n} (F : GridModes n) (m : ℕ) {j}
    (u : KernelState D j) (v : JetFlowLocalVector) (R : PosWord → Raw)
    (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource S) (δ : Algebra n) :
    let U := D.sourceInput u R l
    let C := finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult j u.1)
    let a := (1 + KernelChart.z u.1) ^ (-(1/2 : ℂ))
    let inp := F.bulk j (D.input u.1 u.2) + F.sourceValue m j S A U +
       ExteriorAlgebra.map (diracScalarGeneratorMap a id id) δ
    let Z := finiteOutput C LinearMap.id (finiteVolumeActiveModeProjection (F.slow (j+1))) inp
    let Q := GridModes.advance D F m u v R l A δ
    (F.bulk (j+1) (D.step u.1 u.2) + F.sourceValue m (j+1) S A (orderedField (D.pair u.1) U)) +
      Q.2.1 = Z.1 ∧ Q.2.2 = Z.2 := by
  dsimp only
  constructor
  · change _ + (_ - _) = _
    abel
  · rfl

end
end TiltedIsing.Impl.RG.Packet3
