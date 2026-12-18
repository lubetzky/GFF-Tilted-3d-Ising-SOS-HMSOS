-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelTorus
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Reassembly of the independently integrated UV polynomial at the first shell -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Filter Topology Grassmann Transfer
open scoped BigOperators ENNReal

noncomputable section

/-- The physical Taylor localization on the native infrared chart. -/
abbrev physicalKernelChart (A : AdaptedInfraredCutoffData) (ref : Bool) : KernelChart where
  p := A.shell.p
  shell := (physicalNativeShellChart A).shell
  sampler := jetF54SamplingKernel (physicalNativeShellChart A)
  loc := .taylor
  mult j h := criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) ref j
  unitJet w k := linearDispersion A.shell w (jetMomentumBasis k)
  unit_ne := (physicalSlopeUnit A).ne_zero

open Weak51

/-- The physical shifted momentum grid in the common kernel interface. -/
def physicalKernelGrid {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) : GridModes G.modes where
  period := torusFirstStepModePeriodLattice T
  twist := G.flavorTwist (physicalNativeShellChart A)
  unitary := finiteVolumeBBFFlavorTwist_norm_eq_one (physicalNativeShellChart A).shell.p
    (physicalTorusBoundary G) (fun x => by
      simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  index := G.grid
  chart := physicalNativeShellChart A

private theorem physicalScalarGeneratorMap_one (n : ℕ) :
    diracScalarGeneratorMap 1 (id : Fin n → Fin n) id = LinearMap.id := by
  rw [diracScalarGeneratorMap, one_smul]
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  rw [gaussianGeneratorMap, Module.Basis.constr_basis]
  by_cases hi : i.val < n
  · simp only [hi, dite_true, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
    rfl
  · simp only [hi, dite_false, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
    have he : (⟨n + (i.val - n), by omega⟩ : Fin (2 * n)) = i := by
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    simp only [whiteVector, he]

private theorem physicalKernelInitialInput (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (v : ℕ → JetFlowLocalVector) :
    let D := physicalKernelChart A false
    let u := D.generated V v 0
    D.input u.1 u.2 = V := by
  intro D u
  apply JetKernel.ext_value
  funext n a x
  simp [D, u, KernelChart.generated, KernelChart.input, KernelChart.z,
    KernelChart.kin, KernelChart.embed, physicalKernelChart, JetKernel.normalize, JetKernel.add,
    JetKernel.smul, JetKernel.zero, JetKernel.localize, JetKernel.finSum, jetLocalQuadratic,
    jetLocalQuartic, JetKernel.onsite]

private theorem physicalKernelInitialSourceValue {n : ℕ} (D : KernelChart) (F : GridModes n)
    (V : JetKernel D.p) (v : ℕ → JetFlowLocalVector) (R : PosWord → Raw)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource S) (m : ℕ) :
    let u := D.generated V v 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value | i :: is => R (i,is)
    F.sourceValue m 0 S X (D.sourceInput u R (l 0)) = F.sourceValue m 0 S X U := by
  intro u U
  have hpos (e : CoefficientRgEdge) (es : SourceWord) :
      D.sourceInput u R (l 0) (e :: es) = R (e, es) := by
    funext j a x
    simp only [u, KernelChart.sourceInput, KernelChart.generated, KernelChart.z,
      sourceRGRawAdd, sourceRGRawNormalize, add_zero, inv_one, one_pow, one_mul,
      ne_eq, not_true_eq_false, false_and, ite_false]
  unfold GridModes.sourceValue
  simp only [hpos, U]

/-- The shell reassembly on the physical retained chart, from an independently
specified incoming even polynomial. The normalized shell scalar is the
ratio of the two unnormalized vacua. -/
theorem physicalTorusRegularShell_of_uvVacuum {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (v : ℕ → JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource S)
    (Z : Algebra G.modes) (hZ : GrassmannEven Z)
    (hz : grassmannScalarPart G.modes Z ≠ 0) (m : ℕ) :
    let D := physicalKernelChart A false
    let F := physicalKernelGrid G A
    let u := D.generated V v 0
    let U := D.sourceInput u R (l 0)
    let W := finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Z)⁻¹ • Z)
    let δ := F.defects D m V v R l X W 0
    let Q := F.advance D m u (v 1) R (l 0) X δ
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 1)
    let B := F.bulk 1 (D.step u.1 u.2) + F.sourceValue m 1 S X (orderedField (D.pair u.1) U)
    let M := physicalTorusFirstShellMoment G A (v 0) Z
    P (B + Q.2.1) =
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes M)⁻¹ • M) ∧
      grassmannScalarPart G.modes M = grassmannScalarPart G.modes Z * Q.2.2 := by
  intro D F u U W δ Q P B M
  let physicalGridSites := F.sites
  let C := physicalTorusGridMatrix G A 0 (fun _ => (v 0, 0))
  let Pbox := finiteVolumeActiveModeProjection (F.slow 1)
  have hC : finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult 0 u.1) = C :=
    (physicalTorusGridMatrix_eq_grid G A 0 (fun _ => (v 0, 0))).symm
  have hscale : (1 + KernelChart.z u.1) ^ (-(1/2 : ℂ)) = 1 := by
    change (1 + 0 : ℂ) ^ (-(1/2 : ℂ)) = 1
    rw [add_zero, Complex.one_cpow]
  have hbefore : F.bulk 0 (D.input u.1 u.2) + F.sourceValue m 0 S X U +
      ExteriorAlgebra.map (diracScalarGeneratorMap ((1 + KernelChart.z u.1) ^ (-(1/2 : ℂ))) id id)
        δ = W := by
    rw [physicalKernelInitialInput A V v, physicalKernelInitialSourceValue D F V v R l X m, hscale,
      physicalScalarGeneratorMap_one, ExteriorAlgebra.map_id, AlgHom.id_apply]
    change _ + (W - _) = W
    exact add_sub_cancel _ _
  let K := finiteVolumeShellMoment C LinearMap.id Pbox (IsNilpotent.exp W)
  let Cpre := finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult 0 u.1)
  let before := F.bulk 0 (D.input u.1 u.2) + F.sourceValue m 0 S X U +
    ExteriorAlgebra.map (diracScalarGeneratorMap ((1 + KernelChart.z u.1) ^ (-(1/2 : ℂ))) id id) δ
  have hreassemble :
      B + Q.2.1 = (finiteOutput Cpre LinearMap.id Pbox before).1 ∧
        Q.2.2 = (finiteOutput Cpre LinearMap.id Pbox before).2 :=
    F.finite_reassembly D m u (v 1) R (l 0) X δ
  have hout : finiteOutput Cpre LinearMap.id Pbox before = finiteOutput C LinearMap.id Pbox W :=
    congrArg₂ (fun c x => finiteOutput c LinearMap.id Pbox x) hC hbefore
  rw [hout] at hreassemble
  have hQ : B + Q.2.1 = finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes K)⁻¹ • K) ∧
      Q.2.2 = grassmannScalarPart G.modes K := hreassemble
  have hM : M = (grassmannScalarPart G.modes Z) • P K := by
    calc
      M = _ := (physicalTorusFirstShellMoment_eq_of_uvVacuum G A (v 0) Z hZ hz).2
      _ = _ := congrArg (grassmannScalarPart G.modes Z • ·)
        (physicalTorusFirstShellMoment_eq_project_adapted G A (v 0) (IsNilpotent.exp W))
  have hscalar : grassmannScalarPart G.modes M =
      grassmannScalarPart G.modes Z * grassmannScalarPart G.modes K := by
    rw [hM, map_smul]
    rw [show grassmannScalarPart G.modes (P K) = grassmannScalarPart G.modes K from
      grassmannScalarPart_exteriorMap _ _]
    rfl
  refine ⟨?_, hscalar.trans (congrArg (grassmannScalarPart G.modes Z * ·) hQ.2.symm)⟩
  rw [hQ.1, finiteVolumeConnectedInteraction_map, map_smul, hscalar, hM, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hz, mul_one]

/-- Evaluate the zero-shell output on the retained chart, including its
incremental shell vacuum. The input is the compensated UV polynomial. -/
def physicalTorusReassembled {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (v : ℕ → JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource S)
    (Z : Algebra G.modes) (m : ℕ) : Algebra G.modes × ℂ :=
  let D := physicalKernelChart A false
  let F := physicalKernelGrid G A
  let u := D.generated V v 0
  let U := D.sourceInput u R (l 0)
  let W := finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Z)⁻¹ • Z)
  let δ := F.defects D m V v R l X W 0
  let Q := F.advance D m u (v 1) R (l 0) X δ
  let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 1)
  let B := F.bulk 1 (D.step u.1 u.2) + F.sourceValue m 1 S X (orderedField (D.pair u.1) U)
  (P (B + Q.2.1), Q.2.2)

/-- The inherited pointwise equality gives the repeated ordered field
and incremental log-vacuum Taylor readouts on the germ of a regular
UV polynomial. The denominator uses the actual UV vacuum at each
source, and the ordinary and repeated-source inputs use one history. -/
theorem physicalTorusRepeatedSource_of_uvVacuum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (v : ℕ → JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {S : Finset CoefficientRgEdge} (e : S) (b : Finset (Fin (2 * G.modes)))
    (Z : CoefficientRgFiniteSource S → Algebra G.modes)
    (hZ : ∀ᶠ X in 𝓝 0, GrassmannEven (Z X) ∧ grassmannScalarPart G.modes (Z X) ≠ 0) :
    let Q := fun X => physicalTorusReassembled G A V v R l X (Z X) 2
    let M := fun X => physicalTorusFirstShellMoment G A (v 0) (Z X)
    let ψ := grassmannScalarPart G.modes
    let c := fun X => finiteVolumeConnectedInteraction ((ψ (M X))⁻¹ • M X)
    let z := fun X => ψ (M X) / ψ (Z X)
    let word : Fin 2 → S := fun _ => e
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord b (Q X).1) word =
      coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord b (c X)) word ∧
    coefficientRgSourceTaylorReadout (fun X => Complex.log ((Q X).2 / (Q 0).2)) word =
      coefficientRgSourceTaylorReadout (fun X => Complex.log (z X / z 0)) word := by
  intro Q M ψ c z word
  have hmodel : ∀ᶠ X in 𝓝 0, (Q X).1 = c X ∧ (Q X).2 = z X := by
    filter_upwards [hZ] with X hX
    obtain ⟨hf, hv⟩ := physicalTorusRegularShell_of_uvVacuum G A V v R l X (Z X) hX.1 hX.2 2
    refine ⟨hf, ?_⟩
    change (Q X).2 = ψ (M X) / ψ (Z X)
    apply (eq_div_iff hX.2).2
    rw [mul_comm]
    exact hv.symm
  have hfield : (fun X => (monomialBasis G.modes).coord b (Q X).1) =ᶠ[𝓝 0]
      (fun X => (monomialBasis G.modes).coord b (c X)) :=
    hmodel.mono fun _ h => congrArg ((monomialBasis G.modes).coord b) h.1
  have hscalar : (fun X => (Q X).2) =ᶠ[𝓝 0] z := hmodel.mono fun _ h => h.2
  have hlog : (fun X => Complex.log ((Q X).2 / (Q 0).2)) =ᶠ[𝓝 0]
      (fun X => Complex.log (z X / z 0)) := by
    have h0 := hscalar.eq_of_nhds
    filter_upwards [hscalar] with X hX
    exact congrArg Complex.log (congrArg₂ (· / ·) hX h0)
  constructor
  · unfold coefficientRgSourceTaylorReadout
    rw [(hfield.iteratedFDeriv ℂ 2).eq_of_nhds]
  · unfold coefficientRgSourceTaylorReadout
    rw [(hlog.iteratedFDeriv ℂ 2).eq_of_nhds]

/-- The repeated source comparison for the independent compensated UV
insertion on the native infrared grid, on its regular vacuum germ. -/
theorem physicalTorusUVRepeatedSource_of_uvVacuum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (e : E)
    (b : Finset (Fin (2 * G.modes)))
    (V : JetKernel (movingNativeChart O).shell.p) (v : ℕ → JetFlowLocalVector)
    (R : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E
    let ψ := grassmannScalarPart G.modes
    (∀ᶠ X in 𝓝 0, ψ (Z X) ≠ 0) →
    let A := movingNativeChart O
    let Q := fun X => physicalTorusReassembled G A V v R l X (Z X) 2
    let M := fun X => physicalTorusFirstShellMoment G A (v 0) (Z X)
    let c := fun X => finiteVolumeConnectedInteraction ((ψ (M X))⁻¹ • M X)
    let z := fun X => ψ (M X) / ψ (Z X)
    let word : Fin 2 → E := fun _ => e
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord b (Q X).1) word =
      coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord b (c X)) word ∧
    coefficientRgSourceTaylorReadout (fun X => Complex.log ((Q X).2 / (Q 0).2)) word =
      coefficientRgSourceTaylorReadout (fun X => Complex.log (z X / z 0)) word := by
  intro Z ψ hUV
  apply physicalTorusRepeatedSource_of_uvVacuum
  exact hUV.mono (fun X hX => ⟨
    physicalTorusCompensatedUVPolynomial_even F β ξ hT G S O cut r out E X, hX⟩)

end
end TiltedIsing.Impl.RG.Packet3
