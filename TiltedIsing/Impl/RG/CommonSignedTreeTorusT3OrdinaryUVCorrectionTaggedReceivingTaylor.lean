-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedImageReceiving
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic

/-! # Compensator coefficients of the physical ordered receiving column -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T

private theorem reciprocal_iteratedDeriv (a : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (1 + a * z)⁻¹) 0 = (n.factorial : ℂ) * (-a) ^ n := by
  have h := (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ (-a)).factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h
  change n.factorial • ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((-a) ^ n) (fun _ => 1) =
    iteratedDeriv n (fun z : ℂ => Ring.inverse (1 - z • (-a))) 0 at h
  simpa only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul, one_mul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, mul_neg, sub_neg_eq_add, mul_comm _ a,
    Ring.inverse_eq_inv] using h.symm

private theorem affineReciprocal_analyticAt (a : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (1 + a * z)⁻¹) 0 :=
  (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)).inv (by simp)

private theorem reciprocalSum_iteratedDeriv {ι : Type*} [Fintype ι]
    (a w : ι → ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => ∑ i, w i * (1 + a i * z)⁻¹) 0 =
      (n.factorial : ℂ) * ∑ i, w i * (-a i) ^ n := by
  rw [iteratedDeriv_fun_sum (fun i _ =>
    (analyticAt_const.fun_mul (affineReciprocal_analyticAt (a i))).contDiffAt), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [iteratedDeriv_const_mul_field, reciprocal_iteratedDeriv]
    ring

private def receivingMode {m : ℕ} (j : Fin (2 * m)) : Fin m :=
  if h : j.val < m then ⟨j.val, h⟩ else ⟨j.val - m, by omega⟩

private theorem diagonalScaling_basis {m : ℕ} (d : Fin m → ℂ) (j : Fin (2 * m)) :
    physicalTorusFieldDiagonalScaling d ((Pi.basisFun ℂ (Fin (2 * m))) j) =
      d (receivingMode j) • (Pi.basisFun ℂ (Fin (2 * m))) j := by
  by_cases hj : j.val < m
  · let i : Fin m := ⟨j.val, hj⟩
    have he : (Pi.basisFun ℂ (Fin (2 * m))) j = blackVector i := by
      rw [Pi.basisFun_apply]
      rfl
    rw [he, physicalTorusFieldDiagonalScaling, firstStepGaussianLinearGeneratorMap_black]
    simp [receivingMode, hj, i, ite_smul]
  · let i : Fin m := ⟨j.val - m, by omega⟩
    have he : (Pi.basisFun ℂ (Fin (2 * m))) j = whiteVector i := by
      rw [Pi.basisFun_apply]
      congr 1
      exact Fin.ext (by change j.val = m + (j.val - m); omega)
    rw [he, physicalTorusFieldDiagonalScaling, firstStepGaussianLinearGeneratorMap_white]
    simp [receivingMode, hj, i, ite_smul]

private theorem diagonalScaling_readout {m : ℕ} (d : Fin m → ℂ)
    (L : GeneratorSpace m →ₗ[ℂ] ℂ) (v : GeneratorSpace m) :
    L (physicalTorusFieldDiagonalScaling d v) =
      ∑ j : Fin (2 * m), L (Pi.single j 1) * v j * d (receivingMode j) := by
  have hv : v = ∑ j : Fin (2 * m), v j • (Pi.basisFun ℂ (Fin (2 * m))) j := by
    simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℂ (Fin (2 * m))).sum_repr v).symm
  conv_lhs => rw [hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, diagonalScaling_basis, map_smul, map_smul, Pi.basisFun_apply]
  simp only [smul_eq_mul]
  ring

private theorem diagonalScaling_iteratedDeriv {m : ℕ} (a : Fin m → ℂ)
    (L : GeneratorSpace m →ₗ[ℂ] ℂ) (v : GeneratorSpace m) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ =>
      L (physicalTorusFieldDiagonalScaling (fun i => (1 + a i * z)⁻¹) v)) 0 =
      (n.factorial : ℂ) * L (physicalTorusFieldDiagonalScaling (fun i => (-a i) ^ n) v) := by
  simp_rw [diagonalScaling_readout]
  exact reciprocalSum_iteratedDeriv (a ∘ receivingMode) (fun j => L (Pi.single j 1) * v j) n

private noncomputable def assignedSiteLinear {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (α : Fin 4) (x : Q[T]) :
    GeneratorSpace G.modes →ₗ[ℂ] ℂ :=
  ∑ j : Fin (2 * G.modes), if physicalT3AssignedSlotLabel G j = α then
    (LinearMap.proj j).smulRight (physicalT3AssignedSlotSiteCoefficient G j x) else 0

private theorem assignedSiteLinear_apply {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (α : Fin 4) (x : Q[T]) (v : GeneratorSpace G.modes) :
    assignedSiteLinear G α x v = physicalT3AssignedSiteReadout G v α x := by
  simp only [assignedSiteLinear, physicalT3AssignedSiteReadout, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl

/-- In the original zero-shell receiving test, the compensator Taylor
coefficient is obtained by replacing each retained reciprocal multiplier by
its signed power at that same mode. Both projections and the ordered
site test stay inside the readout. -/
theorem uvTaggedReceivingCoefficient_iteratedDeriv {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (c : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) (n : ℕ) :
    let a (i : Fin G.modes) := physicalTorusUVIntegratedDiagonal G O 0 i *
      witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
    let R := physicalTorusFieldDiagonalScaling (fun i => (-a i) ^ n)
    iteratedDeriv n (fun z => uvTaggedReceivingCoefficient G S O z c q α x) 0 =
      (n.factorial : ℂ) * physicalT3AssignedSiteReadout G
        (P (R (physicalT3OuterProjectedSite G O c q))) α x := by
  intro a P R
  let L := (assignedSiteLinear G α x).comp P
  let v := physicalT3OuterProjectedSite G O c q
  have h (z : ℂ) (i : Fin G.modes) : uvTaggedImageDenominator G S O z i = 1 + a i * z := by
    unfold uvTaggedImageDenominator a
    ring
  have he : (fun z => uvTaggedReceivingCoefficient G S O z c q α x) =
      fun z => L (physicalTorusFieldDiagonalScaling (fun i => (1 + a i * z)⁻¹) v) := by
    funext z
    simp only [uvTaggedReceivingCoefficient, h, L, LinearMap.comp_apply, assignedSiteLinear_apply, P, v]
  rw [he, diagonalScaling_iteratedDeriv]
  simp only [L, LinearMap.comp_apply, assignedSiteLinear_apply, R, v]

/-- Extracting the compensator order at a single image keeps the signed
site line and colour guard. This identity applies before summing over
image assignments or permuting the four receivers. -/
theorem uvTaggedImageEntry_siteReadout_iteratedDeriv {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset (torusFirstStepModePeriodLattice T)}
    (p : Fin (Fintype.card X[T]) × Fin 2) (u : UVOutgoingImageAddress images)
    (α : Fin 4) (x : Q[T]) (n : ℕ) :
    let q := out u.1
    let a (i : Fin G.modes) := physicalTorusUVIntegratedDiagonal G O 0 i *
      witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
    let R := physicalTorusFieldDiagonalScaling (fun i => (-a i) ^ n)
    iteratedDeriv n (fun z =>
      physicalT3AssignedSiteReadout G (fun k => uvTaggedImageEntry G S O cut r out z o p k u) α x) 0 =
      if q.2 = decide (p.2 = 0) then
        (n.factorial : ℂ) * (physicalT3OuterSiteLine (T := T) cut G.twist r p.2
          (o (rgBerezinCoordinateIndex T p.1)) (o q.1) u.2.val *
          physicalT3AssignedSiteReadout G (P (R (physicalT3OuterProjectedSite G O p.2 q.1))) α x)
      else 0 := by
  intro q a P R
  let c := physicalT3OuterSiteLine (T := T) cut G.twist r p.2
    (o (rgBerezinCoordinateIndex T p.1)) (o q.1) u.2.val
  have h : (fun z =>
      physicalT3AssignedSiteReadout G (fun k => uvTaggedImageEntry G S O cut r out z o p k u) α x) =
      fun z => if q.2 = decide (p.2 = 0) then
        c * uvTaggedReceivingCoefficient G S O z p.2 q.1 α x else 0 := funext fun z =>
    uvTaggedImageEntry_siteReadout_eq_receiving G S O cut r out z o p u α x
  rw [h]
  by_cases hc : q.2 = decide (p.2 = 0)
  · simp only [hc, ite_true, iteratedDeriv_const_mul_field,
      uvTaggedReceivingCoefficient_iteratedDeriv, a, P, R, c]
    ring
  · simp [hc]

/-- The positive compensator coefficients of a native site covariance entry
keep the two site lifts and one integrated diagonal. The order-zero term
also keeps the bare fast entry. This applies to an entry of either the
selected lines or the residual matrix. -/
theorem uvTaggedSiteCovariance_iteratedDeriv {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i j : Fin (Fintype.card X[T])) (n : ℕ) :
    let c := physicalTorusUVIntegratedDiagonal G O 0
    let a (u : Fin G.modes) := c u * witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid u).2⁻¹)
    let f := ((firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)).comp
      (physicalTorusUVSiteLift cut G.twist r out)
    let colour := torusFirstStepGeneratorColorEquiv G.modes
    let b := (colour (f (blackVector i))).1
    let w := (colour (f (whiteVector j))).2
    let A := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist i j
    iteratedDeriv n (fun z => uvTaggedSiteCovariance G S O cut r out z i j) 0 =
      (n.factorial : ℂ) * ((if n = 0 then A else 0) +
        ∑ u, b u * c u * w u * (-a u) ^ n) := by
  intro c a f colour b w A
  let weight u := b u * c u * w u
  let g (z : ℂ) := ∑ u, weight u * (1 + a u * z)⁻¹
  have h (z : ℂ) (u : Fin G.modes) : uvTaggedImageDenominator G S O z u = 1 + a u * z := by
    unfold uvTaggedImageDenominator a c
    ring
  have he : (fun z => uvTaggedSiteCovariance G S O cut r out z i j) = fun z => A + g z := by
    funext z
    change A + (∑ u, ∑ v, b u * Matrix.diagonal
      (fun u => c u / uvTaggedImageDenominator G S O z u) u v * w v) = A + g z
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [Matrix.diagonal_apply_eq, h, div_eq_mul_inv]
      unfold weight
      ring
    · intro v _ hv
      simp [Matrix.diagonal_apply, Ne.symm hv]
    · simp
  have hg : AnalyticAt ℂ g 0 :=
    Finset.analyticAt_fun_sum _ fun u _ =>
      analyticAt_const.fun_mul (affineReciprocal_analyticAt (a u))
  rw [he, iteratedDeriv_fun_add analyticAt_const.contDiffAt hg.contDiffAt,
    show iteratedDeriv n g 0 = _ from reciprocalSum_iteratedDeriv a weight n, mul_add]
  by_cases hn : n = 0
  · subst n
    simp [weight]
  · simp [hn, weight, iteratedDeriv_const]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
