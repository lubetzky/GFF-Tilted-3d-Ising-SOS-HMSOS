-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StatementCards
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllocations
import Mathlib.Tactic

/-! # The signed lattice readout `W_{j;n,m}` on the selected native trajectory

Statements, definitions and short proofs; nothing here is a source result by itself.

Source: `prop:smooth-source-cumulants` and its proof (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]), where `W_{j;n,m}` is the
signed `m`-source kernel of fermion degree `n` produced by shell `j`; `eq:source-marked-norm`
(Theorem 5.13 [`thm:bulk-first-step`]) for the Taylor convention (one factorial, ordered tuples, repeated edges allowed);
§5.5.1 [`sec:bulk-sources`] (the proof of Proposition 5.50 [`thm:sharp-source-flow`]) for the scalar increment `S_j`.

* `signedLatticeReadout T j n α z e` (`W_{j;n,m}`, `n ≥ 1`): the labelled Taylor coefficient
 `coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A n α z) e` of the actual
 signed input of the shell `j` of the selected trajectory `T`, at the fermion word `(α, z)` and the
 ordered edge tuple `e` (repeated edges allowed, one factorial `1/m!`; 
 `CriticalFlowNativeRunningAllocations.lean`).
* `signedScalarReadout T j e` (`W_{j;0,m}`): the labelled Taylor coefficient of ONE scalar
 increment `T.shellSource j`; the ultraviolet scalar `T.uvSource` has its own readout
 `signedUVScalarReadout` and is never added to a shell.
* `latticeKernelReadout T j n α z e` is the single object: the scalar increment for
 `n = 0`, the signed running readout for `n ≥ 1`.

PROVEN here: support independence under analyticity, the positive-order reduction to the
source-dependent field (without any analyticity hypothesis, so it strengthens the 
`runningSourceInput_taylorReadout_eq_fieldDifference`), the order-zero value, the single-factorial
Taylor sums, and the identification of the scalar readouts with those of the response record (`Packet9ResponseIsProducer`).

HEURISTIC. The words `finitely restarted` are read as: the selected trajectory
is the matched, sampled trajectory `T` (`T.IsMatched`), whose shell input is the finite-restart
input `runningSourceInput`; no separate restart object is introduced. The `n = 0` slot of the raw
kernel `T.runningSourceInput j E A 0 _ _` is NOT used for the scalar, because the scalar increment
of shell `j` is the extracted source-only term `sourceRGSourceOnlyScaleTerm`
(`CoefficientRgSourceAction.lean`, connected field-free output with the value at zero source
removed), which is what `T.shellSource` is.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Topology

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- `W_{j;n,m}` for `n ≥ 1` (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]): the signed labelled Taylor
coefficient of the incoming field of shell `j` on the selected trajectory, at the jet legs `α`,
the positions `z` and the ordered tuple `e` of `m` edges (repeated edges allowed). -/
noncomputable def signedLatticeReadout (T : Packet8NativeTrajectoryAt hb hx w d) (j n : ℕ)
    (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A n α z) e

/-- `W_{j;0,m}`: the labelled Taylor coefficient of the scalar increment `T.shellSource j` of ONE
shell (§5.5.1 [`sec:bulk-sources`], the proof of Proposition 5.50 [`thm:sharp-source-flow`]), with one factorial `1/m!` and repeated edges
allowed; the ultraviolet scalar is separate (`signedUVScalarReadout`). -/
noncomputable def signedScalarReadout (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e

/-- The labelled Taylor coefficient of the ultraviolet scalar `T.uvSource` (the first integration
and the connected contraction of the covariance correction; §5.5.1 [`sec:bulk-sources`]). -/
noncomputable def signedUVScalarReadout (T : Packet8NativeTrajectoryAt hb hx w d)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e

/-- The object `W_{j;n,m}`: the scalar increment for `n = 0`, the signed running
readout for `n ≥ 1`. -/
noncomputable def latticeKernelReadout (T : Packet8NativeTrajectoryAt hb hx w d) (j n : ℕ)
    (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  if n = 0 then T.signedScalarReadout j e else T.signedLatticeReadout j n α z e

theorem latticeKernelReadout_zero (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (α : Fin 0 → JetLeg) (z : Fin 0 → ℤ × ℤ) {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    T.latticeKernelReadout j 0 α z e = T.signedScalarReadout j e := by
  simp [latticeKernelReadout]

theorem latticeKernelReadout_of_pos (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) {n : ℕ}
    (hn : n ≠ 0) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    T.latticeKernelReadout j n α z e = T.signedLatticeReadout j n α z e := by
  simp [latticeKernelReadout, hn]

/-- The pairing of two ordered edge directions with the shell scalar is twice this
readout (the second derivative carries `2!`; `shellPair`). -/
theorem shellPair_eq_two_mul (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (e : Fin 2 → CoefficientRgEdge) : T.shellPair j e = 2 * T.signedScalarReadout j e := rfl

/-- At order zero the signed readout is the source-free (ordinary) input of the shell. -/
theorem signedLatticeReadout_zero_order (T : Packet8NativeTrajectoryAt hb hx w d) (j n : ℕ)
    (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) (e : Fin 0 → CoefficientRgEdge) :
    T.signedLatticeReadout j n α z e =
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value n α z := by
  unfold signedLatticeReadout coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply]
  rw [T.runningSourceInput_zero]

private theorem iteratedFDeriv_const_add_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (c : ℂ) (g : E → ℂ) {m : ℕ} (hm : 0 < m) (a : E) :
    iteratedFDeriv ℂ m (fun A => c + g A) a = iteratedFDeriv ℂ m g a := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  ext v
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
  have h : (fun y => fderiv ℂ (fun A => c + g A) y) = fun y => fderiv ℂ g y := by
    funext y
    exact fderiv_const_add c
  rw [h]

/-- **Positive Taylor order reads the source-dependent field** (`eq:source-marked-norm`,
Theorem 5.13 [`thm:bulk-first-step`]): for `m ≥ 1` the signed readout is the readout of the source-dependent part of the
field action. No analyticity is assumed (the ordinary input is constant in the source); this removes
the analyticity hypothesis of the `runningSourceInput_taylorReadout_eq_fieldDifference`. -/
theorem signedLatticeReadout_eq_fieldDifference (T : Packet8NativeTrajectoryAt hb hx w d)
    (j n : ℕ) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) {m : ℕ} (hm : 0 < m)
    (e : Fin m → CoefficientRgEdge) :
    T.signedLatticeReadout j n α z e =
      coefficientRgSourceTupleReadout (fun _ A =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A n α z) e := by
  have key : ∀ E : Finset CoefficientRgEdge,
      iteratedFDeriv ℂ m (fun A : CoefficientRgFiniteSource E => T.runningSourceInput j E A n α z) 0 =
      iteratedFDeriv ℂ m (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A n α z) 0 := fun E =>
    iteratedFDeriv_const_add_of_pos
      ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value n α z)
      (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A n α z) hm 0
  unfold signedLatticeReadout coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
  beta_reduce
  rw [key]

/-- Support independence of a restriction-compatible family of source functions, under
analyticity at zero on the larger support. This is the argument of the private lemma
`tupleReadout_eq_of_analytic_restriction` (`CriticalFlowNativeRunningAllocations.lean`),
reproduced for a public statement. -/
theorem tupleReadout_eq_taylorReadout_of_analytic_restriction
    (G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    {E : Finset CoefficientRgEdge} (hA : AnalyticAt ℂ (G E) 0)
    (hRes : ∀ {F} (hFE : F ⊆ E) A, G E (coefficientRgSourceExtend hFE A) = G F A)
    {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (G E) e := by
  let F := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hFE : F ⊆ E := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (e i).property
  let e₀ (i : Fin m) : F := ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨r, hr, hBall⟩ := hA.exists_ball_analyticOnNhd
  exact coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo F E) Metric.isOpen_ball (Metric.mem_ball_self hr)
    hBall.contDiffOn_of_completeSpace (Eventually.of_forall fun A => (hRes hFE A).symm)
    e₀ e (fun i => coefficientRgSourceExtendTo_single hFE (e₀ i))

/-- The signed readout on the tuple's own support equals the Taylor readout on any larger finite
support `E` on which the running input is analytic at zero in the source (`under
analyticity`). Extension by zero preserves the running input (`runningSourceInput_extend`). -/
theorem signedLatticeReadout_eq_taylorReadout (T : Packet8NativeTrajectoryAt hb hx w d)
    (j n : ℕ) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) {E : Finset CoefficientRgEdge}
    (hA : AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E => T.runningSourceInput j E A n α z) 0)
    {m : ℕ} (e : Fin m → E) :
    T.signedLatticeReadout j n α z (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (fun A => T.runningSourceInput j E A n α z) e :=
  tupleReadout_eq_taylorReadout_of_analytic_restriction
    (fun E A => T.runningSourceInput j E A n α z) hA
    (fun hFE A => by simp only [T.runningSourceInput_extend j hFE A]) e

/-- The scalar readout on the tuple's own support equals the Taylor readout of `T.shellSource j`
on any larger support on which it is analytic at zero. -/
theorem signedScalarReadout_eq_taylorReadout (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {E : Finset CoefficientRgEdge} (hA : AnalyticAt ℂ (T.shellSource (E := E) j) 0)
    {m : ℕ} (e : Fin m → E) :
    T.signedScalarReadout j (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (T.shellSource (E := E) j) e :=
  tupleReadout_eq_taylorReadout_of_analytic_restriction
    (fun E => T.shellSource (E := E) j) hA
    (fun hFE A => T.shellSource_extend hFE A j) e

/-- The scalar readout of the ultraviolet term, likewise. -/
theorem signedUVScalarReadout_eq_taylorReadout (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (hA : AnalyticAt ℂ (T.uvSource (E := E)) 0)
    {m : ℕ} (e : Fin m → E) :
    T.signedUVScalarReadout (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e :=
  tupleReadout_eq_taylorReadout_of_analytic_restriction
    (fun E => T.uvSource (E := E)) hA (fun hFE A => T.uvSource_extend hFE A) e

/-- **One factorial, repeated edges kept.** Summed over ALL ordered tuples of a finite support (the
sum includes tuples with repeated edges), the scalar readout of one shell is `1/m!` times the
diagonal `m`-th derivative of `T.shellSource j`: the Taylor term of order `m` of the scalar
increment (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem signedScalarReadout_taylorSum (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {E : Finset CoefficientRgEdge} (hA : AnalyticAt ℂ (T.shellSource (E := E) j) 0) (m : ℕ)
    (A : CoefficientRgFiniteSource E) :
    coefficientRgSourceTaylorSum m (fun e : Fin m → E => T.signedScalarReadout j (Subtype.val ∘ e)) A =
      ((Nat.factorial m : ℂ)⁻¹) * iteratedFDeriv ℂ m (T.shellSource (E := E) j) 0 (fun _ => A) := by
  rw [← coefficientRgSourceTaylorSum_eq_diagonalDerivative]
  unfold coefficientRgSourceTaylorSum
  exact Finset.sum_congr rfl fun e _ => by
    beta_reduce
    rw [T.signedScalarReadout_eq_taylorReadout j hA e]

end Packet8NativeTrajectoryAt

/-! ### Tie to the response record and to the selected trajectory -/

namespace Weak51

open TiltedIsing.Impl.Transfer

/-- The scalar readouts of the response record are those of the trajectory: if the record `B`
carries `T.uvSource` and `T.shellSource` (`Packet9ResponseIsProducer`), its ultraviolet and scale
terms have the readouts `signedUVScalarReadout` and `signedScalarReadout` of `T`. -/
theorem signedScalarReadouts_of_producer
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ} {ν : StationaryErgodicLozengeLaw}
    (T : Packet8NativeTrajectoryAt hb hx w d) (B : CoefficientRgBulkSourceResponseData ν)
    (hB : Packet9ResponseIsProducer B (fun E => T.uvSource (E := E))
      (fun E j => T.shellSource (E := E) j)) {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).ultraviolet) e =
        T.signedUVScalarReadout e ∧
      ∀ j, coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).scaleTerm j) e =
        T.signedScalarReadout j e := by
  obtain ⟨hUV, hS⟩ := hB
  refine ⟨?_, fun j => ?_⟩
  · unfold Packet8NativeTrajectoryAt.signedUVScalarReadout
    simp only [hUV]
  · unfold Packet8NativeTrajectoryAt.signedScalarReadout
    simp only [hS]

/-- `W_{j;n,m}` on the trajectory selected with the law at the cold parameter `(β, x, y)`
(`Packet8NativeLawSelection.trajectory`; the same trajectory as in
`Packet9SelectedLawGermCard`). -/
noncomputable def selectedLatticeReadout {F : Family} (sel : Packet8NativeLawSelection F)
    (β : ℝ) (hβ : sel.threshold ≤ β) (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ)
    (hx : (x, y) ∈ F.K) (j n : ℕ) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) {m : ℕ}
    (e : Fin m → CoefficientRgEdge) : ℂ :=
  (sel.trajectory β hβ hb x y hx).latticeKernelReadout j n α z e

end Weak51

end TiltedIsing.Impl.RG

end
