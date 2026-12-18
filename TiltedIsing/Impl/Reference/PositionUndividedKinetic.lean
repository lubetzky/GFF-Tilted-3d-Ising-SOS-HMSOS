-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticLimit
import all TiltedIsing.Impl.Reference.SelectedOrdinaryKineticOrderSum
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import Mathlib.Tactic

/-! # The undivided kinetic mesh of the next potential from the incoming rows

The second kinetic test of the native potential at depth `j+1` reads the
full quadratic output of shell `j` with outgoing divisor one: it involves
neither the successor ratio `z_{j+1}` nor the successor divisor. If the
incoming ordinary rows of the position-space track reconstruct the
depth-`j` shell input on the receiving mask, this test is the sum over
connected orders and ordered tuples of the undivided tuple cumulant reads
(`nativePositionTupleCumulantRead` at sector `0`, whose ordinary slots
carry no conversion). This is the first link in reading
`z_{j+1} = -h/sqrtDisc` from the undivided mesh at depth `j`. -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On a dyadically large period the second kinetic test does not see the
receiving mask of depth `j`. -/
theorem nativeKineticTestTwo_lowModeProjection_of_size
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hSize : (2 * Real.pi / packet7InitialRadius D) * 2^j ≤ L)
    (Y : Alg (irDim (packet7InitialRadius D) L)) :
    nativeKineticTestTwo (packet7InitialRadius D) L
        (nativeReceivingLowModeProjection (packet7InitialRadius D) L j Y) =
      nativeKineticTestTwo (packet7InitialRadius D) L Y := by
  apply nativeKineticTestTwo_lowModeProjection
  intro m hm
  obtain ⟨hm', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size (packet7InitialRadius D)
    (packet7Radius_pos D) hL j hSize m (by simpa only [Finset.insert_comm] using hm)
  exact ⟨hm', h 1⟩

/-- **Undivided kinetic test from the incoming rows.** On the guarded
native run with summable scalar logarithm at depth `j`, on a dyadically
large period, if the incoming ordinary words of a position-space family
reconstruct the depth-`j` shell input on the receiving mask, then the
undivided ordinary tuple cumulant reads under the second kinetic test,
summed over the ordered tuples of each order, sum over the orders to the
second kinetic test of the native potential at depth `j+1`. No successor
ratio or successor divisor enters. -/
theorem nativePositionOrdinaryKineticTest_hasSum_tupleReads
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    (hSize : (2 * Real.pi / packet7InitialRadius D) * 2^j ≤ L) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
      (substitute A) n)‖) →
    (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r,
        nativePositionTupleCumulantRead labels D g j L U 0 p (nativeKineticTestTwo c L))
      (nativeKineticTestTwo c L (V (j+1) L)) := by
  intro c P V A Q b a Y hVac hYs hY
  have hLog (n : ℕ) : nativeCenteredLogCoefficient D g 1 L j 0 0 n =
      stepLogCoefficient (nativeReceivingCovariance D g L j) (substitute A) n := by
    simp only [nativeCenteredLogCoefficient, zero_mul, add_zero, mul_one]
    rfl
  have hVac' : Summable (fun n => ‖scalarPart (nativeCenteredLogCoefficient D g 1 L j 0 0 n)‖) := by
    simpa only [hLog] using hVac
  have hSeries := nativeKineticSuccessor_hasSum_of_vacuum D g hL j hUV hIR hVac'
  refine hSeries.congr_fun fun r => ?_
  rw [hLog]
  exact ((nativePositionOrdinaryCumulantRead_hasSum labels D g j L U r hYs hY
    (nativeKineticTestTwo c L) (nativeKineticTestTwo_lowModeProjection_of_size D hL j hSize)).tsum_eq)

/-- A same-mode field pair is translation neutral. -/
theorem nativeCenteredRetainedTranslation_phiPair_neutral (c L T : ℝ)
    (p : Fin (irDim c L)) (z : ℝ × ℝ) :
    (∏ l ∈ ({phiIdx p true, phiIdx p false} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z l) = 1 := by
  have hne : phiIdx p true ≠ phiIdx p false := by
    intro h
    have := congrArg Fin.val h
    simp [phiIdx] at this
  rw [Finset.prod_pair hne, nativeCenteredRetainedTranslation_phiIdx,
    nativeCenteredRetainedTranslation_phiIdx, ← Complex.exp_add]
  simp only [ite_true, Bool.false_eq_true, ite_false, referenceDensityTorusRawFourierPhase,
    Prod.fst_neg, Prod.snd_neg]
  rw [← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- The source probe on one mode with unit flavours is zero or a multiple
of one translation-neutral nonempty pair coordinate. -/
theorem nativeSourceProbe_eq_smul_neutralCoord (c L T : ℝ) (n : ℤ × ℤ) :
    nativeSourceProbe c L n 1 1 = 0 ∨
    ∃ (s : ℂ) (u : Finset (Fin (4*irDim c L))), u.Nonempty ∧
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) ∧
      nativeSourceProbe c L n 1 1 = s • (basis _).coord u := by
  classical
  by_cases hn : n ∈ irModes c L
  · right
    let p := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
    refine ⟨(L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1),
      {phiIdx p true, phiIdx p false}, by simp,
      nativeCenteredRetainedTranslation_phiPair_neutral c L T p, ?_⟩
    simp only [nativeSourceProbe, dite_eq_left hn]
    rfl
  · left
    simp [nativeSourceProbe, dite_eq_right hn]

/-- A linear identity that holds for every translation-neutral nonempty
coordinate holds for the second kinetic test. -/
theorem nativeKineticTestTwo_of_neutralCoords (c L T : ℝ) {ι : Type*} (s : Finset ι)
    (X : ι → Alg (irDim c L)) (Y : Alg (irDim c L)) (k : ℂ)
    (h : ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      ∑ i ∈ s, (basis _).coord u (X i) = k * (basis _).coord u Y) :
    ∑ i ∈ s, nativeKineticTestTwo c L (X i) = k * nativeKineticTestTwo c L Y := by
  have hProbe (n : ℤ × ℤ) :
      ∑ i ∈ s, nativeSourceProbe c L n 1 1 (X i) = k * nativeSourceProbe c L n 1 1 Y := by
    rcases nativeSourceProbe_eq_smul_neutralCoord c L T n with h0 | ⟨σ, u, hu, hN, hσ⟩
    · simp [h0]
    · simp only [hσ, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, h u hu hN]
      ring
  simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hProbe]
  ring

/-- **Undivided connected tuple under the kinetic test.** For one ordered
tuple of incoming words, the untrimmed torus position rows with unit input
conversions and unit outgoing divisor read out under the second kinetic
test to `1/r!` times the kinetic test of the native Gaussian cumulant. -/
theorem selectedPositionTorusConnectedTuple_kinetic_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l a, (dirs l a).length ≤ 2)
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Valid := {k : ∀ l, Finset (Fin (f l)) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced β k}
    let row (k : Valid) :=
      (nativePositionRetainedSubsetOfSlots hf β k).coefficient (nativePositionShellGeometryT D g j L)
        0 dirs keep U (fun _ => 1) 1
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let input l := nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l)
    (∑ k : Valid, nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a
        (nativePositionRetainedSubsetOfSlots hf β k).colors
        ((nativePositionRetainedSubsetOfSlots hf β k).directions dirs) (row k))) =
      (r.factorial : ℂ)⁻¹ * nativeKineticTestTwo c L (phiEmbed (gaussianCovarianceJointCumulant cov
        (fun l => splitAlg (substitute (input l))))) := by
  intro D c T a Valid row cov input
  apply nativeKineticTestTwo_of_neutralCoords c L T
  intro u hu hN
  have h1 : (basis (irDim c L)).coord u 1 = 0 := by
    rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Finset.nonempty_iff_ne_empty.mp hu)]
  exact selectedPositionTorusConnectedTuple_coord_eq_cumulant P i g j hz hL hf β dirs hDirs keep U u
    h1 hN

/-- The untrimmed rows of one ordinary tuple of a position family: unit
input conversions, unit outgoing divisor, root `0`, no marked slot. -/
@[expose] noncomputable def nativePositionUndividedTupleRow
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :=
  (nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k).coefficient (nativePositionShellGeometryT D g j L)
    0 (fun l => labels.directions _ (p l)) (Fin.elim0 : Fin 0 → Σ l : Fin (r+1),
      Fin (nativePositionTupleSector 0 l).val) (fun l => U _ (p l)) (fun _ => 1) 1

/-- **Ordinary tuple cumulant read under the kinetic test.** The undivided
ordinary tuple cumulant read of `nativePositionTupleCumulantRead` under the
second kinetic test is `1/(r+1)` times the kinetic test of the untrimmed
undivided torus rows of the tuple, summed over the positive balanced slot
families. -/
theorem nativePositionTupleCumulantRead_kinetic_eq_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n i k, (labels.directions n i k).length ≤ 2)
    (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation]
    {r : ℕ} (p : NativePositionShellTuple I 0 r) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let K (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :=
      nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k
    nativePositionTupleCumulantRead labels D g j L U 0 p (nativeKineticTestTwo c L) =
      ((r+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a
        (K k).colors ((K k).directions fun l => labels.directions _ (p l))
        (nativePositionUndividedTupleRow labels D g j L U p k)) := by
  intro D c T a K
  have h := selectedPositionTorusConnectedTuple_kinetic_eq_cumulant P i g j hz hL
    (f := fun l => labels.degree _ (p l)) (src := fun l => (nativePositionTupleSector 0 l).val)
    (fun l => labels.even _ (p l)) (fun l => labels.colors _ (p l))
    (fun l => labels.directions _ (p l)) (fun l k => hDirs _ _ k)
    (Fin.elim0 : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val)
    (fun l => U _ (p l))
  simp only at h
  unfold nativePositionUndividedTupleRow
  rw [h]
  simp only [nativePositionTupleCumulantRead, ite_true]
  have hScale : (∏ k : Fin (r+1), (if nativePositionTupleSector 0 k = 0 then (1 : ℂ)
      else (nativeDivisor D g j)⁻¹) ^ (labels.degree _ (p k) / 2)) = 1 :=
    Finset.prod_eq_one fun k _ => by rw [if_pos (nativePositionTupleSector_zero k), one_pow]
  rw [hScale, mul_one]

/-- **The undivided kinetic test as a series of untrimmed rows.** Under the
hypotheses of `nativePositionOrdinaryKineticTest_hasSum_tupleReads`, for a
position family of finite variation, the order sums of `1/(r+1)` times the
kinetic tests of the untrimmed undivided rows of all ordinary tuples sum to
the second kinetic test of the native potential at depth `j+1`. -/
theorem selectedPositionOrdinaryKineticTest_hasSum_untrimmedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n i k, (labels.directions n i k).length ≤ 2)
    (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation]
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight
      (packet7C3Parameters (packet7C3SelectedChart P i)) packet7C3UVProfile
      (packet7InitialRadius (packet7C3SelectedChart P i)) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum (packet7C3SelectedChart P i) g L k ≠ 0)
    (hSize : (2 * Real.pi / packet7InitialRadius (packet7C3SelectedChart P i)) * 2^j ≤ L) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let Pm := packet7C3Parameters D
    let T := c/2*L
    let V := gmt20NativePotential Pm packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput Pm c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * Pm.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
      (substitute A) n)‖) →
    (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, ((r+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a
          (nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
            (fun l => labels.colors _ (p l)) k).colors
          ((nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
            (fun l => labels.colors _ (p l)) k).directions fun l => labels.directions _ (p l))
          (nativePositionUndividedTupleRow labels D g j L U p k)))
      (nativeKineticTestTwo c L (V (j+1) L)) := by
  intro D c Pm T V A Q b a Y hVac hYs hY
  have h := nativePositionOrdinaryKineticTest_hasSum_tupleReads labels D g j hL U hUV hIR hSize
    hVac hYs hY
  refine h.congr_fun fun r => ?_
  congr 1
  funext p
  exact (nativePositionTupleCumulantRead_kinetic_eq_rows P i g j hz hL labels hDirs U p).symm

end TiltedIsing.Impl.Reference.Packet7R1
