-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshTrimContact
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import Mathlib.Tactic

/-! # Diagonal quadratic read of the actual ordinary log series -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The four corner modes expand the native quadratic mesh in the
same undivided ordinary rows as the shell logarithm. -/
theorem selectedPositionOrdinaryQuadraticMesh_hasSum_untrimmedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n i k, (labels.directions n i k).length ≤ 2)
    (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation]
    (w : ℤˣ) (axis : Option (Fin 2)) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let Pm := packet7C3Parameters D
    let V := gmt20NativePotential Pm packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput Pm c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let a : ℂ := (Real.sqrt ((c/2)^3 * Pm.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    let K := nativePositionQuadraticMeshRead c L w axis
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Pm packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
    (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,w) ∈ lowShellModes c L j) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
      (substitute A) n)‖) →
    (∀ v, Summable fun i => ‖(basis _).coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => (basis _).coord v (Q (Y i))) ((basis _).coord v (Q A))) →
    HasSum (fun r => ∑' p : NativePositionShellTuple I 0 r, ((r+1 : ℕ) : ℂ)⁻¹ *
        ∑ k, let R := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
                    (fun l => labels.colors _ (p l)) k
             K (nativeSuccessorPairedJetWord c L T a R.colors
               (R.directions fun l => labels.directions _ (p l))
               (nativePositionUndividedTupleRow labels D g j L U p k)))
      (K (V (j+1) L)) := by
  classical
  intro D c T Pm V A Q a Y K hUV hIR hMode hVac hYs hY
  let E := substitute A
  let C := nativeReceivingCovariance D g L j
  let X r := stepLogCoefficient C E (r+1)
  have hE : scalarPart E = 0 := scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR
  obtain ⟨_, hLog⟩ := stepLog_coord_hasSum_of_vacuumLog
    C hE (parityMap_split_nativeReceivingExponent D g L j) hVac
  have hV : V (j+1) L = logNormalized (partialWick C (expTrunc E)) := by
    simp only [V, gmt20NativePotential, C, E, nativeReceivingCovariance, A, nativeStepRatio]
    rfl
  have hProbe (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      HasSum (fun r => nativeSourceProbe c L n w w (X r))
        (nativeSourceProbe c L n w w (V (j+1) L)) := by
    obtain ⟨hn, _⟩ := hMode n hn
    let p := irEquiv c L (⟨n,hn⟩,w)
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    let k : ℂ := (L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1)
    have hProbeEq : nativeSourceProbe c L n w w = k • (basis _).coord u := by
      rw [nativeSourceProbe, dite_eq_left hn]
    simpa only [hProbeEq, LinearMap.smul_apply, smul_eq_mul, X, hV] using
      (hLog u (by simp [u])).mul_left k
  have h00 := hProbe (0,0) (by simp)
  have h01 := hProbe (0,-1) (by simp)
  have h10 := hProbe (-1,0) (by simp)
  have h11 := hProbe (-1,-1) (by simp)
  have hRaw : HasSum (fun r => K (X r)) (K (V (j+1) L)) := by
    rcases axis with _ | axis
    · simpa only [K, nativePositionQuadraticMeshRead, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.add_apply] using (((h00.add h10).add h01).add h11).mul_left (1/4 : ℂ)
    · fin_cases axis
      · simpa [K, nativePositionQuadraticMeshRead] using
          (((h00.sub h10).add h01).sub h11).mul_left ((L : ℂ) / (4 * Real.pi))
      · simpa [K, nativePositionQuadraticMeshRead] using
          (((h00.sub h01).add h10).sub h11).mul_left ((L : ℂ) / (4 * Real.pi))
  have hMask := nativePositionQuadraticMeshRead_lowModeProjection c L T j w axis hMode
  refine hRaw.congr_fun fun r => ?_
  rw [← (nativePositionOrdinaryCumulantRead_hasSum labels D g j L U r hYs hY _ hMask).tsum_eq]
  apply tsum_congr
  intro p
  let hf := fun l => labels.even _ (p l)
  let β := fun l => labels.colors _ (p l)
  let dirs := fun l => labels.directions _ (p l)
  let input (l : Fin (r+1)) := nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U _ (p l))
  let Cumulant := phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun l => splitAlg (substitute (input l))))
  let Retained := {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
    0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced β k}
  let words (k : Retained) := nativeSuccessorPairedJetWord c L T a
    (nativePositionRetainedSubsetOfSlots hf β k).colors
    ((nativePositionRetainedSubsetOfSlots hf β k).directions dirs)
    (nativePositionUndividedTupleRow labels D g j L U p k)
  have hTuple : (∑ k, K (words k)) = (r.factorial : ℂ)⁻¹ * K Cumulant := by
    refine nativePositionQuadraticMeshRead_of_maskedPairCoords c L T j w axis hMode
      Finset.univ words Cumulant (r.factorial : ℂ)⁻¹ ?_
    intro u hu hN _
    have hu' : u.Nonempty := Finset.card_pos.mp (by rw [hu]; decide)
    have hOne : (basis _).coord u 1 = 0 := by
      rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Finset.nonempty_iff_ne_empty.mp hu')]
    exact selectedPositionTorusConnectedTuple_coord_eq_cumulant P i g j hz hL hf β dirs
      (fun l k => hDirs _ _ k)
      (Fin.elim0 : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val)
      (fun l => U _ (p l)) u hOne hN
  change ((r+1 : ℕ) : ℂ)⁻¹ * (∑ k, K (words k)) =
    nativePositionTupleCumulantRead labels D g j L U 0 p K
  rw [hTuple]
  simp only [nativePositionTupleCumulantRead, ite_true, nativePositionTupleSector_zero,
    one_pow, Finset.prod_const_one, mul_one, Cumulant, C, input, β, dirs]
  rfl

/-- The undivided native tuple reads as a Taylor branch sum and its
canonical mass or slope contact at outgoing divisor one. -/
theorem selectedPositionUndividedTupleRow_quadraticMesh_eq
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      (2 * Real.pi / c) * 2^j ≤ L →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation],
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U n i).variation) < ⊤) →
      ∀ (w : ℤˣ) (axis : Option (Fin 2)) {r : ℕ} (p : NativePositionShellTuple I 0 r)
        (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
          0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}),
      let Q := packet7C3Parameters D
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k
      let dirsP := fun l => labels.directions _ (p l)
      let row := nativePositionUndividedTupleRow labels D g j L U p k
      let trim := K.trim dirsP (nativePositionSourceDegree_le 0)
      let σ := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
      let test := nativePositionQuadraticMeshRead c L w axis
      let project := nativeReceivingLowModeProjection c L j
      let contact : NativePositionLocalLabel 0 :=
        .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun i => (1, i))
      let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
        else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
      test (nativeSuccessorPairedJetWord c L (T L) a K.colors (K.directions dirsP) row) =
        (∑ b, test (project (nativeSuccessorPairedJetWord c L (T L) a K.colors
          (trim.directions b) (trim.measure σ row b)))) +
        J * nativePositionContactAmplitude trim σ K.colors 1 row contact := by
  obtain ⟨κ₀, hκ₀, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D R c T hz L hL _ _ _ κ hκ hκ₀' hSize I labels hDirs U _ hU w axis r p k Q a K dirsP row
  let trim := K.trim dirsP (nativePositionSourceDegree_le 0)
  let σ := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,w) ∈ lowShellModes c L j := by
    intro n hn
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      (by linarith only [packet7InitialRadius_half_pos D]) hL j hSize n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn', h w⟩
  obtain ⟨hRowFin, hRowW⟩ := hFin i g j hz hL κ hκ.le hκ₀' K 0 dirsP (fun l a => hDirs _ _ a)
    (fun l => labels.even _ (p l)) (Fin.elim0 : Fin 0 → Σ l : Fin (r+1),
      Fin (nativePositionTupleSector 0 l).val) (fun _ => 1) 1 (fun l => U _ (p l))
    (fun l => hU _ (p l))
  have : IsFiniteMeasure row.variation := hRowFin
  have hRows (b : trim.Branch) : IsFiniteMeasure (trim.measure σ row b).variation :=
    NativePositionTrim.measure_isFiniteMeasure_T trim b K.degree_pos (T L) κ R hR hκ row hRowW
  have ha : (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹ =
      (((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
  have H := trim.quadraticMesh_T c L (T L) R κ hR hκ j w axis hMode a K.colors row hRowW hRows
  have HA := nativePositionContactAtomRead_quadraticMesh D hL j w axis hMode trim σ K.colors 1 row
  simp only at H HA
  rw [← ha] at HA
  dsimp only
  rw [← nativePositionQuadraticMeshRead_lowModeProjection c L (T L) j w axis hMode, H, HA]

end TiltedIsing.Impl.Reference.Packet7R1
