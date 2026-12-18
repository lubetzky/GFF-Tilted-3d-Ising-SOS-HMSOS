-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshSeries
public import TiltedIsing.Impl.Reference.PositionQuadraticMeshCarry
public import TiltedIsing.Impl.Reference.PositionQuadraticMeshSum
public import TiltedIsing.Impl.Reference.PositionQuadraticContactDecomposition
import TiltedIsing.Impl.Reference.PositionQuarticCarryBudget
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # The normalized signed quadratic contact at finite period -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The signed one-vertex quadratic discrepancy is summable and its sum
costs the same mesh factor as a single row. The incoming and uncontracted
rows are counted in the same pretrim engineering units. -/
private theorem selectedPositionUncontractedQuadraticContact_sum_error_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (U : NativePositionWords labels) [hUF : ∀ n l, IsFiniteMeasure (U n l).variation] :
    ∀ (w : ℤˣ) (axis : Option (Fin 2)),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := packet7C3Parameters D
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun i => (1,i))
    let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
    let G := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let k (p : NativePositionShellTuple I 0 0) :
        {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
          0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k} :=
      ⟨fun _ => Finset.univ, by
        simp only [Finset.card_univ, Fintype.card_fin]
        exact (labels.positive _ (p 0)).trans_le
          (Finset.single_le_sum (fun l _ => Nat.zero_le (labels.degree _ (p l)))
            (Finset.mem_univ 0)), nativePositionSlotsBalanced_univ _⟩
    let K (p : NativePositionShellTuple I 0 0) :=
      nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) (k p)
    let dirs (p : NativePositionShellTuple I 0 0) := fun l => labels.directions _ (p l)
    let row (p : NativePositionShellTuple I 0 0) :=
      nativePositionUndividedTupleRow labels D g j L U p (k p)
    let rowMass (p : NativePositionShellTuple I 0 0) :=
      ordinaryJetMass T κ ρ (R/2) R ((K p).directions (dirs p)) (row p)
    let inputMass (p : NativePositionShellTuple I 0 0) :=
      ordinaryJetMass T κ ρ (R/2) R (dirs p 0) (U 0 (p 0))
    let rowContact (p : NativePositionShellTuple I 0 0) :=
      nativePositionContactAmplitude (m := 0) ((K p).trim (dirs p) (by decide))
        G (K p).colors 1 (row p) lab
    let inputContact (p : NativePositionShellTuple I 0 0) :=
      nativePositionContactAmplitude (m := 0) (nativePositionCarryTrim labels (p 0))
        G (labels.colors 0 (p 0)) 1 (U 0 (p 0)) lab
    (∀ p, IsFiniteMeasure (row p).variation) →
    (∑' p, (rowMass p + inputMass p)) < ⊤ → Real.pi / T ≤ R/2/2 → Real.pi ≤ L →
    (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n, hn⟩, w) ∈ lowShellModes c L j) →
    Summable (fun p => ‖J * (rowContact p - inputContact p)‖) ∧
    ‖∑' p, J * (rowContact p - inputContact p)‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
        (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * (∑' p, (rowMass p + inputMass p)) := by
  intro w axis D c T R Q lab J G k K dirs row rowMass inputMass rowContact inputContact
    hFin hMass hFine hPeriod hMode
  let C := ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
    (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ))
  have h (p : NativePositionShellTuple I 0 0) :
      ‖J * (rowContact p - inputContact p)‖ₑ ≤ C * (rowMass p + inputMass p) := by
    have hp := (ENNReal.le_tsum p).trans_lt hMass
    have hPairs : (K p).pairs = 0 := nativePositionFullRetainedSubset_pairs
      (fun l => labels.even _ (p l)) (fun l => labels.positive _ (p l)) _
    have hRow : rowMass p < ⊤ := (show rowMass p ≤ rowMass p + inputMass p from le_self_add).trans_lt hp
    have hInput : inputMass p < ⊤ := (show inputMass p ≤ rowMass p + inputMass p from le_add_self).trans_lt hp
    letI := hFin p
    exact selectedPositionUncontractedQuadraticContact_error_le P i g j hz hL κ ρ hκ hρ
      labels hDirs U p (k p) w axis hRow hInput hPairs hFine hPeriod hMode
  have hsum : (∑' p, ‖J * (rowContact p - inputContact p)‖ₑ) ≤
      C * (∑' p, (rowMass p + inputMass p)) := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum h
  exact ⟨tsum_enorm_ne_top_iff_summable_norm.mp
    (hsum.trans_lt (ENNReal.mul_lt_top (by dsimp [C]; finiteness) hMass)).ne,
    enorm_tsum_le_tsum_enorm.trans hsum⟩

/-- The ordinary quadratic mesh agrees with the normalized signed shell
contact up to the mesh and single-vertex errors. Both errors use the
same incoming activity. -/
theorem selectedPositionOrdinaryQuadraticTaylor_error_le_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      Real.pi / T L ≤ R/2/2 → Real.pi ≤ L →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation],
      (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y)
        ∂(U n l).variation) < ⊤) →
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      ∀ (w : ℤˣ) (axis : Option (Fin 2)),
      (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
        ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n, hn⟩, w) ∈ lowShellModes c L j) →
      ∀ (ρ A : ℝ), 0 < ρ → 0 < A →
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A → ρ * Real.sqrt (1/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 →
      let Ain := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let Pr := nativeReceivingLowModeProjection c L j
      let bs := basis (irDim c L)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let Y := fun l : I 0 => nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors 0 l) (labels.directions 0 l) (U 0 l)
      let E := ∑' l : I 0, ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U 0 l).variation
      ENNReal.ofReal θ * E ≤ 1/2 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute Ain) n)‖) →
      (∀ v, Summable fun l => ‖bs.coord v (Pr (Y l))‖) →
      (∀ v, HasSum (fun l => bs.coord v (Pr (Y l))) (bs.coord v (Pr Ain))) →
      let ζ := nativeDivisor D g (j+1)
      let G := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
      let B := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E + 8 * ENNReal.ofReal θ * E * E)
      let β := nativePositionLocalPairColors (decide (w = 1))
      let slope := axis.map fun i => ((1 : Fin 2), i)
      let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
        else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
      let C := ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T L*(R/2)*ρ^2))) *
        (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ))
      ‖ζ⁻¹ * nativePositionQuadraticMeshRead c L w axis (V (j+1) L) -
        J * nativePositionShellTaylorContacts labels
          (nativePositionShellGeometryT D g j L) G (nativeDivisor D g j) ζ U 0 (.inl (β, slope))‖ₑ ≤
        ‖ζ⁻¹‖ₑ * (C * ENNReal.ofReal (4/R^2) * B +
          C * (ENNReal.ofReal (4/R^2) * B + 4 * E)) := by
  classical
  obtain ⟨κf, hκf, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  obtain ⟨θ, Γ, N, κb, hθ, hΓ, hN, hκb, hBudget⟩ :=
    selectedPositionUndividedRows_engineeringBudget P
  refine ⟨θ, Γ, N, min κf κb, hθ, hΓ, hN, lt_min hκf hκb, ?_⟩
  intro i g j D R c T Q V hz L hL _ _ _ κ hκ hcap hFine hPeriod I labels hDirs U _ hU hUV hIR w axis hMode ρ A hρ hA hTree hRes hGram Ain Pr bs a Y E hsmall hVac hYs hY ζ G B β slope J C
  have hE : E < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (hsmall.trans_lt (by norm_num)).ne
      (ENNReal.ofReal_pos.mpr hθ).ne'
  have hB : B < ⊤ := by
    have := hE.ne
    dsimp only [B]
    finiteness
  have hM := hBudget i g j hz hL κ hκ.le (hcap.trans (min_le_right _ _)) labels hDirs U
    (ρ * Real.sqrt (1/2)) A (by positivity) hA hTree hRes hGram hsmall
  have hFinite {r : ℕ} (p : NativePositionShellTuple I 0 r) (k :
      {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :
      IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L U p k).variation := by
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    exact (hFin i g j hz hL κ hκ.le (hcap.trans (min_le_left _ _)) K 0
      (fun l => labels.directions _ (p l)) (fun l t => hDirs _ _ t)
      (fun l => labels.even _ (p l))
      (Fin.elim0 : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val)
      (fun _ => 1) 1 (fun l => U _ (p l)) (fun l => hU _ (p l))).1
  let q := nativePositionQuadraticMeshRead c L w axis (V (j+1) L)
  have hq := selectedPositionOrdinaryQuadraticMesh_hasSum_untrimmedRows P i g j hz hL
    labels hDirs U w axis hUV hIR hMode hVac hYs hY
  obtain ⟨hSeries, hMesh⟩ := nativePositionUndividedQuadratic_meshError_of_engineeringMass
    labels D g j hL κ ρ hκ hρ hFine hPeriod w axis hMode U (fun x => hFinite x.2.1 x.2.2)
    (hM.trans_lt hB) q hq
  let k (p : NativePositionShellTuple I 0 0) :=
    (nativePositionRetainedSubsetSlotsEquiv (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l))).symm
      (nativePositionFullRetainedSubset (fun l => labels.even _ (p l))
        (fun l => labels.positive _ (p l)) (fun l => labels.colors _ (p l)))
  have hPre := nativePositionOneVertex_pretrimMass_le_engineering labels D g j L κ ρ A
    hρ.le (by linarith only [hRes, hA]) U k
  have hPre' := hPre.trans (add_le_add (mul_le_mul' le_rfl
    ((ENNReal.le_tsum (f := fun r : ℕ => ∑' p : NativePositionShellTuple I 0 r,
      nativePositionUndividedTupleEngineeringMass labels D g j L κ (ρ * Real.sqrt (1/2)) U p) 0).trans
        hM)) le_rfl)
  have hPreFin := hPre'.trans_lt (show ENNReal.ofReal (4/R^2) * B + 4 * E < ⊤ from by
    have := hB.ne
    have := hE.ne
    finiteness)
  obtain ⟨hDiff, hCarry⟩ := selectedPositionUncontractedQuadraticContact_sum_error_le P i g j
    hz hL κ ρ hκ hρ labels hDirs U w axis (fun p => hFinite p (k p)) hPreFin hFine hPeriod hMode
  have hJ : J ≠ 0 := by
    dsimp only [J]
    split
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne') Complex.I_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (mul_pos (packet7InitialRadius_half_pos D) Q.sqrtDisc_pos).ne'
  have hTaylor := nativePositionQuadraticTaylor_sub_of_singleVertex labels D g j L U β slope
  dsimp only at hTaylor
  have hEq := hTaylor (by
    let e := Equiv.sigmaCongrRight fun r : ℕ =>
      Equiv.sigmaCongrRight fun p : NativePositionShellTuple I 0 r =>
        nativePositionRetainedSubsetSlotsEquiv (fun l => labels.even _ (p l))
          (fun l => labels.colors _ (p l))
    apply e.summable_iff.mp
    refine hSeries.of_norm.congr fun x => ?_
    rcases x with ⟨r, p, slots⟩
    have he : e ⟨r, p, slots⟩ = ⟨r, p,
      nativePositionRetainedSubsetSlotsEquiv (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) slots⟩ := rfl
    simp only [Function.comp_apply, he]
    rfl) (by
    refine (hDiff.of_norm.mul_left (J)⁻¹).congr fun p => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hJ, one_mul]
    rfl)
  let u := nativePositionUndividedQuadraticContacts labels D g j L U β slope
  let t := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
    G (nativeDivisor D g j) ζ U 0 (.inl (β, slope))
  change ‖ζ⁻¹ * q - J * t‖ₑ ≤ _
  rw [show ζ⁻¹ * q - J * t =
    ζ⁻¹ * (q - J * u) + J * (ζ⁻¹ * u - t) by ring]
  refine enorm_add_le _ _ |>.trans ?_
  rw [enorm_mul, hEq, ← mul_assoc, mul_comm (J) (ζ⁻¹), mul_assoc,
    ← tsum_mul_left, enorm_mul, ← mul_add]
  apply mul_le_mul' le_rfl (add_le_add ?_ ?_)
  · exact hMesh.trans (mul_le_mul' le_rfl hM)
  · exact hCarry.trans (mul_le_mul' le_rfl hPre')

end TiltedIsing.Impl.Reference.Packet7R1
