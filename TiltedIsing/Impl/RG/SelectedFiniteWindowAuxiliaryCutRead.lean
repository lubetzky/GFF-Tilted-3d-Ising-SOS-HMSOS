-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLogOrder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticSeries
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.PositionSubsetPairing
import TiltedIsing.Impl.Reference.PositionSubsetReadout
import TiltedIsing.Impl.Reference.PositionUndividedKinetic

/-! # Signed auxiliary cumulant coordinates on the retained cuts -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem auxiliaryCutSigma_hasSum {I : Type*} {J : I → Type*}
    (F : (Σ i, J i) → ℂ) (hF : Summable F) (S : I → ℂ)
    (hS : ∀ i, (∑' k, F ⟨i,k⟩) = S i) :
    HasSum F (∑' i, S i) := by
  have hRow (i : I) : HasSum (fun k => F ⟨i,k⟩) (S i) :=
    (hS i) ▸ (hF.sigma_factor i).hasSum
  rw [(hF.hasSum.sigma hRow).tsum_eq]
  exact hF.hasSum

/-- At any auxiliary period and prescribed incoming ratio, the signed
ordinary cut measures read the actual Gaussian logarithmic order.
The rooted and vertex-count factorials occur once on each cut. -/
theorem auxiliaryOrdinaryTuple_coord_eq_retainedCuts_atRatio
    (w : Window) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j z
    let G := selectedTorusGeometryAtRatio w.D z j w.L
    let Valid := {S : ∀ i, Finset (Fin (f i)) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
    let K (S : Valid) := nativePositionRetainedSubsetOfSlots hf β S
    let keep : Fin 0 → Σ i : Fin (r+1), Fin 0 := Fin.elim0
    let ν (S : Valid) := (K S).coefficient G 0 dirs keep U (fun _ => 1) ((r+1 : ℂ)⁻¹)
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
    let X i := nativeSuccessorPairedJetWord c w.L T
      (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc))⁻¹ (β i) (dirs i) (U i)
    (∑ S, (basis _).coord u (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν S))) =
      ((r+1).factorial : ℂ)⁻¹ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (fun i => splitAlg (substitute (X i))))) := by
  classical
  intro c T C G Valid K keep ν hNeutral X
  let p : Fin 0 → ℤ × ℤ := Fin.elim0
  have hNeutral' (x : ℝ × ℝ) : (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (p l) := by simpa using hNeutral x
  let read := (basis (irDim c w.L)).coord u
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let e : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let Hs (S : Valid) := JetKernelOneStepWickHistories
    (K S).occurrences.blackVertex (K S).occurrences.whiteVertex
  let row (S : Valid) (H : Hs S) := nativePositionPlacedHistoryRow G (K S).occurrences
    (K S).pick H 0 (fun l => (β ((K S).pick (.inl l)).1 ((K S).pick (.inl l)).2).1)
    (fun l => (β ((K S).pick (.inr (.inl l))).1 ((K S).pick (.inr (.inl l))).2).1)
    dirs keep (.inl ⟨0,(K S).degree_pos⟩) U 1
  let F (S : Valid) (x : (Fin (K S).degree ⊕ Fin 0) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a read (K S).colors
      (fun l => ((K S).directions dirs l).map e) (x ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (p l))⁻¹
  have hHist (S : Valid) (H : Hs S) : IsFiniteMeasure (row S H).variation :=
    (auxiliaryPlacedHistory_integral_atRatio w.D w.L w.pos z j (K S).occurrences (K S).pick H 0
      (fun l => (β ((K S).pick (.inl l)).1 ((K S).pick (.inl l)).2).1)
      (fun l => (β ((K S).pick (.inr (.inl l))).1 ((K S).pick (.inr (.inl l))).2).1)
      dirs keep (.inl ⟨0,(K S).degree_pos⟩) U 1
      (fun _ => 0) measurable_const 0 (fun _ => by simp)).1
  have hFin (S : Valid) : IsFiniteMeasure (ν S).variation := by
    dsimp only [ν]
    rw [nativePositionSubsetCoefficient_eq_scaledHistorySum]
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  have hm (S : Valid) : Measurable (F S) ∧ ∃ B : ℝ, ∀ y, ‖F S y‖ ≤ B :=
    finiteWindowTransferTest_measurable_bounded c w.L T a u
      (K S).colors (fun l => ((K S).directions dirs l).map e) p
  let scale : ℂ := ((r+1).factorial : ℂ)⁻¹
  have hNorm : ((r+1 : ℂ)⁻¹) * (r.factorial : ℂ)⁻¹ = scale := by
    dsimp only [scale]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev, mul_comm]
  have hRow (S : Valid) :
      read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν S)) =
        (T : ℂ)^2 * (scale * ∑ H : Hs S, ∫ᵛ y, F S y
          ∂[ContinuousLinearMap.mul ℝ ℂ; row S H]) := by
    let : IsFiniteMeasure (ν S).variation := hFin S
    have hRead := finiteWindowTransferWord_coord_eq_area_mul_pinned w (K S).colors
      ((K S).directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν S) u hNeutral'
    change _ = (T : ℂ)^2 * (∫ᵛ y, F S y ∂[ContinuousLinearMap.mul ℝ ℂ; ν S]) at hRead
    rw [hRead]
    congr 1
    obtain ⟨hMeas, B, hBound⟩ := hm S
    have hPair := (K S).coefficient_pair_eq_historySum_of_finiteRows G 0 dirs keep U
      (fun _ => 1) ((r+1 : ℂ)⁻¹) (F S) hMeas B hBound (hHist S)
    simpa only [ν, one_pow, Finset.prod_const_one, mul_one, hNorm, row, Hs] using hPair
  have hRaw := auxiliaryOrdinaryTuple_coord_eq_positiveHistories_atRatio w.D w.L w.pos z j hf β dirs U u hu hNeutral
  have hRaw' : read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i))))) =
      (T : ℂ)^2 * ∑ S : Valid, ∑ H : Hs S, ∫ᵛ y, F S y
        ∂[ContinuousLinearMap.mul ℝ ℂ; row S H] := by
    simpa only [F, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hRaw
  change (∑ S, read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν S))) =
    scale * read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i)))))
  simp only [hRow]
  rw [hRaw', Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => mul_left_comm _ _ _

/-- Summing the cut measures under the auxiliary kinetic stencil
recovers the ordinary logarithmic cumulant before field division. -/
theorem auxiliaryOrdinaryTuple_kinetic_eq_retainedCuts_atRatio
    (w : Window) (z : ℂ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j z
    let G := selectedTorusGeometryAtRatio w.D z j w.L
    let Valid := {S : ∀ i, Finset (Fin (f i)) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
    let K (S : Valid) := nativePositionRetainedSubsetOfSlots hf β S
    let keep : Fin 0 → Σ i : Fin (r+1), Fin 0 := Fin.elim0
    let ν (S : Valid) := (K S).coefficient G 0 dirs keep U (fun _ => 1) ((r+1 : ℂ)⁻¹)
    let X i := nativeSuccessorPairedJetWord c w.L T
      (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc))⁻¹ (β i) (dirs i) (U i)
    (∑ S, nativeKineticTestTwo c w.L (finiteWindowTransferWord w (K S).colors
      ((K S).directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν S))) =
      ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c w.L
        (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (X i))))) := by
  classical
  intro c T C G Valid K keep ν X
  let Y := phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => splitAlg (substitute (X i))))
  exact nativeKineticTestTwo_of_neutralCoords c w.L T (Finset.univ : Finset Valid)
    (fun S => finiteWindowTransferWord w (K S).colors ((K S).directions dirs) Fin.elim0 (ν S))
    Y _ (fun u hu hNeutral => auxiliaryOrdinaryTuple_coord_eq_retainedCuts_atRatio w z j hf β dirs U u hu
      hNeutral)

/-- The actual auxiliary ordinary kinetic read is the signed sum of
the retained cuts of the grouped masked input. The prescribed ratios
belong to the fixed physical window and there is no outgoing division. -/
theorem finiteWindowOrdinary_kinetic_hasSum_of_auxiliaryGroupedCuts
    (w : Window) (g B : ℝ) (j : ℕ) (hB : 0 < B)
    (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ B)
    (hScalar : scalarPart (ordinary w g j B) = 0)
    (U : SelectedPlaneWords) (hU : ∀ v : SelectedScalarInputWord,
      IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let T := c/2*B
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let G := selectedTorusGeometryAtRatio w.D z j B
    let C := P.shellCovariance c B j z
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := (K k).coefficient G 0 (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (Fin.elim0 : Fin 0 → Σ _ : Fin (k.1+1), Fin 0)
      (fun i => U (k.2.1 i).1.val 0 (k.2.1 i).2 Fin.elim0) (fun _ => 1) ((k.1+1 : ℂ)⁻¹)
    let read (k : I) := nativeKineticTestTwo c B
      (finiteWindowTransferWord aux (K k).colors (d k) Fin.elim0 (ν k))
    (∀ u, HasSum (fun v => (basis _).coord u (Q (Y v))) ((basis _).coord u (Q X))) →
    Summable (fun r => ‖scalarPart (stepLogCoefficient C (substitute X) r)‖) →
    Summable read →
    HasSum read (nativeKineticTestTwo c B (ordinary w g (j+1) B)) := by
  classical
  intro c P aux T z Q X G C Y I K d ν read hY hVac hAbs
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
  let S (r : ℕ) (p : Fin (r+1) → SelectedScalarInputWord) :=
    ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c B
      (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Y (p i))))))
  have hOrder := finiteWindowOrdinary_kinetic_hasSum_of_auxiliaryMaskedRows
    w g B j hB hSize hScalar Y (fun u => (hY u).summable.norm) hY hVac
  have hCut (r : ℕ) (p : Fin (r+1) → SelectedScalarInputWord) :
      (∑' s : FiniteWindowPositiveCut p, read ⟨r,p,s⟩) = S r p := by
    letI (i : Fin (r+1)) : IsFiniteMeasure
        (U (p i).1.val 0 (p i).2 Fin.elim0).variation := hU (p i)
    rw [tsum_fintype]
    have hp : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
    unfold S Y
    simp only [hp, finiteWindowTransferWord_zeroTransfer_eq_paired]
    have h := auxiliaryOrdinaryTuple_kinetic_eq_retainedCuts_atRatio aux z j
      (fun i => (p i).1.property.1) (fun i => Prod.fst ∘ (p i).2)
      (fun i => selectedPlaneDirections ∘ (p i).2)
      (fun i => U (p i).1.val 0 (p i).2 Fin.elim0)
    simpa only [hp, finiteWindowTransferWord_zeroTransfer_eq_paired, read, K, d, ν,
      finiteWindowGroupedCut] using h
  apply hOrder.sigma_of_hasSum _ hAbs
  intro r
  change HasSum (fun k : FiniteWindowGroupedCutIndex r => read ⟨r,k⟩) (∑' p, S r p)
  exact auxiliaryCutSigma_hasSum (fun k : FiniteWindowGroupedCutIndex r => read ⟨r,k⟩)
    (hAbs.sigma_factor r) (S r) (hCut r)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
