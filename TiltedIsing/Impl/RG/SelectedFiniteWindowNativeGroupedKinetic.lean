-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCutRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel

/-! # The generated native kinetic read on grouped retained cuts -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann PlaneContract

/-- At the generated incoming ratio, the signed grouped cuts of the masked
ordinary input reconstruct the second kinetic test of the native successor. -/
theorem nativeOrdinary_kinetic_hasSum_of_groupedCuts
    (w : Window) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (hU : ∀ v : SelectedScalarInputWord, IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight
      (packet7C3Parameters w.D) packet7C3UVProfile (packet7InitialRadius w.D)
      packet7Gaussian g w.L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum w.D g w.L k ≠ 0)
    (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ w.L) :
    let D := w.D
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c/2*w.L
    haveI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := gmt20NativeShellInput P c w.L z (V j w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let Y (q : SelectedScalarInputWord) := nativeSuccessorPairedJetWord c w.L T a
      (Prod.fst ∘ q.2) (selectedPlaneDirections ∘ q.2) (U q.1.val 0 q.2 Fin.elim0)
    let G := selectedTorusGeometryAtRatio D z j w.L
    let read (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      nativeKineticTestTwo c w.L (nativeSuccessorPairedJetWord c w.L T a K.colors
        (K.directions fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
        (finiteWindowGroupedOrdinaryCutAt G U p.2))
    Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g w.L j)
      (substitute X) r)‖) →
    (∀ u, HasSum (fun q => (basis _).coord u (Q (Y q))) ((basis _).coord u (Q X))) →
    Summable read →
    HasSum read (nativeKineticTestTwo c w.L (V (j+1) w.L)) := by
  classical
  intro D c P T a z V X Q Y G read hVac hY hAbs
  haveI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) w.pos⟩
  let labels : NativePositionWordLabels (fun _ => SelectedScalarInputWord) :=
    ⟨fun _ q => q.1.val, fun _ q => Prod.fst ∘ q.2, fun _ q => selectedPlaneDirections ∘ q.2,
      fun _ q => q.1.property.1, fun _ q => q.1.property.2⟩
  let rows : NativePositionWords labels :=
    fun m q => U q.1.val m.val q.2 (fun _ => 0)
  have hcol : (Fin.elim0 : Fin 0 → Fin 3) = fun _ => 0 := Subsingleton.elim _ _
  have hword (q : SelectedScalarInputWord) : rows 0 q = U q.1.val 0 q.2 Fin.elim0 := by
    rw [hcol]
    rfl
  have hread := nativePositionOrdinaryKineticTest_hasSum_tupleReads labels D g j w.pos rows
    hUV hIR hSize hVac
    (fun u => by simpa only [hword] using (hY u).summable.norm)
    (fun u => by simpa only [hword] using hY u)
  let S (r : ℕ) (p : Fin (r+1) → SelectedScalarInputWord) :=
    nativePositionTupleCumulantRead labels D g j w.L rows 0 p (nativeKineticTestTwo c w.L)
  have hCut (r : ℕ) (p : Fin (r+1) → SelectedScalarInputWord) :
      HasSum (fun k : FiniteWindowPositiveCut p => read ⟨r,p,k⟩) (S r p) := by
    haveI (k : Fin (r+1)) : IsFiniteMeasure
        (U (p k).1.val 0 (p k).2 Fin.elim0).variation := hU (p k)
    have h := auxiliaryOrdinaryTuple_kinetic_eq_retainedCuts_atRatio w z j
      (fun k => (p k).1.property.1) (fun k => Prod.fst ∘ (p k).2)
      (fun k => selectedPlaneDirections ∘ (p k).2)
      (fun k => U (p k).1.val 0 (p k).2 Fin.elim0)
    have hzero : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
    simp only [hzero, finiteWindowTransferWord_zeroTransfer_eq_paired] at h
    have hSum : (∑ k : FiniteWindowPositiveCut p, read ⟨r,p,k⟩) = S r p := by
      calc
        _ = _ := h
        _ = _ := by
          have hInput (k : Fin (r+1)) :
              (let input (m : Fin 2) := nativeSuccessorPairedJetWord
                (packet7InitialRadius D) w.L (packet7InitialRadius D / 2 * w.L)
                (Real.sqrt ((packet7InitialRadius D / 2)^3 *
                  (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
                (Prod.fst ∘ (p k).2) (selectedPlaneDirections ∘ (p k).2) (rows m (p k))
               input (nativePositionTupleSector 0 k) = input 0) := by
            dsimp only
            exact congrArg (fun m => nativeSuccessorPairedJetWord
              (packet7InitialRadius D) w.L (packet7InitialRadius D / 2 * w.L)
              (Real.sqrt ((packet7InitialRadius D / 2)^3 *
                (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
              (Prod.fst ∘ (p k).2) (selectedPlaneDirections ∘ (p k).2) (rows m (p k)))
              (nativePositionTupleSector_zero k)
          simp only [S, nativePositionTupleCumulantRead, ite_true, nativePositionTupleSector_zero,
            one_pow, Finset.prod_const_one, mul_one, labels, hInput, hword, nativeReceivingCovariance,
            Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, ← mul_assoc]
          rw [mul_comm ((r.factorial : ℂ)⁻¹), Nat.cast_succ]
    exact hSum ▸ hasSum_fintype _
  apply hread.sigma_of_hasSum _ hAbs
  intro r
  have h := (hAbs.sigma_factor r).hasSum.sigma (hCut r)
  exact h.tsum_eq ▸ (hAbs.sigma_factor r).hasSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
