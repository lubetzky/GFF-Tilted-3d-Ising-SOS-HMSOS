-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedProfile
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Signed transfer tests of grouped receiving words -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Grouping positive rows by their ordered word commutes with transfer testing
on the receiving mask and preserves absolute summability of the original
coordinate reads. -/
theorem finiteWindowGroupedTransfer_hasSum_of_mass
    {I : Type*} [Countable I] {m : ℕ} (w : Window) (j : ℕ) (κ ρ s r : ℝ)
    [Fact (0 < r*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (p : I → SectorWord m) (hpos : ∀ i, 0 < (p i).1) (row : ∀ i, VM (p i).1 m)
    (v : ∀ y : SectorWord m, VM y.1 m)
    (q : Fin m → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let dirs (y : SectorWord m) := selectedPlaneDirections ∘ y.2.1
    let mass := nativeJetFamilyMass (fun i => (p i).1) T κ ρ s r (fun i => dirs (p i)) row
    let test (y : SectorWord m) (V : VM y.1 m) :=
      (basis _).coord u (nativeReceivingLowModeProjection c w.L j
        (finiteWindowTransferWord w (Prod.fst ∘ y.2.1) (dirs y) q V))
    mass < ⊤ →
    nativeJetFamilyMass (fun y : SectorWord m => y.1) T κ ρ s r dirs v ≤ mass →
    (∀ y E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {y} => (cast (congrArg (fun z : SectorWord m => VM z.1 m)
        (show p i.val = y from i.property)) (row i.val)) E) (v y E)) →
    HasSum (fun y => test y (v y)) (∑' i, test (p i) (row i)) ∧
      Summable (fun i => ‖test (p i) (row i)‖) := by
  intro c T dirs mass test hMass hv hSetwise
  classical
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let P (y : SectorWord m) (x : Pos y.1 m) :=
    ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (q l))⁻¹
  have hP (y : SectorWord m) : Measurable (P y) := by
    unfold P
    apply Finset.measurable_prod
    intro l _
    simp_rw [finiteWindowTransferCharacter_inv_eq_fourier]
    unfold dot
    fun_prop
  have hBound (y : SectorWord m) (x : Pos y.1 m) : ‖P y x‖ ≤ 1 := by
    simp only [P, norm_prod, finiteWindowTransferCharacter_inv_eq_fourier,
      Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, le_refl]
  obtain ⟨hGroup, hAbs⟩ :=
    finiteWindowGroupedProfileCoord_hasSum_of_mass c w.L T κ ρ s r hκ hρ hs a u p hpos row v
      P (fun _ => 1) hP hBound hMass hv hSetwise
  obtain ⟨μ, _, hMask⟩ := coord_receivingProjection c w.L j u
  have hTest (y : SectorWord m) (V : VM y.1 m) :
      test y V = μ * ∫ᵛ x, P y x * nativeOrdinaryLabelledRetainedRead c w.L T a
        ((basis _).coord u) (Prod.fst ∘ y.2.1)
        (fun i => (dirs y i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V] := by
    change (basis (irDim c w.L)).coord u (nativeReceivingLowModeProjection c w.L j
      (finiteWindowTransferWord w (Prod.fst ∘ y.2.1) (dirs y) q V)) = _
    rw [hMask, finiteWindowTransferWord_coord]
    congr 1
    apply congrArg (fun F : Pos y.1 m → ℂ => ∫ᵛ x, F x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V])
    funext x
    exact mul_comm _ _
  simp only [hTest]
  rw [tsum_mul_left]
  refine ⟨hGroup.mul_left μ, ?_⟩
  simpa only [norm_mul] using hAbs.mul_left ‖μ‖

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
