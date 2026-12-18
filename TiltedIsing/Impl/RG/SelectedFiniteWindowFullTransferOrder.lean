-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferTupleCoefficient
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing

/-! # Signed untrimmed receiving order on full coordinates -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Sum the positive retained subset rows of a fixed logarithmic order,
using the full incoming word sums of its allocated vertices and one
weighted mass cap for the entire outgoing subset family. -/
theorem packet8_finiteWindowTransferOrder_hasSum_of_fullRows_and_mass
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ s R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {r m : ℕ} {I : Fin (r+1) → Type} {src : Fin (r+1) → ℕ}
    (f : ∀ i, I i → ℕ) (hf : ∀ i v, Even (f i v))
    (β : ∀ i v, Fin (f i v) → Bool × Bool) (dirs : ∀ i v, Fin (f i v) → List (Fin 2))
    (hDirs : ∀ i v l, (dirs i v l).length ≤ 2)
    (U : ∀ i v, VectorMeasure ((Fin (f i v) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i v, IsFiniteMeasure (U i v).variation]
    (keep : Fin m ≃ Σ i, Fin (src i)) (q : Fin m → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let b := basis (irDim c w.L)
    let W (i : Fin (r+1)) (v : I i) :=
      finiteWindowTransferWord w (β i v) (dirs i v) (fun l => q (keep.symm ⟨i,l⟩)) (U i v)
    let Valid (p : ∀ i, I i) := {S : ∀ i, Finset (Fin (f i (p i))) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced (fun i => β i (p i)) S}
    let K (p : ∀ i, I i) (S : Valid p) :=
      nativePositionRetainedSubsetOfSlots (fun i => hf i (p i)) (fun i => β i (p i)) S
    let Index := Σ p, Valid p
    let d (a : Index) := (K a.1 a.2).directions (fun i => dirs i (a.1 i))
    let ν (a : Index) := (K a.1 a.2).coefficient G 0 (fun i => dirs i (a.1 i)) keep
      (fun i => U i (a.1 i)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
    let tested (a : Index) := b.coord u (finiteWindowTransferWord w (K a.1 a.2).colors (d a) q (ν a))
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    ∀ X : Fin (r+1) → Alg (irDim c w.L),
      (∀ i v, HasSum (fun l => b.coord v (W i l)) (b.coord v (X i))) →
      nativeJetFamilyMass (fun a : Index => (K a.1 a.2).degree) T κ ρ s R d ν < ⊤ →
      HasSum tested (((r+1).factorial : ℂ)⁻¹ * b.coord u
        (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (X i)))))) := by
  classical
  intro c T C G b W Valid K Index d ν tested hNeutral X hRows hMass
  let finiteRows (a : Index) : IsFiniteMeasure (ν a).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ s R hκ hρ hs
      (K a.1 a.2).degree_pos (d a) (ν a) ((ENNReal.le_tsum a).trans_lt hMass)
  have hD (a : Index) (l : Fin (K a.1 a.2).degree) : (d a l).length ≤ 2 :=
    hDirs ((K a.1 a.2).pick (.inr (.inr l))).1 _ _
  obtain ⟨E, hE, hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass
    w (fun a : Index => (K a.1 a.2).degree) κ ρ s R hκ hρ hs u hu
    (fun a => (K a.1 a.2).colors) d hD ν hMass
  have hAbs : Summable (fun a => ‖tested a‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp ((ENNReal.tsum_le_tsum (hBound q)).trans_lt hE).ne
  let pair (p : ∀ i, I i) := ((r+1).factorial : ℂ)⁻¹ * b.coord u
    (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (W i (p i))))))
  have hTuple (p : ∀ i, I i) : HasSum (fun S : Valid p => tested ⟨p,S⟩) (pair p) := by
    have hEq : (∑ S : Valid p, tested ⟨p,S⟩) = pair p :=
      packet8_finiteWindowTransferTuple_coord_eq_logCoefficients w g j
        (fun i => hf i (p i)) (fun i => β i (p i)) (fun i => dirs i (p i)) keep q
        (fun i => U i (p i)) u hu hNeutral
    exact hEq ▸ hasSum_fintype _
  have hMultilinear := hasSum_basis_multilinear_of_slotCoordinates b
    (centeredCumulantTest (Matrix.diagonal C) (b.coord u)) W X
    (fun i v => (hRows i v).summable.norm) hRows
  have hOuter := (hMultilinear.mul_left (((r+1).factorial : ℂ)⁻¹))
  simp only [centeredCumulantTest_apply] at hOuter
  exact hOuter.sigma_of_hasSum hTuple hAbs.of_norm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
