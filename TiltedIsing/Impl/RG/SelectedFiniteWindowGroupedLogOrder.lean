-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAllocatedTransfer
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Fixed logarithmic orders on the actual grouped incoming words -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Retain a positive balanced subset of the ordered fields of a tuple. -/
abbrev FiniteWindowPositiveCut {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord) :=
  {S : ∀ i, Finset (Fin (p i).1.val) //
    0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced (fun i => Prod.fst ∘ (p i).2) S}

/-- The native row data of a positive cut, with the input order unchanged. -/
@[expose] noncomputable def finiteWindowGroupedCut {r : ℕ}
    (p : Fin (r+1) → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p) :=
  nativePositionRetainedSubsetOfSlots (fun i => (p i).1.property.1)
    (fun i => Prod.fst ∘ (p i).2) S

/-- The untrimmed signed measure of a grouped tuple and retained cut.
The row carries the logarithmic factorial through its coefficient constructor. -/
@[expose] noncomputable def finiteWindowGroupedCutMeasure {r m : ℕ}
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (alloc : Fin m → Fin (r+1))
    (p : Fin (r+1) → SelectedScalarInputWord) (S : FiniteWindowPositiveCut p) :
    VM (finiteWindowGroupedCut p S).degree m :=
  let keep := finiteWindowAllocationSlots alloc
  let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
  (finiteWindowGroupedCut p S).coefficient G 0
    (fun i => selectedPlaneDirections ∘ (p i).2) keep
    (fun i => U (p i).1.val (finiteWindowAllocationDegree alloc i) (p i).2
      (fun l => col (keep.symm ⟨i,l⟩))) (fun _ => 1) ((r+1 : ℂ)⁻¹)

/-- The exact fixed logarithmic order for one source allocation follows
from the incoming grouped readouts and a mass bound on its retained cuts. -/
theorem finiteWindowGroupedLogOrder_hasSum_of_incoming
    {r m : ℕ} (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ s R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (alloc : Fin m → Fin (r+1))
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let I := Σ p : Fin (r+1) → SelectedScalarInputWord, FiniteWindowPositiveCut p
    let K (a : I) := finiteWindowGroupedCut a.1 a.2
    let d (a : I) := (K a).directions (fun i => selectedPlaneDirections ∘ (a.1 i).2)
    let ν (a : I) := finiteWindowGroupedCutMeasure w g j U col alloc a.1 a.2
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ f n β χ, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n β χ).variation) →
    ∀ X : Fin (r+1) → Alg (irDim c w.L),
      (∀ i v, HasSum (fun p => b.coord v (Q (finiteWindowAllocatedTransferWord w U col q alloc i p)))
        (b.coord v (Q (X i)))) →
      (∀ A, b.coord u (Q A) = b.coord u A) →
      nativeJetFamilyMass (fun a : I => (K a).degree) T κ ρ s R d ν < ⊤ →
      HasSum (fun a : I => b.coord u (finiteWindowTransferWord w (K a).colors (d a) q (ν a)))
        (((r+1).factorial : ℂ)⁻¹ * b.coord u (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal C) (fun i => splitAlg (substitute (X i)))))) := by
  intro c T C Q b I K d ν hNeutral hV X hRows hMask hMass
  let keep := finiteWindowAllocationSlots alloc
  let src := finiteWindowAllocationDegree alloc
  let V (i : Fin (r+1)) (v : SelectedScalarInputWord) :=
    U v.1.val (src i) v.2 (fun l => col (keep.symm ⟨i,l⟩))
  letI (i : Fin (r+1)) (v : SelectedScalarInputWord) : IsFiniteMeasure (V i v).variation :=
    hV _ _ _ _ v.1.property.1 v.1.property.2 (by
      change Fintype.card {l : Fin m // alloc l = i} ≤ m
      simpa only [Fintype.card_fin] using
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
          Fintype.card {l : Fin m // alloc l = i} ≤ Fintype.card (Fin m)))
  exact packet8_finiteWindowTransferOrder_hasSum_of_maskedRows_and_mass w g j κ ρ s R hκ hρ hs
    (I := fun _ => SelectedScalarInputWord)
    (fun _ v => v.1.val) (fun _ v => v.1.property.1) (fun _ v => Prod.fst ∘ v.2)
    (fun _ v => selectedPlaneDirections ∘ v.2)
    (fun _ v l => PlaneContract.selectedPlaneDirections_length_le_two (v.2 l))
    V keep q u hu hNeutral X hRows hMask hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
