-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactAggregateRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactRawPrice

/-! # The outgoing one-mark batch with signed aggregate contacts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann PlaneContract

private theorem hasSum_sigmaBranches_of_replacedContacts
    {I C : Type*} {B : I → Type*} (f : (Σ i, B i ⊕ Unit) → ℂ) (g : C → ℂ)
    {Z S : ℂ} (h : HasSum f Z) (hRaw : HasSum (fun p => f ⟨p,.inr ()⟩) S)
    (hContact : HasSum g S) :
    HasSum (Sum.elim (fun p : Σ i, B i => f ⟨p.1,.inl p.2⟩) g) Z := by
  let e : ((Σ i, B i) ⊕ I) ≃ (Σ i, B i ⊕ Unit) :=
    { toFun := Sum.elim (fun p => ⟨p.1,.inl p.2⟩) (fun i => ⟨i,.inr ()⟩)
      invFun := fun p => match p with
        | ⟨i,.inl k⟩ => .inl ⟨i,k⟩
        | ⟨i,.inr ()⟩ => .inr i
      left_inv := by rintro (p | i) <;> rfl
      right_inv := by rintro ⟨i, p | ⟨⟩⟩ <;> rfl }
  let branch (p : Σ i, B i) := f ⟨p.1,.inl p.2⟩
  let atom (p : I) := f ⟨p,.inr ()⟩
  have hOriginal : HasSum (Sum.elim branch atom) Z :=
    (e.hasSum_iff.mpr h).congr_fun fun p => by cases p <;> rfl
  have hBranch : Summable branch := hOriginal.summable.comp_injective Sum.inl_injective
  have hTotal : HasSum (Sum.elim branch atom) ((∑' p, branch p) + S) :=
    hBranch.hasSum.sum hRaw
  have hZ : Z = (∑' p, branch p) + S := hOriginal.unique hTotal
  rw [hZ]
  exact hBranch.hasSum.sum hContact

/-- The one-mark batch retains its Taylor branches and uses one signed
aggregate per local contact label. Its sum on a conserving coordinate
is the original divided successor read. -/
theorem finiteWindowGroupedMarkedTrim_hasSum_of_aggregateContacts
    (w : Window) (g : ℝ) (j : ℕ) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (q : Fin 1 → ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (Z : ℂ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    haveI : Fact (0 < T) := ⟨hT⟩
    haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let ζ := 1 + zAt w g (j+1)
    let I := Σ r, FiniteWindowFirstCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2
    let ν (p : I) := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
    let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo ((K p).directions (dirs p))
      (K p).degree_even (K p).degree_pos (show 1 ≤ 2 by decide)
    let row (p : Σ p : I, (trim p).Branch ⊕ Unit) :=
      finiteWindowOneMarkTrimBranch (trim p.1) (nativePositionTrimGeometryT T R hR) ζ (ν p.1) p.2
    let read (p : Σ p : I, (trim p).Branch ⊕ Unit) :=
      (basis _).coord u (finiteWindowTransferWord w (K p.1).colors (row p).1 q (row p).2)
    let labels := nativePositionLocalWordLabels
    let contact (l : NativePositionLocalLabel 1) :=
      (basis _).coord u (finiteWindowTransferWord w (labels.colors 1 l) (labels.directions 1 l) q
        (VectorMeasure.dirac (0 : Pos (labels.degree 1 l) 1)
          (finiteWindowGroupedMarkedRestoredAmplitude w g j U col l)))
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    nativeJetFamilyMass (fun p : I => (K p).degree) T κ a R R (fun p => (K p).directions (dirs p)) ν < ⊤ →
    HasSum read Z →
    HasSum (Sum.elim (fun p : Σ p : I, (trim p).Branch => read ⟨p.1,.inl p.2⟩) contact) Z := by
  intro c T R hR hT ζ I K dirs ν trim row read labels contact hNeutral hMass hRead
  have hAmps (l : NativePositionLocalLabel 1) :=
    finiteWindowGroupedMarkedRestoredTerm_summable_of_rawMass w g j κ a hκ ha U col l hMass
  have hRaw := finiteWindowGroupedMarkedRestoredReads_hasSum_of_summableAmplitudes
    w g j U col q u hNeutral hAmps
  exact hasSum_sigmaBranches_of_replacedContacts read contact hRead hRaw (hasSum_fintype contact)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
