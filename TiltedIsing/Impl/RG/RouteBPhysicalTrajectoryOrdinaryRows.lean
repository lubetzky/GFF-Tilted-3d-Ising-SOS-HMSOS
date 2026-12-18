-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryRowSumAction
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The ordinary successor rows as a signed fibre sum of the alternated action

For a family of rows `row b` of the sector word `lab b` (source degree `0`), the setwise sum read
on every receiving fibre gives the alternated action of the table, as a sum over the rows of the
receiving degree `f`.  The staged ordinary plane step is a statement of this form, with the rows
the Taylor branches of the grouped cuts and the restored Dirac contacts. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The rows of receiving degree `f`. -/
abbrev RowsOfDegree {S : Type*} (lab : S → SectorWord 0) (f : ℕ) := {b : S // (lab b).1 = f}

/-- The receiving label of a sector word of degree `f`. -/
@[expose] noncomputable def sectorTagOf {f : ℕ} (w : SectorWord 0) (h : w.1 = f) : ReceiverLegs f :=
  cast (congrArg ReceiverLegs h) w.2.1

/-- The receiving label of a row of degree `f`. -/
@[expose] noncomputable def rowsTag {S : Type*} (lab : S → SectorWord 0) (f : ℕ)
    (b : RowsOfDegree lab f) : ReceiverLegs f := sectorTagOf (lab b.val) b.property

/-- The row of degree `f`, as a measure with `f` fields. -/
@[expose] noncomputable def rowsRow {S : Type*} (lab : S → SectorWord 0)
    (row : ∀ b, VM (lab b).1 0) (f : ℕ) (b : RowsOfDegree lab f) : VM f 0 :=
  cast (congrArg (VM · 0) b.property) (row b.val)

theorem sectorTagOf_eq_iff {f : ℕ} (w : SectorWord 0) (h : w.1 = f) (β : ReceiverLegs f) :
    w = ⟨f, β, Fin.elim0⟩ ↔ sectorTagOf w h = β := by
  obtain ⟨n, β', c⟩ := w
  change n = f at h
  subst h
  have hc : c = Fin.elim0 := Subsingleton.elim _ _
  subst hc
  simp [sectorTagOf]

/-- The receiving fibre of the rows of degree `f`, as a fibre of the label map. -/
@[expose] noncomputable def rowsFibreEquiv {S : Type*} (lab : S → SectorWord 0) (f : ℕ)
    (β : ReceiverLegs f) :
    {r : RowsOfDegree lab f // rowsTag lab f r = β} ≃ (lab ⁻¹' {⟨f, β, Fin.elim0⟩}) where
  toFun r := ⟨r.val.val, (sectorTagOf_eq_iff _ r.val.property β).mpr r.property⟩
  invFun r :=
    let h : (lab r.val).1 = f := congrArg Sigma.fst (show lab r.val = ⟨f, β, Fin.elim0⟩ from r.property)
    ⟨⟨r.val, h⟩, (sectorTagOf_eq_iff _ h β).mp r.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The signed rows sum to the alternated action of the table they sum to setwise. -/
theorem rows_hasSum {S : Type*} [Countable S] (D : AdaptedInfraredCutoffData)
    (lab : S → SectorWord 0) (row : ∀ b, VM (lab b).1 0) (Y' : SelectedPlaneWords) (f : ℕ)
    (hMass : ∀ q : SectorWord 0, (∑' i : lab ⁻¹' {q},
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) i.property) (row i.val)).variation univ) < ⊤)
    (hSet : ∀ (q : SectorWord 0) E, MeasurableSet E → HasSum (fun i : lab ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) i.property) (row i.val)) E)
      (Y' q.1 0 q.2.1 q.2.2 E))
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) :
    HasSum (fun r : RowsOfDegree lab f => receiverAlt α μ (fun γ q =>
      if γ = rowsTag lab f r then
        receiverLeaf D (rowsRow lab row f r) (selectedPlaneDirections ∘ rowsTag lab f r) q
      else 0)) (receiverAction D Y' Fin.elim0 α μ) := by
  have hSet' (β : ReceiverLegs f) E (hE : MeasurableSet E) :
      HasSum (fun p : {r : RowsOfDegree lab f // rowsTag lab f r = β} =>
        rowsRow lab row f p.val E) (Y' f 0 β Fin.elim0 E) :=
    (rowsFibreEquiv lab f β).hasSum_iff.mpr (hSet ⟨f, β, Fin.elim0⟩ E hE)
  have hMass' (β : ReceiverLegs f) :
      (∑' p : {r : RowsOfDegree lab f // rowsTag lab f r = β},
        (rowsRow lab row f p.val).variation univ) ≠ ⊤ := by
    have h := hMass ⟨f, β, Fin.elim0⟩
    rw [← (rowsFibreEquiv lab f β).tsum_eq] at h
    exact ne_top_of_lt (lt_of_le_of_lt (le_of_eq rfl) h)
  exact routeB_receiverAction_hasSum_of_signedCutFibres (I := RowsOfDegree lab f) D Y' Fin.elim0
    (rowsTag lab f) (rowsRow lab row f) hMass' hSet' α μ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
