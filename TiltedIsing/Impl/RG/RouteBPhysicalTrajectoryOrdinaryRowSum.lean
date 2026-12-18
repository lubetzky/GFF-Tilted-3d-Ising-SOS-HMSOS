-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryRowMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The ordinary successor rows split into cut branches and Dirac rows

The signed rows of the ordinary successor of receiving degree `f` sum to the alternated action
of its table; the sum splits into the Taylor branches of the grouped cuts of degree `f` and the
restored Dirac rows of degree `f`, and each cut contributes the outgoing divisor power times its
conserved remainder. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The alternated read of one ordinary row of degree `f` at its receiving label. -/
@[expose] noncomputable def ordRowRead (D : AdaptedInfraredCutoffData) (G : NativePositionShellGeometry)
    (ζ : ℂ) (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ) (f : ℕ)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (r : RowsOfDegree ordLab f) : ℂ :=
  receiverAlt α μ (fun γ q => if γ = rowsTag ordLab f r then
    receiverLeaf D (rowsRow ordLab (ordRow G ζ U a) f r) (selectedPlaneDirections ∘ rowsTag ordLab f r) q
    else 0)

/-- The rows of degree `f` are the Taylor branches of the cuts of degree `f` and the local labels
of degree `f`. -/
@[expose] def ordRowsEquiv (f : ℕ) : RowsOfDegree ordLab f ≃
    (Σ p : {p : OrdCutIndex // (ordCut p).degree = f}, (ordTrim p.1).Branch) ⊕
      {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = f} where
  toFun r := match r with
    | ⟨.inl ⟨p, t⟩, h⟩ => .inl ⟨⟨p, h⟩, t⟩
    | ⟨.inr l, h⟩ => .inr ⟨l, h⟩
  invFun := Sum.elim (fun x => ⟨.inl ⟨x.1.1, x.2⟩, x.1.2⟩) (fun l => ⟨.inr l.1, l.2⟩)
  left_inv := by rintro ⟨⟨p, t⟩ | l, h⟩ <;> rfl
  right_inv := by rintro (⟨⟨p, h⟩, t⟩ | ⟨l, h⟩) <;> rfl

theorem ordRows_split {f : ℕ} (F : RowsOfDegree ordLab f → ℂ) {v : ℂ} (hF : HasSum F v) :
    ∃ a : ℂ, HasSum (fun p : {p : OrdCutIndex // (ordCut p).degree = f} =>
        ∑ t : (ordTrim p.1).Branch, F ⟨.inl ⟨p.1, t⟩, p.2⟩) a ∧
      v = a + ∑' l : {l : NativePositionLocalLabel 0 //
        nativePositionLocalWordLabels.degree 0 l = f}, F ⟨.inr l.1, l.2⟩ := by
  classical
  have h := (ordRowsEquiv f).symm.hasSum_iff.mpr hF
  have hs := h.summable
  have h1 := (hs.comp_injective Sum.inl_injective).hasSum
  have h2 := (hs.comp_injective Sum.inr_injective).hasSum
  have hv := (h1.sum h2).unique h
  refine ⟨∑' b, ((F ∘ (ordRowsEquiv f).symm) ∘ Sum.inl) b, ?_, hv.symm.trans ?_⟩
  · refine h1.sigma fun p => ?_
    exact hasSum_fintype _
  · rfl

open Classical in
/-- The Taylor branches of a cut of degree `f` contribute the outgoing divisor to the power `f/2`
times the conserved remainder of the cut. -/
theorem ordRows_cut_branches (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (a : NativePositionLocalLabel 0 → ℂ) (ζ : ℂ) {f : ℕ} (p : OrdCutIndex)
    (h : (ordCut p).degree = f)
    [IsFiniteMeasure (finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2).variation]
    (h₂ : ∀ x y, Integrable (fun z : Pos (ordCut p).degree 0 => ‖z x - z y‖ ^ 2)
      (finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2).variation)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) (hμ : ∑ x, μ x = 0) :
    ∑ t : (ordTrim p).Branch, ordRowRead D (nativePositionShellGeometryPAtRatio D j
      (nativeStepRatio D g j)) ζ U a f α μ ⟨.inl ⟨p, t⟩, h⟩ =
    ζ⁻¹ ^ (f / 2) * packet9RouteB_ordinaryCutRemainder D g j U p
      (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ) := by
  subst h
  exact ordCut_branches D g j U a ζ p h₂ α μ hμ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
