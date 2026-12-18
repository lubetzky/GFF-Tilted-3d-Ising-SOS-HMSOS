-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernel
public import TiltedIsing.Impl.Interface.ContactSharing
public import TiltedIsing.Impl.Interface.HistoryContactCarrier
public import TiltedIsing.Impl.Interface.ProjectionQuotientTriangles
public import TiltedIsing.Impl.Sos.ConditionalLocalityBallGeometry

/-! # Restricted-kernel normalization on the actual diagonal window -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
local notation "Triangle" => QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)

/-- The reference lozenges contained in the window, retaining their physical
face orbit labels. Both of a lozenge's triangles must lie in the window
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedWindowFaces (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (W : Finset Triangle) : Finset Face :=
  (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).filter
    (fun q => interfaceQuotientPlaquetteTriangles q.1 ⊆ W)

/-- A complete group meets the observation set when one of the triangles of
its enlarged lozenges belongs to that set (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedWindowVisible (A : Finset Triangle) (P : Finset Face) : Prop :=
  ∃ q ∈ P, ∃ x ∈ interfaceQuotientPlaquetteTriangles q.1, x ∈ A

/-- Retain a contact label exactly when the tiling closure of its projection
is contained in the window (the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). A plaquette
height is never tested. -/
def interfacePerturbedRetainClosedContactInWindow {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (W : Finset Triangle) (X : U.family.Label (interfacePhysicalContactWorld U hn M)) : Prop :=
  ∀ p ∈ interfaceContactClosurePattern U (interfacePhysicalContactWorld U hn M)
      (interfacePhysicalContactFaces U hn M hM φ) X,
    interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1) ⊆ W

/-- The normalizer and every observation atom of the restricted probability
kernel, with the retained contact terms and observation prescribed by
the actual diagonal ball (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The enlargement parameter is
the complete geometric enlargement, before contact marks. -/
theorem interfacePerturbedRestrictedKernel_of_enlargement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1} (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ)
        (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (_hA : A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r / 2))
        (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
          Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      let triangles := sosTriangleBall n Θ₁ Θ₂ o r
      let W := interfacePerturbedWindowFaces φ triangles
      let keep := interfacePerturbedRetainClosedContactInWindow U hn M hM φ triangles
      let weight := interfacePerturbedWindowWeight U β hn M hM keep enlarge W
      let Z := ∑' X, weight X
      Z ≠ 0 ∧ Z ≠ ∞ ∧ ∃ K : PMF (Finset (Finset (Finset
        (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))), ∀ S,
        K S = ∑' X, if S = interfacePerturbedWindowObservation enlarge
            (interfacePerturbedWindowVisible A) X then weight X * Z⁻¹ else 0 := by
  obtain ⟨β₀, hβ₀⟩ := interfacePerturbedKernelSummability U
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hφ hn M hM o r A hA enlarge triangles W keep weight Z
  have hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    intro q hq
    have hq' : q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ :=
      (Finset.mem_filter.mp (show q ∈ W from hq)).1
    simpa [interfacePositiveBudgetReferencePatch] using hq'
  have hf := hβ₀ β hβ (hφ := hφ) hn M hM keep W hW
  refine ⟨interfacePerturbedWindowWeight_normalizer_ne_zero U β hn M hM keep enlarge W,
    ne_top_of_le_ne_top hf (interfacePerturbedWindowWeight_sum_le U β hn M hM keep enlarge W),
    interfacePerturbedRestrictedKernelOfFiniteSum U β hn M hM keep enlarge W
      (interfacePerturbedWindowVisible A) hf, ?_⟩
  intro S
  simp only [interfacePerturbedRestrictedKernelOfFiniteSum, PMF.map_apply, PMF.normalize_apply]
  apply tsum_congr
  intro X
  split_ifs <;> rfl

end
end TiltedIsing.Impl.Interface

/-!
## Statement for the restricted-kernel helper (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`])

```lean
theorem interfacePerturbedRestrictedKernel_of_enlargement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1} (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ)
        (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (_hA : A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r / 2))
        (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
          Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      let triangles := sosTriangleBall n Θ₁ Θ₂ o r
      let W := interfacePerturbedWindowFaces φ triangles
      let keep := interfacePerturbedRetainClosedContactInWindow U hn M hM φ triangles
      let weight := interfacePerturbedWindowWeight U β hn M hM keep enlarge W
      let Z := ∑' X, weight X
      Z ≠ 0 ∧ Z ≠ ∞ ∧ ∃ K : PMF (Finset (Finset (Finset
        (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))), ∀ S,
        K S = ∑' X, if S = interfacePerturbedWindowObservation enlarge
            (interfacePerturbedWindowVisible A) X then weight X * Z⁻¹ else 0
```

* Fixed admissible contact perturbation is U. Summability uses `interfacePositiveBudget_prop`.
* The compatible matching and chosen monotone reference are M, hM and φ, hφ.
* The radius ball and half-ball observation condition are triangles and _hA.
* W retains the tiles contained in the ball, and the window history type tests
  containment of the final enlarged group patterns. The geometric enlargement
  remains the parameter enlarge.
* keep retains precisely contact labels whose projected tiling closure stays in the ball.
* weight is the energy and relative restricted potential of the complete history.
* Z is positive and finite. Each output atom sums the normalized weights of
  histories whose complete observation list equals S, with heights retained.
-/
