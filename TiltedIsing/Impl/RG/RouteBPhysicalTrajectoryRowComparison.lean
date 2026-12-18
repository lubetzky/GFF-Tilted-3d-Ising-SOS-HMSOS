-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLeafExchange
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryVertexBand

/-! # The rows of a shape from the leaf comparison

The leaf comparison at depth `j` of the vertex inputs `X` (flipped and alternated) and `B`
(alternated) gives, shape by shape and matching by matching, the comparison of the profile rows
with the sign `(-1)^n`; the band clause of the leaf comparison at the source-free quadratic
vertices comes from `routeB_vertexBand`. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

theorem routeBReceiverAlternated_eq_projected (B : SelectedPlaneWords) :
    routeBReceiverAlternated B = fun _ _ β co => routeB_projectedReceivingWord B β co := rfl

/-- The identification of the black and white vertices of the occurrence family of a shape. -/
theorem selectedPlaneOccurrenceFamily_blackVertex {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) (i : Fin s.q) :
    (selectedPlaneOccurrenceFamily s).blackVertex i = (s.pick (.inl i)).1 := by
  simp [selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
    firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]

theorem selectedPlaneOccurrenceFamily_whiteVertex {t m : ℕ} {out : Fin t → SelectedPlaneLeg}
    (s : SelectedPlaneShape (m := m) out) (i : Fin s.q) :
    (selectedPlaneOccurrenceFamily s).whiteVertex i = (s.pick (.inr (.inl i))).1 := by
  have hi : i.addNat s.q = Fin.natAdd s.q i := by
    ext
    simp only [Fin.val_addNat, Fin.val_natAdd]
    omega
  have hSplit : finSumFinEquiv.symm (i.addNat s.q) = (Sum.inr i : Fin s.q ⊕ Fin s.q) := by
    rw [hi]
    exact finSumFinEquiv_symm_apply_natAdd i
  simp [selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
    firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
  simp only [Sum.map_inl, hSplit, Equiv.sumAssoc_apply_inl_inr]

/-- The rows of the flipped and alternated vertex table and of the alternated table agree up to
`(-1)^n`, shape by shape. -/
theorem routeB_row_eq_of_leafComparison
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (X B : SelectedPlaneWords) (hL : RouteBLeafComparison D j M X B)
    {f n : ℕ} (hf : 2 ≤ f) (hn : n ≤ M) (γ : Fin f → Bool × Bool) (col : Fin n → Fin 3)
    (κ : Fin f ⊕ Fin n → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (hBand : n = 0 → f = 2 → RouteBLeafBandAdmissible D (j+1) γ (fun i => κ (.inl i)))
    (s : SelectedPlaneShape (m := n) (routeBJetLegs γ fun _ => JetMultiIndex.zero))
    (σ : Equiv.Perm (Fin s.q)) :
    routeBFieldProfileJetRow D g j s κ (routeBReceiverAlternated (routeBFlipWords X)) col σ =
      (-1 : ℂ)^n * routeBFieldProfileJetRow D g j s κ (routeBReceiverAlternated B) col σ := by
  classical
  refine routeB_fieldProfileJetRow_eq_of_leafComparison D g j hz s κ _
    (fun _ _ β co => routeB_projectedReceivingWord B β co) col σ hκ ?_
  intro hc hm G p P k hline v μ hμ
  let A := selectedPlaneOccurrenceFamily s
  have hb (i : Fin s.q) : A.blackVertex i = (s.pick (.inl i)).1 :=
    selectedPlaneOccurrenceFamily_blackVertex s i
  have hw (i : Fin s.q) : A.whiteVertex i = (s.pick (.inr (.inl i))).1 :=
    selectedPlaneOccurrenceFamily_whiteVertex s i
  have hsrcle : s.sources v ≤ M := by
    have h1 : s.sources v ≤ ∑ u, s.sources u :=
      Finset.single_le_sum (f := s.sources) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have h2 : ∑ u, s.sources u = n := by
      have h := Fintype.card_congr s.sourceSlots
      simpa only [Fintype.card_fin, Fintype.card_sigma] using h.symm
    omega
  have hfv : 2 ≤ s.fields v := by
    have h1 := s.fields_even v
    have h2 := s.fields_positive v
    obtain ⟨c, hc'⟩ := h1
    omega
  have hband : s.sources v = 0 → s.fields v = 2 →
      RouteBLeafBandAdmissible D j (fun l => (s.legs v l).1)
        (fun i => planeLegMomentum s.pick s.sourceSlots σ (p k) κ v (.inl i)) := by
    intro h0 h2
    exact routeB_vertexBand D g j s.legs s.pick s.sourceSlots σ (p k) κ
      (selectedPlaneBlackColour s) γ (fun a => congrArg Prod.fst (s.output a)) A.blackVertex
      A.whiteVertex hb hw hc hf (fun h1 h2' => by
        have := hBand h1 h2'
        exact this) v h0 h2 hline hμ
  have h := hL (s.fields_even v) hfv hsrcle (fun i => col (s.sourceSlots.symm ⟨v, i⟩))
    (fun l => (s.legs v l).1)
    (planeLegMomentum s.pick s.sourceSlots σ (p k) κ v) hμ hband
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
