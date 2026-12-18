-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedPlaneSeries
public import TiltedIsing.Impl.RG.RouteBReferenceSameFieldSourcePrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass

/-! # The connected coefficient table on the retained labels -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Connected input words and their positive retained cuts. -/
abbrev Packet9RouteBConnectedCutIndex (m : ℕ) :=
  Σ n : ℕ, (Fin m → Fin (n+2)) × FiniteWindowGroupedCutIndex (n+1)

/-- The retained field degrees, ordered leg labels, and source colours
read from a connected cut. -/
@[expose] noncomputable def packet9RouteB_connectedCutWord {m : ℕ} (col : Fin m → Fin 3)
    (q : Packet9RouteBConnectedCutIndex m) : SectorWord m :=
  let K := finiteWindowGroupedCut q.2.2.1 q.2.2.2
  ⟨K.degree, (fun l => let t := K.pick (.inr (.inr l)); (q.2.2.1 t.1).2 t.2), col⟩

/-- The connected signed coefficient of a grouped cut with its original
ordered input words and source allocation. -/
@[expose] noncomputable def packet9RouteB_connectedPlaneCut {m : ℕ}
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (q : Packet9RouteBConnectedCutIndex m) :
    VM (packet9RouteB_connectedCutWord col q).1 m :=
  let ⟨n, alloc, p, cut⟩ := q
  let K := finiteWindowGroupedCut p cut
  let keep := finiteWindowAllocationSlots alloc
  K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0
    (fun i => selectedPlaneDirections ∘ (p i).2) keep
    (fun i => U (p i).1.val (finiteWindowAllocationDegree alloc i) (p i).2
      (fun l => col (keep.symm ⟨i,l⟩))) (fun _ => 1) ((((n+1 : ℕ) : ℂ) + 1)⁻¹)

/-- At the connected reserve, every source length through the cutoff
has a setwise coefficient table at the retained field price. The
source price is chosen once from all incoming degree sums. -/
theorem packet9RouteB_groupedConnectedPlaneWords_of_degreeSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j M : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let t := 2*(B/Γ)
        0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 0 < a → a + 4*Real.sqrt Γ ≤ A →
        ∀ (U : SelectedPlaneWords) (C : ℕ → ℝ), (∀ m, 0 ≤ C m) → t*C 0 < 1/2 →
        (∀ m, m ≤ M →
          (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
            boundedSourceInputActivity M κ A 1 j U ⟨f,m,v⟩) ≤ ENNReal.ofReal (C m)) →
        ∃ δ : ℝ, 0 < δ ∧
          let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
          ∀ m, m ≤ M → ∀ (col : Fin m → Fin 3),
            let p := packet9RouteB_connectedCutWord col
            let row := packet9RouteB_connectedPlaneCut D z j U col
            ∃ V : ∀ q : SectorWord m, VM q.1 m,
              (∀ q F, MeasurableSet F → HasSum (fun i : p ⁻¹' {q} =>
                (cast (congrArg (fun y : SectorWord m => VM y.1 m)
                  (show p i.val = q from i.property)) (row i.val)) F) (V q F)) ∧
              ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
                nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ a R R
                  (fun q => selectedPlaneDirections ∘ q.2.1) V ≤
                32 * (2 : ℝ≥0∞)^(m+2) * (ENNReal.ofReal t * E^2) := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := packet9RouteB_groupedConnectedPlaneMass_le P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i z κ a A j M D R t hκ hCap hz ha hRes U C hC hSmall hDegree
  have ht : 0 ≤ t := by dsimp [t]; positivity [zero_lt_one.trans_le hΓ]
  obtain ⟨δ,hδ,hE,hδSmall⟩ :=
    packet9RouteB_boundedActivity_of_degreeSums M j κ A t ht U C hC hSmall hDegree
  refine ⟨δ,hδ,?_⟩
  intro E m hm col p row
  let weight := (ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)
  let total := nativeJetPlaneFamilyMass (fun q => (p q).1) κ a R R
    (fun q => selectedPlaneDirections ∘ (p q).2.1) row
  let bound := 32 * (2 : ℝ≥0∞)^(m+2) * (ENNReal.ofReal t * E^2)
  have hBound : weight * total ≤ bound := by
    unfold total nativeJetPlaneFamilyMass
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_prod', ENNReal.tsum_sigma']
    exact H i z κ a A δ j M m hκ hCap hz ha hδ hRes hm U col hδSmall.le
  have hTotal : total < ⊤ := by
    have hb : bound < ⊤ := by unfold bound; finiteness
    have hw : weight ≠ 0 := by
      unfold weight
      rw [div_eq_mul_inv]
      exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne')
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top hw] at hBound
    exact (not_le_of_gt hb) hBound
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨V,hRead,hMass⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κ a R hκ ha hR p (fun q => (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree_pos)
    (fun q => selectedPlaneDirections ∘ (p q).2.1) row (fun _ => rfl) hTotal
  exact ⟨V,hRead,(mul_le_mul' le_rfl hMass).trans hBound⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
