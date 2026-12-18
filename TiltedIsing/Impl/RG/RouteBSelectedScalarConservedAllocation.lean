-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarJetAllocation

/-! # Conserved incoming words in the signed scalar allocation -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The conserved predecessor comparison at each jet-summed pick and matching gives
the signed equality of the original scalar allocation integrands at each ordered
colour and neutral source momentum. -/
theorem routeB_scalarProfileAllocation_eq_of_signedJetRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {m : ℕ} (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane)
    (profile : ℂ) (Y R : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ) (col : Fin m → Fin 3) :
    let S := {s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
      (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
        Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key}
    let Z := {s : S // ∀ v l, (s.val.legs v l).2 = JetMultiIndex.zero}
    let X := routeBScalarCoupledWords Y (packet9ChiralityTransport D c)
    let U : SelectedPlaneWords := fun _ _ β col => routeB_projectedReceivingWord R β col
    (∀ (z : Z) (σ : Equiv.Perm (Fin z.val.val.q)),
      routeBScalarProfileJetRow D g j z.val.val κ profile X col σ =
        (-1 : ℂ)^m * routeBScalarProfileJetRow D g j z.val.val κ profile U col σ) →
    (∑' s : S, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ profile
      (selectedPlaneVertexInput s.val X col) σ) =
      (-1 : ℂ)^m * ∑' s : S, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ profile
        (selectedPlaneVertexInput s.val U col) σ := by
  classical
  intro S Z X U hRow
  have hSum :
      (∑' z : Z, ∑ σ, routeBScalarProfileJetRow D g j z.val.val κ profile X col σ) =
        (-1 : ℂ)^m * ∑' z : Z, ∑ σ,
          routeBScalarProfileJetRow D g j z.val.val κ profile U col σ := by
    rw [← tsum_mul_left]
    exact tsum_congr fun z => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => hRow z σ
  exact (routeB_scalarAllocation_eq_sum_jetRows D g j key κ profile X col).trans
    (hSum.trans (congrArg ((-1 : ℂ)^m * ·)
      (routeB_scalarAllocation_eq_sum_jetRows D g j key κ profile U col).symm))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
