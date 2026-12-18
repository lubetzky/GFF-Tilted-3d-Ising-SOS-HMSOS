-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileJetRows
import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationFinite

/-! # Regroup the scalar allocation by its field jets -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private def replaceJets {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (δ : ∀ v, Fin (s.fields v) → JetMultiIndex) :
    SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) :=
  { s with legs := fun v l => ((s.legs v l).1, δ v l)
           output := fun k => k.elim0 }

/-- A scalar allocation can sum all incoming jets at each fixed pick and matching.
The sum uses the original ordered source slots and occurrence coefficient. -/
theorem routeB_scalarAllocation_eq_sum_jetRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (profile : ℂ)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) :
    let S := {s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
      (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
        Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key}
    let Z := {s : S // ∀ v l, (s.val.legs v l).2 = JetMultiIndex.zero}
    (∑' s : S, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ profile
      (selectedPlaneVertexInput s.val U col) σ) =
      ∑' s : Z, ∑ σ, routeBScalarProfileJetRow D g j s.val.val κ profile U col σ := by
  classical
  intro S Z
  let J (s : Z) := ∀ v, Fin (s.val.val.fields v) → JetMultiIndex
  let base (s : S) : Z :=
    ⟨⟨replaceJets s.val (fun _ _ => JetMultiIndex.zero), s.property⟩, fun _ _ => rfl⟩
  let E : (Σ s : Z, J s) ≃ S :=
    { toFun := fun s => ⟨replaceJets s.1.val.val s.2, s.1.val.property⟩
      invFun := fun s => ⟨base s, fun v l => (s.val.legs v l).2⟩
      left_inv := by
        rintro ⟨⟨⟨s, hs⟩, hz⟩, δ⟩
        have h : (fun v l => ((s.legs v l).1, JetMultiIndex.zero)) = s.legs := by
          funext v l
          exact Prod.ext rfl (hz v l).symm
        apply Sigma.ext
        · apply Subtype.ext
          apply Subtype.ext
          exact packet9RouteBScalarShape_eq_of_words _ _ rfl (HEq.rfl) (heq_of_eq h)
            (fun _ => rfl)
        · rfl
      right_inv := by
        rintro ⟨s, hs⟩
        cases s
        rfl }
  letI : Finite S := routeB_markedScalarAllocation_finite key
  letI : Finite Z := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype Z := Fintype.ofFinite Z
  simp only [tsum_fintype]
  rw [← E.sum_comp]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  let term (δ : J s) (σ : Equiv.Perm (Fin s.val.val.q)) :=
    routeBScalarProfileMatchingRow D g j (replaceJets s.val.val δ) κ profile
      (selectedPlaneVertexInput (replaceJets s.val.val δ) U col) σ
  change (∑ δ : J s, ∑ σ : Equiv.Perm (Fin s.val.val.q), term δ σ) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  unfold routeBScalarProfileJetRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
