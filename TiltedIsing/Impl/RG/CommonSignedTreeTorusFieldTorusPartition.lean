-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitIndex

/-! # Partition the actual torus field order by its first exceptional endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

private noncomputable def fieldTorusPartitionEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) (k n : ℕ) :
    (PhysicalFieldRegularAllocatedHistory D T word k n ⊕ PhysicalFieldExceptionalHistory D T word k n) ≃
    {z : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) n ×
      (Fin (m+1) → Fin (k+1)) // VacuumTorusAllocationIncident word z.2 z.1.1} where
  toFun
    | .inl a => ⟨(a.outer,a.1),a.2.1.property.2⟩
    | .inr ⟨i, owner, _⟩ => ⟨(i,owner.val),owner.property⟩
  invFun z :=
    let i := z.val.1
    let owner := z.val.2
    if hr : VacuumRegularInputs D i.1 then
      .inl ⟨owner,⟨i.1, hr, z.property⟩,i.2⟩
    else .inr ⟨i,⟨owner,z.property⟩,
      Classical.choice (vacuumFirstExceptionalEndpoint_nonempty_unique D i.1 hr).1⟩
  left_inv := by
    intro x
    cases x with
    | inl a =>
      dsimp only
      rw [dite_eq_left a.2.1.property.1]
    | inr z =>
      rcases z with ⟨i,o,v⟩
      have hr : ¬ VacuumRegularInputs D i.1 := by
        intro h
        obtain ⟨Q,hQ,hq⟩ := v.property.1
        exact (not_lt_of_ge hq) (h v.val Q hQ)
      dsimp only
      rw [dite_eq_right hr]
      congr 1
      have h := (vacuumFirstExceptionalEndpoint_nonempty_unique D i.1 hr).2
      exact congrArg (fun m => (⟨i,o,m⟩ : PhysicalFieldExceptionalHistory D T word k n)) (h.elim _ _)
  right_inv := by
    rintro ⟨⟨⟨p,i⟩,o⟩,ho⟩
    by_cases h : VacuumRegularInputs D p
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]

/-- The actual repeated field order is the sum of the regular native
torus rows and the exceptional torus rows, marked at their earliest
large endpoint. All endpoint, output and source labels are those of
the original field moment. -/
theorem physicalTorusUVSiteFieldLogOrder_repeated_eq_regular_add_exceptional
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {E : Finset CoefficientRgEdge} (e : E) (j : Fin 2) (k : ℕ)
    (U : Finset (Fin (2*G.modes))) :
    let word : Fin 2 → E := fun _ => e
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
    let reg := physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r (k := k) (word := word) j U
    let exc (a : PhysicalFieldExceptionalHistory D T word k G.modes) :=
      physicalTorusFieldAllocatedCutoffRow D β ξ hT cut G.twist C word L U a.1 a.2.1.val
    coefficientRgSourceTaylorReadout (fun X =>
      (monomialBasis G.modes).coord U
        (physicalTorusUVSiteFieldLogOrder D β ξ hT G S O cut r G.sites X j (k+1))) word =
      (∑' a, reg a) + (∑' a, exc a) := by
  intro word C L reg exc
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let I := PhysicalTorusOuterHistory J (k+1) G.modes × (Fin 2 → Fin (k+1))
  let A := PhysicalFieldRegularAllocatedHistory D T word k G.modes
  let B := PhysicalFieldExceptionalHistory D T word k G.modes
  let incident : Set I := {z | VacuumTorusAllocationIncident word z.2 z.1.1}
  let row (z : I) := physicalTorusFieldAllocatedCutoffRow D β ξ hT cut G.twist C word L U z.1 z.2
  let _ : Fintype I := by unfold I PhysicalTorusOuterHistory; infer_instance
  let _ : Finite (A ⊕ B) := Finite.of_injective (fieldTorusPartitionEquiv D T word k G.modes)
    (fieldTorusPartitionEquiv D T word k G.modes).injective
  let _ : Finite A := Finite.of_injective (Sum.inl : A → A ⊕ B) Sum.inl_injective
  let _ : Finite B := Finite.of_injective (Sum.inr : B → A ⊕ B) Sum.inr_injective
  have hrow := physicalTorusUVSiteFieldLogOrder_repeated_hasSum_allocated D β ξ hT G S O cut r G.sites e j k U
  have hsupport : Function.support row ⊆ incident := by
    intro z hz
    by_contra hn
    exact hz (physicalTorusFieldAllocatedCutoffRow_eq_zero_of_not_incident
      D β ξ hT cut G.twist C word L U z.1 z.2 hn)
  calc
    _ = ∑' z : I, row z := hrow.tsum_eq.symm
    _ = ∑' z : incident, row z.val := (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' a : A ⊕ B, Sum.elim reg exc a := by
      let F : A ⊕ B ≃ incident := fieldTorusPartitionEquiv D T word k G.modes
      exact (F.tsum_eq (fun z => row z.val)).symm.trans (tsum_congr fun a => by cases a <;> rfl)
    _ = _ := Summable.tsum_sum (f := Sum.elim reg exc) Summable.of_finite Summable.of_finite

end TiltedIsing.Impl.RG.Packet3

