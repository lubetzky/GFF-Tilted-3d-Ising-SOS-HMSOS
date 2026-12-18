-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationLoop
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import TiltedIsing.Impl.RG.RouteBReferenceContractedSumRegroup
import all TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows

/-! # Exterior averaging within a complete scalar allocation -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The complete allocation sum is unchanged by independently alternating
the ordered fields at each child. The input to the receiver projection
uses complementary charges so that this averaging preserves charges. -/
theorem routeB_scalarProfileAllocation_eq_alternated
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (profile : ℂ) (X : SelectedPlaneWords) (col : Fin m → Fin 3) :
    let S := {s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
      (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
        Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key}
    let Xflip : SelectedPlaneWords := fun f n β co =>
      X f n (fun i => (((β i).1.1, !(β i).1.2), (β i).2)) co
    let read (W : SelectedPlaneWords) :=
      ∑' s : S, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ profile
        (selectedPlaneVertexInput s.val W col) σ
    read X = read (routeBReceiverAlternated Xflip) := by
  classical
  intro S Xflip read
  letI : Finite S := routeB_markedScalarAllocation_finite key
  letI : Fintype S := Fintype.ofFinite S
  let P (k : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) :=
    ∀ v, Equiv.Perm (Fin (k.2.1 v))
  let order (s : S) : P key ≃ (∀ v, Equiv.Perm (Fin (s.val.fields v))) :=
    Equiv.cast (congrArg P s.property.symm)
  let pick (π : P key) : S ≃ S := routeBScalarAllocationFieldPermEquiv key (fun v => (π v).symm)
  have hOrder (s : S) (π : P key) :
      order s (fun v => (π v).symm) = fun v => (order s π v).symm := by
    have h (k l : _) (e : k = l) (p : P k) :
        Equiv.cast (congrArg P e) (fun v => (p v).symm) =
          (fun v => ((Equiv.cast (congrArg P e)) p v).symm) := by
      cases e
      rfl
    exact h key _ s.property.symm π
  let matching (π : P key) (s : S) : Equiv.Perm (Fin s.val.q) ≃
      Equiv.Perm (Fin (pick π s).val.q) :=
    routeBScalarAllocationMatchingPermEquiv s.val (order s (fun v => (π v).symm))
  let row (s : S) := routeBScalarProfileMatchingRow D g j s.val κ profile
  let right (s : S) := row s (selectedPlaneVertexInput s.val X col)
  let left (π : P key) (s : S) (σ : Equiv.Perm (Fin s.val.q)) :=
    let θ := order s (fun v => (π v).symm)
    (∏ v, ((θ v).sign : ℂ)) * row s
      (fun v => (selectedPlaneVertexInput (pick π s).val X col v).map
        (fun x => x ∘ Sum.map (θ v) id)) σ
  have hRow (π : P key) (s : S) (σ : Equiv.Perm (Fin s.val.q)) :
      left π s σ = right (pick π s) (matching π s σ) :=
    (routeB_scalarProfileMatching_permuteFields D g j s.val (order s (fun v => (π v).symm))
      σ κ hκ profile (selectedPlaneVertexInput (pick π s).val X col)).symm
  have hRegroup := routeB_contractedSum_regroup (Fin (key.1+1)) key.2.1
    (fun _ => S) S (fun _ s => Equiv.Perm (Fin s.val.q)) (fun s => Equiv.Perm (Fin s.val.q))
    pick matching left right hRow
  simp only [read, tsum_fintype]
  change (∑ s, ∑ σ, right s σ) = _
  rw [← hRegroup]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hFields : (∏ v, ((key.2.1 v).factorial : ℂ)⁻¹) =
      ∏ v, ((s.val.fields v).factorial : ℂ)⁻¹ :=
    (congrArg (fun k : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)) =>
      ∏ v, ((k.2.1 v).factorial : ℂ)⁻¹) s.property).symm
  rw [hFields]
  let term (τ : ∀ v, Equiv.Perm (Fin (s.val.fields v))) :=
    (∏ v, ((s.val.fields v).factorial : ℂ)⁻¹) * ((∏ v, (τ v).sign : ℂ) *
      row s (fun v => (X (s.val.fields v) (s.val.sources v) (s.val.legs v ∘ τ v)
        (fun l => col (s.val.sourceSlots.symm ⟨v,l⟩))).map
          (fun x => x ∘ Sum.map (τ v).symm id)) σ)
  calc
    _ = ∑ π : P key, term (order s π) := by
      refine Finset.sum_congr rfl fun π _ => congrArg (_ * ·) ?_
      let θ := order s (fun v => (π v).symm)
      change (∏ v, ((θ v).sign : ℂ)) * row s
        (fun v => (X (s.val.fields v) (s.val.sources v)
          (fun l => s.val.legs v ((θ v).symm l))
          (fun l => col (s.val.sourceSlots.symm ⟨v,l⟩))).map
            (fun x => x ∘ Sum.map (θ v) id)) σ = _
      dsimp only [θ]
      simp only [hOrder, Equiv.Perm.sign_symm, Equiv.symm_symm, Function.comp_def, term]
    _ = ∑ τ, term τ := (order s).sum_comp term
    _ = _ := by
      have h := routeB_scalarProfileAlternatedMatching_eq_sum D g j hz s.val Xflip col κ σ
        (profile * (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          selectedPlaneOccurrenceFactor s.val * (selectedPlaneOccurrenceFamily s.val).wickSign))
      have hInput : selectedPlaneVertexInput s.val (routeBReceiverAlternated Xflip) col =
          fun v => ∑ τ : Equiv.Perm (Fin (s.val.fields v)),
            ((τ.sign : ℂ) / (s.val.fields v).factorial) •
              (X (s.val.fields v) (s.val.sources v) (s.val.legs v ∘ τ)
                (fun l => col (s.val.sourceSlots.symm ⟨v,l⟩))).map
                  (fun x => x ∘ Sum.map τ.symm id) := by
        funext v
        change (∑ τ : Equiv.Perm (Fin (s.val.fields v)),
          ((τ.sign : ℂ) / (s.val.fields v).factorial) •
            (Xflip (s.val.fields v) (s.val.sources v)
              (fun l => (((s.val.legs v (τ l)).1.1, !(s.val.legs v (τ l)).1.2),
                (s.val.legs v (τ l)).2))
              (fun l => col (s.val.sourceSlots.symm ⟨v,l⟩))).map
                (fun x => x ∘ Sum.map τ.symm id)) = _
        simp only [Xflip, Bool.not_not, Prod.eta, Function.comp_def]
      change (∑ τ, term τ) = row s (selectedPlaneVertexInput s.val (routeBReceiverAlternated Xflip) col) σ
      rw [hInput]
      simpa only [row, term, routeBScalarProfileMatchingRow, Xflip, Bool.not_not, Prod.eta,
        Function.comp_def] using h.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
