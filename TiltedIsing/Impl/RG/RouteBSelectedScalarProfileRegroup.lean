-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileAlternation
public import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationFinite
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
import TiltedIsing.Impl.RG.RouteBReferenceContractedSumRegroup
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits

/-! # Shared finite regrouping of the scalar profile matching rows -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A scalar matching with its signed occurrence coefficient and profile weight. The same
ordered source momenta are used on the physical and restored cuts. -/
@[expose] noncomputable def routeBScalarProfileMatchingRow
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (profile : ℂ)
    (V : ∀ v, VM (s.fields v) (s.sources v)) (σ : Equiv.Perm (Fin s.q)) : ℂ :=
  let A := selectedPlaneOccurrenceFamily s
  (profile * (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
    selectedPlaneOccurrenceFactor s * A.wickSign)) *
    planeRoutedReadoutTerm D g j A s.pick 0 (selectedPlaneBlackColour s)
      (selectedPlaneWhiteColour s) (fun v => selectedPlaneDirections ∘ s.legs v)
      s.sourceSlots V κ σ

/-- The logarithmic profile differentiates all ordered source slots. At zero
retained field degree this multiplies the normalized conserved owner coefficient
by the factorial of the source order, with the same physical area. -/
theorem routeB_scalarProfileCoefficient_eq_sourceFactorial
    (D : AdaptedInfraredCutoffData) {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * selectedPlaneOccurrenceFactor s =
      (m.factorial : ℂ) * ((((s.r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (packet7C3SeedPhysicalFactor D 0 : ℂ)) := by
  simp only [packet7C3SeedPhysicalFactor, pow_zero, mul_one, Complex.ofReal_pow,
    selectedPlaneOccurrenceFactor, Nat.factorial_zero, Nat.cast_one]
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    _ = ((m.factorial : ℂ) * (m.factorial : ℂ)⁻¹) *
        (((s.r+1).factorial : ℂ)⁻¹ * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2) := by
          rw [mul_inv_cancel₀ hm, one_mul, mul_comm]
    _ = _ := by ring

/-- The ordered child degrees and source owners fix the finite allocation.
The restored side keeps its source sign and averages its local field permutations.
A signed equality at each transported matching gives equality of the allocation sums. -/
theorem routeB_scalarProfileAllocation_eq_of_transportedRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane)
    (Y R : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin m → EdgeSourceProfiles) (k : ℕ+) (col : Fin m → Fin 3) :
    let profile := ∏ i, (𝓕⁻ (packet9TransportedSourceR
      (fun r _ => if r = col i then 1 else 0) (a i) k true) : 𝓢(ReferenceSamplingPlane, ℂ)) (κ (.inr i))
    let Cut := {s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
      (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
        Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key}
    let order (s : Cut) :
        (∀ v, Equiv.Perm (Fin (key.2.1 v))) ≃ (∀ v, Equiv.Perm (Fin (s.val.fields v))) :=
      (Equiv.cast (congrArg (fun k : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)) =>
        ∀ v, Equiv.Perm (Fin (k.2.1 v))) s.property)).symm
    let word (s : Cut) (v : Fin (s.val.r+1)) (π : Equiv.Perm (Fin (s.val.fields v))) :=
      (R (s.val.fields v) (s.val.sources v)
          (fun l => (((s.val.legs v (π l)).1.1, !(s.val.legs v (π l)).1.2), (s.val.legs v (π l)).2))
          (fun l => col (s.val.sourceSlots.symm ⟨v,l⟩))).map (fun x => x ∘ Sum.map π.symm id)
    let left π (s : Cut) σ :=
      let τ := order s π
      (∏ v, (τ v).sign : ℂ) *
        routeBScalarProfileMatchingRow D g j s.val κ ((-1 : ℂ)^m * profile)
          (fun v => word s v (τ v)) σ
    let right (s : Cut) σ :=
      routeBScalarProfileMatchingRow D g j s.val κ profile
        (selectedPlaneVertexInput s.val (routeBScalarCoupledWords Y (packet9ChiralityTransport D c)) col) σ
    ∀ (pick : ∀ (_ : ∀ v, Equiv.Perm (Fin (key.2.1 v))), Cut ≃ Cut)
      (matching : ∀ π (s : Cut), Equiv.Perm (Fin s.val.q) ≃ Equiv.Perm (Fin (pick π s).val.q)),
      (∀ π s σ, left π s σ = right (pick π s) (matching π s σ)) →
      (∑' s : Cut, ∑ σ, right s σ) =
        ∑' s : Cut, ∑ σ, routeBScalarProfileMatchingRow D g j s.val κ ((-1 : ℂ)^m * profile)
          (fun v => ∑ τ, ((τ.sign : ℂ) / (s.val.fields v).factorial) • word s v τ) σ := by
  classical
  intro profile Cut order word left right pick matching hRow
  letI : Finite Cut := routeB_markedScalarAllocation_finite key
  letI : Fintype Cut := Fintype.ofFinite Cut
  have hRegroup := routeB_contractedSum_regroup (Fin (key.1+1)) key.2.1
    (fun _ => Cut) Cut (fun _ s => Equiv.Perm (Fin s.val.q)) (fun s => Equiv.Perm (Fin s.val.q))
    pick matching left right hRow
  simp only [tsum_fintype]
  rw [← hRegroup]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only [left]
  have hFields : (∏ v, ((key.2.1 v).factorial : ℂ)⁻¹) =
      ∏ v, ((s.val.fields v).factorial : ℂ)⁻¹ :=
    (congrArg (fun k : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)) =>
      ∏ v, ((k.2.1 v).factorial : ℂ)⁻¹) s.property).symm
  rw [hFields]
  let term (τ : ∀ v, Equiv.Perm (Fin (s.val.fields v))) :=
    (∏ v, ((s.val.fields v).factorial : ℂ)⁻¹) * ((∏ v, (τ v).sign : ℂ) *
      routeBScalarProfileMatchingRow D g j s.val κ ((-1 : ℂ)^m * profile)
        (fun v => word s v (τ v)) σ)
  change (∑ π, term (order s π)) = _
  rw [(order s).sum_comp term]
  exact (routeB_scalarProfileAlternatedMatching_eq_sum D g j hz s.val R col κ σ
    (((-1 : ℂ)^m * profile) * (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      selectedPlaneOccurrenceFactor s.val * (selectedPlaneOccurrenceFamily s.val).wickSign))).symm

/-- Apply the shared signed contraction identity to one transported profile matching.
Both rows have the same source profile, area and arity coefficient. The restored row
carries the sign of the local permutations and one minus sign per ordered source. -/
theorem routeB_scalarProfileMatching_eq_of_signedLoopTransport
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (s t : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (hArity : s.r = t.r) (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (profile : ℂ)
    (V : ∀ v, VM (s.fields v) (s.sources v)) (W : ∀ v, VM (t.fields v) (t.sources v))
    (σ : Equiv.Perm (Fin s.q)) (τ : Equiv.Perm (Fin t.q))
    (localSign matchingSign loop : ℂ) :
    let A := selectedPlaneOccurrenceFamily s
    let B := selectedPlaneOccurrenceFamily t
    let readS := planeRoutedReadoutTerm D g j A s.pick 0 (selectedPlaneBlackColour s)
      (selectedPlaneWhiteColour s) (fun v => selectedPlaneDirections ∘ s.legs v) s.sourceSlots V κ σ
    let readT := planeRoutedReadoutTerm D g j B t.pick 0 (selectedPlaneBlackColour t)
      (selectedPlaneWhiteColour t) (fun v => selectedPlaneDirections ∘ t.legs v) t.sourceSlots W κ τ
    (B.wickSign * (-1) ^ s.q = (localSign * (-1) ^ m * A.wickSign) * matchingSign) →
    (readS = matchingSign * (-1) ^ s.q * loop) →
    (loop = readT) →
    localSign * routeBScalarProfileMatchingRow D g j s κ ((-1 : ℂ)^m * profile) V σ =
      routeBScalarProfileMatchingRow D g j t κ profile W τ := by
  intro A B readS readT hSign hPlane hLoop
  let area := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  have hFactor : selectedPlaneOccurrenceFactor s = selectedPlaneOccurrenceFactor t := by
    simp only [selectedPlaneOccurrenceFactor, hArity]
  have hSigned := routeB_signedContraction_eq s.q (localSign * (-1) ^ m * A.wickSign)
    matchingSign B.wickSign 1 loop readT readS hSign
    (by simpa only [one_mul] using hPlane) hLoop
  change localSign * (((-1 : ℂ)^m * profile) *
    (area * selectedPlaneOccurrenceFactor s * A.wickSign) * readS) =
      profile * (area * selectedPlaneOccurrenceFactor t * B.wickSign) * readT
  rw [← hFactor]
  calc
    _ = (profile * area * selectedPlaneOccurrenceFactor s) *
        ((localSign * (-1)^m * A.wickSign) * readS) := by ring
    _ = _ := by rw [hSigned, mul_one]; ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
