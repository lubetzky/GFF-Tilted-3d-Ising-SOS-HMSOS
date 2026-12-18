-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSupport
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasFiberSum

/-! # Restriction of the marked-gas pattern completion -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)

/-- On a reference matching, face disjointness is equivalent to disjoint vertex support. -/
theorem interfaceMarkedGas_faceDisjoint_iff_footprintDisjoint
    {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : ∀ q ∈ P, q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1)
    (hQ : ∀ q ∈ Q, q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1) :
    Disjoint P Q ↔ Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q) := by
  constructor
  · exact interfaceFaceFootprint_disjoint_of_reference (sosPhysicalImageReference_monotone M) hP hQ
  · intro h
    by_contra hpq
    obtain ⟨x, hx, hx'⟩ := interfaceFaceFootprint_overlap hpq
    exact Finset.disjoint_left.mp h hx hx'

/-- A coefficient vanishes unless its face footprint is connected. -/
theorem interfaceMarkedPatternCoefficient_eq_zero_of_not_connected
    (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hP : ¬ ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint P : Set _)).Connected) :
    interfaceMarkedPatternCoefficient U hn M β t P = 0 := by
  let G := interfaceMarkedGasData U hn M β t
  letI : IsEmpty (G.GroupsAt P) := ⟨fun g => hP (by
    rw [← g.2.2]
    exact interfaceMarkedGas_group_footprint_connected U hn M β t g.1 g.2.1)⟩
  simp [interfaceMarkedPatternCoefficient, GasData.coeff]

/-- The nonempty connected face patterns contained in the reference patch. -/
def interfaceMarkedGasSupportedPatterns : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)) :=
  (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)).powerset.filter
    (fun P => P.Nonempty ∧ ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint P : Set _)).Connected)

/-- Terms involving an empty pattern or a face outside the reference patch vanish. -/
theorem interfaceMarkedGas_patternCompletion_restrict :
    (∑' S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      if ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q then
        ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P else 0) =
    ∑ S ∈ (interfaceMarkedGasSupportedPatterns M).powerset,
      if ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q then
        ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P else 0 := by
  classical
  apply tsum_eq_sum
  intro S hS
  have hnot : ¬ S ⊆ interfaceMarkedGasSupportedPatterns M := by
    simpa only [Finset.mem_powerset] using hS
  obtain ⟨P, hP, hbad⟩ := Finset.not_subset.mp hnot
  have hz : interfaceMarkedPatternCoefficient U hn M β t P = 0 := by
    by_cases hp : P ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
    · by_cases hne : P.Nonempty
      · apply interfaceMarkedPatternCoefficient_eq_zero_of_not_connected U hn M β t P
        intro hc
        exact hbad (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hp, hne, hc⟩)
      · have : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst P
        exact interfaceMarkedPatternCoefficient_empty U hn M β t
    · exact interfaceMarkedPatternCoefficient_eq_zero_of_not_subset U hn M β t P hp
  split_ifs
  · exact Finset.prod_eq_zero hP hz
  · rfl

/-- On supported families, the face-disjointness test is the RG vertex-support test. -/
theorem interfaceMarkedGas_supported_family_disjoint_iff
    (S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)))
    (hS : S ⊆ interfaceMarkedGasSupportedPatterns M) :
    (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q) ↔
      (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
        Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q)) := by
  have href (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (hP : P ∈ S) :
      ∀ q ∈ P, q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    have hp := (Finset.mem_powerset.mp (Finset.mem_filter.mp (hS hP)).1)
    intro q hq
    have hq' := hp hq
    have h := interfacePositiveBudgetReferencePatch_coe n Θ₁ Θ₂ (interfaceReferenceSurface M)
    exact h ▸ hq'
  constructor <;> intro h P hP Q hQ hne
  · exact (interfaceMarkedGas_faceDisjoint_iff_footprintDisjoint M (href P hP) (href Q hQ)).mp
      (h P hP Q hQ hne)
  · exact (interfaceMarkedGas_faceDisjoint_iff_footprintDisjoint M (href P hP) (href Q hQ)).mpr
      (h P hP Q hQ hne)

/-- The finite completion can use disjoint triangle supports in its compatibility test. -/
theorem interfaceMarkedGas_patternCompletion_restrict_support :
    (∑' S : Finset (Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      if ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q then
        ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P else 0) =
    ∑ S ∈ (interfaceMarkedGasSupportedPatterns M).powerset,
      if ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
          Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q) then
        ∏ P ∈ S, interfaceMarkedPatternCoefficient U hn M β t P else 0 := by
  rw [interfaceMarkedGas_patternCompletion_restrict U hn M β t]
  apply Finset.sum_congr rfl
  intro S hS
  have he := interfaceMarkedGas_supported_family_disjoint_iff M S (Finset.mem_powerset.mp hS)
  split_ifs <;> tauto

end
end TiltedIsing.Impl.Interface
