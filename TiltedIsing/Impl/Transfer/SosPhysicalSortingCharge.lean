-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalSortingCertificates
import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientFibers
import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Sorting-line charge comparison for relative history marks -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Integer occupancy of one cube. -/
def sosSortingSpinCount (b : Bool) : ℤ := if b then 1 else 0

private def chargeSupport (f : ℤ → Bool) : Set ℤ :=
  {k | (0 ≤ k ∧ f k = true) ∨ (k < 0 ∧ f k = false)}

private theorem finite_chargeSupport (f : ℤ → Bool) (hf : HasEnds f) :
    (chargeSupport f).Finite := by
  obtain ⟨⟨L,hL⟩,⟨U,hU⟩⟩ := hf
  apply (Set.finite_Ico (min L 0) (max U 0)).subset
  intro k hk
  change (0 ≤ k ∧ f k = true) ∨ (k < 0 ∧ f k = false) at hk
  rcases hk with ⟨hk,hs⟩ | ⟨hk,hs⟩
  · refine ⟨(min_le_right _ _).trans hk, ?_⟩
    by_contra hn
    exact Bool.false_ne_true ((hU k ((le_max_left _ _).trans
      (le_of_not_gt hn))).symm.trans hs)
  · refine ⟨?_, hk.trans_le (le_max_right _ _)⟩
    by_contra hn
    exact Bool.false_ne_true (hs.symm.trans (hL k ((lt_of_not_ge hn).trans_le
      (min_le_left _ _)) ))

private theorem charge_eq_sum (f : ℤ → Bool) (I : Finset ℤ)
    (hI : chargeSupport f ⊆ (I : Set ℤ)) :
    charge f = ∑ k ∈ I, (sosSortingSpinCount (f k) - sosSortingSpinCount (decide (k < 0))) := by
  let P : ℤ → Prop := fun k => 0 ≤ k ∧ f k = true
  let N : ℤ → Prop := fun k => k < 0 ∧ f k = false
  have hP : ↑(I.filter P) = ({k | P k} : Set ℤ) := by
    ext k
    exact ⟨fun hk => (Finset.mem_filter.mp hk).2,
      fun hk => Finset.mem_filter.mpr ⟨hI (Or.inl hk), hk⟩⟩
  have hN : ↑(I.filter N) = ({k | N k} : Set ℤ) := by
    ext k
    exact ⟨fun hk => (Finset.mem_filter.mp hk).2,
      fun hk => Finset.mem_filter.mpr ⟨hI (Or.inr hk), hk⟩⟩
  have hterm (k : ℤ) : sosSortingSpinCount (f k) - sosSortingSpinCount (decide (k < 0)) =
      (if P k then 1 else 0) - (if N k then 1 else 0) := by
    by_cases h : f k = true
    · by_cases hk : k < 0 <;> simp [sosSortingSpinCount, P, N, h, hk, not_le_of_gt]
    · have hf : f k = false := by cases he : f k <;> simp_all
      by_cases hk : k < 0 <;> simp [sosSortingSpinCount, P, N, hf, hk, not_le_of_gt]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  change (({k | P k}.ncard : ℤ) - ({k | N k}.ncard : ℤ)) =
    ((I.filter P).card : ℤ) - ((I.filter N).card : ℤ)
  rw [← hP, ← hN]
  simp only [Set.ncard_coe_finset]

/-- An ended fiber pair and a finite history pair with the same signed
changes have the same charge difference (§6.4 [`sec:sos-physical-limit`]). The
intermediate fibers outside the inner change set need not coincide. -/
theorem sosChargeDifference_eq_of_signedChanges (f g a b : ℤ → Bool)
    (hf : HasEnds f) (hg : HasEnds g) (ha : HasEnds a) (hb : HasEnds b)
    (he : ∀ k, sosSortingSpinCount (f k) - sosSortingSpinCount (g k) =
      sosSortingSpinCount (a k) - sosSortingSpinCount (b k)) :
    charge f - charge g = charge a - charge b := by
  let F := (finite_chargeSupport f hf).toFinset
  let G := (finite_chargeSupport g hg).toFinset
  let A := (finite_chargeSupport a ha).toFinset
  let B := (finite_chargeSupport b hb).toFinset
  let I := F ∪ G ∪ A ∪ B
  have hfI : chargeSupport f ⊆ (I : Set ℤ) := by
    intro k hk
    simp [I, F, hk]
  have hgI : chargeSupport g ⊆ (I : Set ℤ) := by
    intro k hk
    simp [I, G, hk]
  have haI : chargeSupport a ⊆ (I : Set ℤ) := by
    intro k hk
    simp [I, A, hk]
  have hbI : chargeSupport b ⊆ (I : Set ℤ) := by
    intro k hk
    simp [I, B, hk]
  rw [charge_eq_sum f I hfI, charge_eq_sum g I hgI, charge_eq_sum a I haI,
    charge_eq_sum b I hbI, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  linarith [he k]

/-- The sorting result needs only the signed changes from the complete
component on each line. Other outer changes may still be present on an
inner sorting line, as allowed by the carried-footprint proof. -/
theorem sosTetris_eq_of_history_signedChanges
    (i : Fin 3) (σ τ : Cube → Bool)
    (hs : HasFiberEnds i σ) (ht : HasFiberEnds i τ) (hmono : AntitoneIn i τ)
    (hcert : ∀ c : Cube, ∃ a b : Cube → Bool,
      HasEnds (fiber i a c) ∧ HasEnds (fiber i b c) ∧
      charge (fiber i a c) = charge (fiber i b c) ∧
      ∀ k, sosSortingSpinCount (fiber i σ c k) - sosSortingSpinCount (fiber i τ c k) =
        sosSortingSpinCount (fiber i a c k) - sosSortingSpinCount (fiber i b c k)) :
    tetris i σ = τ := by
  have he : ∀ c, charge (fiber i σ c) = charge (fiber i τ c) := by
    intro c
    obtain ⟨a,b,ha,hb,hq,h⟩ := hcert c
    have hc := sosChargeDifference_eq_of_signedChanges _ _ _ _ (hs c) (ht c) ha hb h
    omega
  have hsort : tetris i τ = τ := tetris_eq_self_of_antitone i τ ht hmono
  funext c
  rw [← hsort]
  change decide (cubeCoord c i < charge (fiber i σ c)) =
    decide (cubeCoord c i < charge (fiber i τ c))
  rw [he]

/-- A sorting line can be witnessed by its signed changes in one finite
component. The unchanged spins elsewhere on an inner line are irrelevant
to the charge calculation (§6.4 [`sec:sos-physical-limit`]). -/
def SosPhysicalSignedSortingCertificates (p : SosPhysicalTriple) : Prop :=
  ∀ (i : Fin 2),
    let j := i.castAdd 1
    let σ := occupiedCubeConfiguration (p (if i = 0 then 1 else 0))
    let τ := occupiedCubeConfiguration (p (if i = 0 then 2 else 1))
    HasFiberEnds j σ ∧ HasFiberEnds j τ ∧ AntitoneIn j τ ∧
      ∀ c : Cube, ∃ a b : Cube → Bool,
        HasEnds (fiber j a c) ∧ HasEnds (fiber j b c) ∧
        charge (fiber j a c) = charge (fiber j b c) ∧
        ∀ k, sosSortingSpinCount (fiber j σ c k) - sosSortingSpinCount (fiber j τ c k) =
          sosSortingSpinCount (fiber j a c k) - sosSortingSpinCount (fiber j b c k)

/-- The two physical sorting identities follow from the signed-change
certificates in the two source directions. -/
theorem sosPhysicalSortingIdentities_of_signedCertificates (p : SosPhysicalTriple)
    (h : SosPhysicalSignedSortingCertificates p) :
    physicalSosT1Height (p 1) = p 2 ∧ physicalSosT2Height (p 0) = p 1 := by
  have h0 := h 0
  have h1 := h 1
  apply sosPhysicalSortingIdentities_of_tetris p
  · exact sosTetris_eq_of_history_signedChanges _ _ _ h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  · exact sosTetris_eq_of_history_signedChanges _ _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2

end
end TiltedIsing.Impl.Transfer
end
