-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumReach
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneChildReach
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumContractionRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOversizeAddress
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import Mathlib.Tactic

/-! # A far or oversize child of a nonzero datum forces a long datum

Let `d` be a colour datum, `j` a family of original fast addresses, one for each child, such that
every child row is nonzero at the child word of a vertex `(π, u, h)` and an external word `y`.
Then every external position `(y pin).2` is within six times the total length of the datum
(the sum of the child lengths and the selected line lengths of `h`) of every support vertex of
every primitive of every child. Consequently, if the pinned external position is within `ρ` of a
centre `c₀` and some primitive has a support vertex at distance at least `ρ + 6 R` from `c₀`, the
total length is at least `R`; and if some primitive has at least `N` edges, the total length is
at least `N - 1`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

private theorem uvPlane_exists_slot_of_owner {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) {j : Fin N} {i : Fin r}
    (he : a.owner j = i) : ∃ k : Fin (a.words i).length, (a.words i).get k = j := by
  subst i
  exact ⟨a.wordSlot j, a.get_wordSlot j⟩

private theorem uvPlane_lattice_length_zero : firstIntegrationLatticeLength (0 : Pt) = 0 := by
  simp [firstIntegrationLatticeLength, momentumNorm]

/-- **Datum reach.** In a nonzero datum address, every external position is within six times the
total length of every support vertex of every primitive of every fast child. -/
theorem uvPlaneDatum_pin_vertex_dist_le
    [LinearOrder FieldOccurrence] {r b n : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (s : ℝ) (lc : JetLocalCoefficients) (hJ : J = JetKernel.localize p s lc)
    (d : JetKernelOneStepColorDatum (r + 1)) (V : Finset Pt)
    (π : Equiv.Perm (Fin d.external)) (u : ↥(uvPlaneInternalWords d.pairs V))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (y : Fin d.external → JetLeg × Pt)
    (j : Fin (r + 1) → UVPlaneFastRawAddress A O b)
    (hrow : ∀ i, (j i).weight C loc emit amp (uvPlaneSupportSites sites) J [] (d.family.words i).length
      (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y)
        (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) i)
      (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y)
        (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) i) ≠ 0)
    (pin : Fin d.external) (l : Fin (r + 1))
    {k : O} {I : Finset (Fin (2 * b))} {P : Fin (k.val + 1) → A}
    {hh : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) b}
    (hl : j l = Sum.inr ⟨k, I, P, hh⟩) {v : Fin (k.val + 1)} {a : HexVertex}
    (ha : a ∈ (P v).val.support) :
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - (y pin).2) ≤
      6 * ((∑ i, UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) (j i)) +
        physicalT3PlaneVertexSelectedLength
          (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V))) := by
  classical
  set vertex : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V) :=
    ⟨Fin.elim0, π, u, h⟩ with hvertex
  set occ := physicalT3PlaneOccurrences (a := d.family) (word := []) (S := uvPlaneInternalWords d.pairs V)
    (Prod.fst ∘ y) (Prod.snd ∘ y) vertex with hocc
  let pos : Fin (d.pairs + d.pairs + d.external) → Pt := fun σ => (occ σ).2
  let Lh : Fin (r + 1) → ℝ := fun i => UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) (j i)
  have hLh0 : ∀ i, 0 ≤ Lh i := fun i => UVPlaneFastRawAddress.length_nonneg _ (j i)
  let dd : Pt → Pt → ℝ := fun x z => firstIntegrationLatticeLength (x - z)
  have hd0 : ∀ x z, 0 ≤ dd x z := fun x z => firstIntegrationLatticeLength_nonneg _
  have hdsymm : ∀ x z, dd x z = dd z x := fun x z => firstIntegrationLatticeLength_sub_comm x z
  have htri : ∀ x z w, dd x w ≤ dd x z + dd z w := by
    intro x z w
    have h1 := firstIntegrationLatticeLength_add_le (x - z) (z - w)
    have h2 : x - z + (z - w) = x - w := by abel
    rw [h2] at h1
    exact h1
  -- the child word is the restriction of the occurrences
  have hword : ∀ i, physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y) vertex i =
      occ ∘ (d.family.words i).get := fun i => rfl
  have hW : ∀ σ τ, d.family.owner σ = d.family.owner τ →
      dd (pos σ) (pos τ) ≤ (fun i => 4 * Lh i) (d.family.owner σ) := by
    intro σ τ hστ
    obtain ⟨kσ, hkσ⟩ := uvPlane_exists_slot_of_owner d.family (rfl : d.family.owner σ = d.family.owner σ)
    obtain ⟨kτ, hkτ⟩ := uvPlane_exists_slot_of_owner d.family hστ.symm
    have h0 := hrow (d.family.owner σ)
    have hposσ : (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y) vertex
        (d.family.owner σ)) kσ = pos σ := by
      show (occ ((d.family.words (d.family.owner σ)).get kσ)).2 = (occ σ).2
      rw [hkσ]
    have hposτ : (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y) vertex
        (d.family.owner σ)) kτ = pos τ := by
      show (occ ((d.family.words (d.family.owner σ)).get kτ)).2 = (occ τ).2
      rw [hkτ]
    rcases hji : j (d.family.owner σ) with u' | ⟨k', I', P', hh'⟩
    · rw [hji] at h0
      have hc := uvPlaneFastRawAddress_inl_coincident C loc emit amp (uvPlaneSupportSites sites) J []
        _ _ _ h0 s lc hJ kσ kτ
      have hc' : pos σ = pos τ := hposσ.symm.trans (hc.trans hposτ)
      simp only [dd, hc', sub_self, uvPlane_lattice_length_zero]
      have : Lh (d.family.owner σ) = 0 := by
        simp only [Lh, hji, UVPlaneFastRawAddress.length]
      simp [this]
    · rw [hji] at h0
      have this := uvPlaneFastRawAddress_inr_leg_dist_le C loc emit amp sites J [] _ _ _ k' I' P' hh'
        h0 kσ kτ
      have this' : firstIntegrationLatticeLength (pos σ - pos τ) ≤ 4 *
          UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
            (Sum.inr ⟨k', I', P', hh'⟩ : UVPlaneFastRawAddress A O b) := by
        rw [← hposσ, ← hposτ]
        exact this
      simp only [dd, Lh, hji]
      exact this'
  -- the occurrence matrix
  have hocc_cast : ∀ k : Fin (d.pairs + d.pairs),
      occ (Fin.castAdd d.external k) = u.val k := by
    intro k
    show Fin.append (u.val) (fun i => (((Prod.fst ∘ y) ∘ π) i, ((Prod.snd ∘ y) ∘ π) i))
      (Fin.castAdd d.external k) = _
    exact Fin.append_left _ _ k
  let L : Matrix (Fin d.pairs) (Fin d.pairs) ℝ := fun i j' =>
    firstIntegrationLatticeLength
      ((u.val (Fin.castAdd d.pairs i)).2 - (u.val (Fin.natAdd d.pairs j')).2)
  have hL : ∀ i j', L i j' = dd (pos (Fin.castAdd d.external (Fin.castAdd d.pairs i)))
      (pos (Fin.castAdd d.external (Fin.natAdd d.pairs j'))) := by
    intro i j'
    have h1 := congrArg Prod.snd (hocc_cast (Fin.castAdd d.pairs i))
    have h2 := congrArg Prod.snd (hocc_cast (Fin.natAdd d.pairs j'))
    exact congrArg₂ (fun a b => firstIntegrationLatticeLength (a - b)) h1.symm h2.symm
  have key := slot_pair_le_of_wickHistory d.family pos dd hd0 hdsymm htri (fun i => 4 * Lh i)
    (fun i => by have := hLh0 i; positivity) hW h.1.val h.1.property h.2.val
    (Finset.mem_filter.mp h.2.property).2 L hL
  -- the pinned slot and a slot of the child `l`
  let σp : Fin (d.pairs + d.pairs + d.external) := Fin.natAdd (d.pairs + d.pairs) (π.symm pin)
  have hpinpos : pos σp = (y pin).2 := by
    have : occ σp = (((Prod.fst ∘ y) ∘ π) (π.symm pin), ((Prod.snd ∘ y) ∘ π) (π.symm pin)) := by
      show Fin.append (u.val) (fun i => (((Prod.fst ∘ y) ∘ π) i, ((Prod.snd ∘ y) ∘ π) i))
        (Fin.natAdd (d.pairs + d.pairs) (π.symm pin)) = _
      exact Fin.append_right _ _ _
    simp only [pos, this, Function.comp_apply, Equiv.apply_symm_apply]
  have hlen : 0 < (d.family.words l).length := by
    rw [d.length]
    omega
  let kτ : Fin (d.family.words l).length := ⟨0, hlen⟩
  let τl : Fin (d.pairs + d.pairs + d.external) := (d.family.words l).get kτ
  have hτl : d.family.owner τl = l := d.family.support l _ (List.get_mem _ _)
  have h0 := hrow l
  rw [hl] at h0
  have hlegτ := uvPlaneFastRawAddress_inr_vertex_dist_le C loc emit amp sites J []
    _ _ _ k I P hh h0 kτ ha
  have hposτ : (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y) vertex l) kτ =
      pos τl := rfl
  have hlegτ' : firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - pos τl) ≤
      2 * UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
        (Sum.inr ⟨k, I, P, hh⟩ : UVPlaneFastRawAddress A O b) := by
    rw [← hposτ]
    exact hlegτ
  have hkey := key σp τl
  rw [hpinpos] at hkey
  have hsel : physicalT3PlaneVertexSelectedLength vertex = vacuumPlanarContractionLength L h.2.val :=
    rfl
  have hsel0 : 0 ≤ physicalT3PlaneVertexSelectedLength vertex := by
    rw [hsel]
    exact vacuumPlanarContractionLength_nonneg _ _ (fun _ _ => firstIntegrationLatticeLength_nonneg _)
  have hsumW : ∑ i, 4 * Lh i = 4 * ∑ i, Lh i := (Finset.mul_sum _ _ _).symm
  have hLl : Lh l ≤ ∑ i, Lh i :=
    Finset.single_le_sum (f := Lh) (fun i _ => hLh0 i) (Finset.mem_univ l)
  have hLhl : Lh l = UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
      (Sum.inr ⟨k, I, P, hh⟩ : UVPlaneFastRawAddress A O b) := by
    simp only [Lh, hl]
  have htr := firstIntegrationLatticeLength_add_le (torusFirstStepModeCoordinates a.1 - pos τl)
    (pos τl - (y pin).2)
  have htr2 : torusFirstStepModeCoordinates a.1 - pos τl + (pos τl - (y pin).2) =
      torusFirstStepModeCoordinates a.1 - (y pin).2 := by abel
  rw [htr2] at htr
  have hcomm : firstIntegrationLatticeLength (pos τl - (y pin).2) =
      firstIntegrationLatticeLength ((y pin).2 - pos τl) :=
    firstIntegrationLatticeLength_sub_comm _ _
  have hkey' : firstIntegrationLatticeLength ((y pin).2 - pos τl) ≤
      4 * ∑ i, Lh i + physicalT3PlaneVertexSelectedLength vertex := by
    refine le_trans hkey (le_of_eq ?_)
    rw [hsel, Finset.mul_sum]
    congr
  rw [← hLhl] at hlegτ'
  linarith

end TiltedIsing.Impl.RG.Packet3
