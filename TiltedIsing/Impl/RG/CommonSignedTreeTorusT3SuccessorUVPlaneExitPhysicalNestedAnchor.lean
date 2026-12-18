-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalFastAnchor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalTreeReach
import Mathlib.Tactic

/-! # Anchoring of the slots of a nonzero nested plane datum

A nonzero datum address has all its occurrences, internal and external, within its length of the
finite anchor set, provided one of its children is a fast child. The compensator children have all
their slots at one position; the fast children are anchored by
`uvPlaneFastRawAddress_inr_slot_anchor`; and a Wick spanning tree connects every compensator child
to a fast child (`slot_potential_le_of_wickHistory`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

private theorem exists_slot_of_owner {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) {j : Fin N} {i : Fin r}
    (he : a.owner j = i) : ∃ k : Fin (a.words i).length, (a.words i).get k = j := by
  subst i
  exact ⟨a.wordSlot j, a.get_wordSlot j⟩

/-- Every occurrence of a nonzero datum address lies within the length of the address of the
anchor set, provided its fast children satisfy the anchoring estimate and its compensator children
the coincidence estimate, and some child is a fast child. -/
theorem uvPlaneDatumAddress_slot_anchor_le_length
    {F : PhysicalT3PlaneShellCutoff} {s : ℕ} {dd : JetKernelOneStepColorDatum (s + 1)}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {b : ℕ}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (row : UVPlaneFastRawAddress A O b → SourceWord → (n : ℕ) → (Fin n → JetLeg) →
      (Fin n → Pt) → ℂ)
    (sites : ℕ ≃ HexCoord) (Y : Finset Pt) (hY : Y.Nonempty)
    (hinl : ∀ (u : Unit) w m α x, row (Sum.inl u) w m α x ≠ 0 → ∀ i j, x i = x j)
    (hinr : ∀ c w m α x, row (Sum.inr c) w m α x ≠ 0 → ∀ t,
      uvPlaneAnchorDist Y hY (x t) ≤
        UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites (Sum.inr c))
    (out : Fin 4 → JetLeg × Pt) (a : UVPlaneDatumAddress F dd (UVPlaneFastRawAddress A O b))
    (hw : a.weight g row out ≠ 0) (hfast : ∃ i c, a.2 i = Sum.inr c) :
    ∃ he : dd.external = 4, ∀ σ : Fin (dd.pairs + dd.pairs + dd.external),
      uvPlaneAnchorDist Y hY (physicalT3PlaneOccurrences (Prod.fst ∘ out ∘ Fin.cast he)
        (Prod.snd ∘ out ∘ Fin.cast he) a.1 σ).2 ≤
        a.length (UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites) := by
  have hw' := hw
  unfold UVPlaneDatumAddress.weight at hw'
  have he : dd.external = 4 := by
    by_contra he
    exact hw' (dif_neg he)
  refine ⟨he, ?_⟩
  rw [dif_pos he] at hw'
  have hprod := right_ne_zero_of_mul hw'
  let α := Prod.fst ∘ out ∘ Fin.cast he
  let x := Prod.snd ∘ out ∘ Fin.cast he
  let occ := physicalT3PlaneOccurrences (a := dd.family) (word := []) (S := F.internal dd.pairs)
    α x a.1
  have hchild : ∀ i : Fin (s + 1),
      row (a.2 i) (subword [] a.1.1 i) (dd.family.words i).length
        (Prod.fst ∘ (occ ∘ (dd.family.words i).get))
        (Prod.snd ∘ (occ ∘ (dd.family.words i).get)) ≠ 0 := by
    intro i
    have h1 := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    dsimp only at h1
    split_ifs at h1 with hm
    · exact h1
    · exact absurd rfl h1
  have hcsub : ∀ i : Fin (s + 1), ∀ σ : Fin (dd.pairs + dd.pairs + dd.external),
      dd.family.owner σ = i → ∃ k : Fin (dd.family.words i).length,
        (dd.family.words i).get k = σ := fun i σ h => exists_slot_of_owner dd.family h
  let pos : Fin (dd.pairs + dd.pairs + dd.external) → Pt := fun σ => (occ σ).2
  let childLen : UVPlaneFastRawAddress A O b → ℝ :=
    UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites
  let M : ℝ := ∑ i, childLen (a.2 i)
  have hcomp : ∀ σ τ, (∃ u : Unit, a.2 (dd.family.owner σ) = Sum.inl u) →
      dd.family.owner τ = dd.family.owner σ → pos σ = pos τ := by
    intro σ τ ⟨u, hu⟩ hτ
    obtain ⟨kσ, hkσ⟩ := hcsub _ σ rfl
    obtain ⟨kτ, hkτ⟩ := hcsub _ τ hτ
    have h0 := hchild (dd.family.owner σ)
    rw [hu] at h0
    have h := hinl u _ _ _ _ h0 kσ kτ
    simp only [Function.comp_apply] at h
    rw [hkσ, hkτ] at h
    exact h
  have hM : ∀ σ, ¬ (∃ u : Unit, a.2 (dd.family.owner σ) = Sum.inl u) →
      uvPlaneAnchorDist Y hY (pos σ) ≤ M := by
    intro σ hnc
    rcases hai : a.2 (dd.family.owner σ) with u | c
    · exact absurd ⟨u, hai⟩ hnc
    · have h0 : row (Sum.inr c) (subword [] a.1.1 (dd.family.owner σ))
          (dd.family.words (dd.family.owner σ)).length
          (Prod.fst ∘ (occ ∘ (dd.family.words (dd.family.owner σ)).get))
          (Prod.snd ∘ (occ ∘ (dd.family.words (dd.family.owner σ)).get)) ≠ 0 := by
        rw [← hai]
        exact hchild _
      have h := hinr c _ _ _ _ h0 (dd.family.wordSlot σ)
      have hpos : (Prod.snd ∘ (occ ∘ (dd.family.words (dd.family.owner σ)).get))
          (dd.family.wordSlot σ) = pos σ := by
        show (occ ((dd.family.words (dd.family.owner σ)).get (dd.family.wordSlot σ))).2 =
          (occ σ).2
        rw [dd.family.get_wordSlot σ]
      rw [hpos] at h
      have hsum : childLen (a.2 (dd.family.owner σ)) ≤ M :=
        Finset.single_le_sum (f := fun i => childLen (a.2 i))
          (fun i _ => UVPlaneFastRawAddress.length_nonneg sites (a.2 i)) (Finset.mem_univ _)
      rw [hai] at hsum
      exact h.trans hsum
  have hex : ∃ v, ¬ (∃ u : Unit, a.2 v = Sum.inl u) := by
    obtain ⟨i, c, hi⟩ := hfast
    refine ⟨i, ?_⟩
    rintro ⟨u, hu⟩
    rw [hi] at hu
    cases hu
  have hocc_cast : ∀ k : Fin (dd.pairs + dd.pairs),
      occ (Fin.castAdd dd.external k) = a.1.2.2.1.val k := by
    intro k
    show Fin.append (a.1.2.2.1.val) (fun i => ((α ∘ a.1.2.1) i, (x ∘ a.1.2.1) i))
      (Fin.castAdd dd.external k) = _
    exact Fin.append_left _ _ k
  let L : Matrix (Fin dd.pairs) (Fin dd.pairs) ℝ := fun i j =>
    firstIntegrationLatticeLength
      (((a.1.2.2.1.val) (Fin.castAdd dd.pairs i)).2 - ((a.1.2.2.1.val) (Fin.natAdd dd.pairs j)).2)
  have hL : ∀ i j, L i j = firstIntegrationLatticeLength
      (pos (Fin.castAdd dd.external (Fin.castAdd dd.pairs i)) -
        pos (Fin.castAdd dd.external (Fin.natAdd dd.pairs j))) := by
    intro i j
    have h1 := congrArg Prod.snd (hocc_cast (Fin.castAdd dd.pairs i))
    have h2 := congrArg Prod.snd (hocc_cast (Fin.natAdd dd.pairs j))
    exact congrArg₂ (fun u v => firstIntegrationLatticeLength (u - v)) h1.symm h2.symm
  have key := slot_potential_le_of_wickHistory dd.family pos (uvPlaneAnchorDist Y hY)
    (fun u v => firstIntegrationLatticeLength (u - v))
    (fun _ _ => firstIntegrationLatticeLength_nonneg _)
    (fun u v => firstIntegrationLatticeLength_sub_comm u v)
    (fun u v => uvPlaneAnchorDist_le_add Y hY u v)
    (fun v => ∃ u : Unit, a.2 v = Sum.inl u) hcomp M hM hex
    a.1.2.2.2.1.val a.1.2.2.2.1.property a.1.2.2.2.2.val
    (Finset.mem_filter.mp a.1.2.2.2.2.property).2 L hL
  intro σ
  unfold UVPlaneDatumAddress.length
  exact key σ

end TiltedIsing.Impl.RG.Packet3
