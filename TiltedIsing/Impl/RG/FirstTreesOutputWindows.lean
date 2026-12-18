-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesExteriorRestriction
import Mathlib.Tactic

/-! # Exhaustive finite windows of physical external occurrences

The first integration has two physical colour fields. They are embedded
in the first two slots of `FieldOccurrence`; the later chiral splitting
uses the full four-slot carrier. An arbitrary enumeration of lattice
sites fixes the exterior ordering consistently in every window.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The first `n` sites in a fixed enumeration of the plane. -/
def firstTreeWindowSite (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (j : Fin n) : ℤ × ℤ :=
  sites j.val

/-- Actual physical colour and site of an output generator. -/
def firstTreeWindowOutput (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (j : Fin (2*n)) : FieldOccurrence :=
  if h : j.val < n then (0,sites j.val) else (1,sites (j.val-n))

theorem firstTreeWindowOutput_injective (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) :
    Function.Injective (firstTreeWindowOutput sites n) := by
  intro i j hij
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · have h := congrArg Prod.snd hij
    simp only [firstTreeWindowOutput,dif_pos hi,dif_pos hj] at h
    apply Fin.ext
    exact sites.injective h
  · have h := congrArg Prod.fst hij
    simp [firstTreeWindowOutput,hi,hj] at h
  · have h := congrArg Prod.fst hij
    simp [firstTreeWindowOutput,hi,hj] at h
  · have h := congrArg Prod.snd hij
    simp only [firstTreeWindowOutput,dif_neg hi,dif_neg hj] at h
    have h' := sites.injective h
    apply Fin.ext
    omega

theorem firstTreeWindowOutput_coordinate (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (j : Fin (2*n)) :
    (firstTreeWindowOutput sites n j).2 = firstTreeOutputCoordinate (firstTreeWindowSite sites n) j := by
  unfold firstTreeOutputCoordinate
  by_cases h : j.val < n
  · have hj : Fin.cast (two_mul n) j = (⟨j.val,h⟩ : Fin n).castAdd n := Fin.ext rfl
    simp only [firstTreeWindowOutput,dif_pos h,hj,Fin.append_left,firstTreeWindowSite]
  · have hj : Fin.cast (two_mul n) j =
        Fin.natAdd n (⟨j.val-n,by omega⟩ : Fin n) := Fin.ext (by simp; omega)
    simp only [firstTreeWindowOutput,dif_neg h,hj,Fin.append_right,firstTreeWindowSite]

theorem firstTreeWindowOutput_extend (sites : ℕ ≃ (ℤ × ℤ)) {m n : ℕ}
    (h : m ≤ n) (j : Fin (2*m)) :
    firstTreeWindowOutput sites n (firstTreeOutputIndex (Fin.castLE h) j) =
      firstTreeWindowOutput sites m j := by
  by_cases hj : j.val < m
  · have hn : j.val < n := lt_of_lt_of_le hj h
    simp [firstTreeOutputIndex,firstTreeWindowOutput,hj,hn]
  · have hn : ¬ n+(j.val-m) < n := by omega
    simp [firstTreeOutputIndex,firstTreeWindowOutput,hj,hn]

/-- The finite support of a physical output window. -/
def firstTreeWindowSupport (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) : Finset FieldOccurrence :=
  Finset.univ.image (firstTreeWindowOutput sites n)

/-- Extract the labels of a prescribed support within a window. -/
noncomputable def firstTreeWindowLabels (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (S : Finset FieldOccurrence) : Finset (Fin (2*n)) :=
  S.preimage (firstTreeWindowOutput sites n) (firstTreeWindowOutput_injective sites n).injOn

theorem firstTreeWindowLabels_image (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites n) :
    (firstTreeWindowLabels sites n S).image (firstTreeWindowOutput sites n) = S := by
  ext x
  simp only [Finset.mem_image,firstTreeWindowLabels,Finset.mem_preimage]
  constructor
  · rintro ⟨j,hj,rfl⟩; exact hj
  · intro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hS hx)
    exact ⟨j,hx,rfl⟩

theorem firstTreeWindowLabels_extend (sites : ℕ ≃ (ℤ × ℤ)) {m n : ℕ}
    (h : m ≤ n) (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites m) :
    (firstTreeWindowLabels sites m S).image (firstTreeOutputIndex (Fin.castLE h)) =
      firstTreeWindowLabels sites n S := by
  ext j
  simp only [Finset.mem_image,firstTreeWindowLabels,Finset.mem_preimage]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa only [firstTreeWindowOutput_extend] using hi
  · intro hj
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hS hj)
    have he : firstTreeOutputIndex (Fin.castLE h) i = j :=
      firstTreeWindowOutput_injective sites n
        ((firstTreeWindowOutput_extend sites h i).trans hi)
    exact ⟨i,by simpa only [hi] using hj,he⟩

/-- Actual source coefficient at a global physical support in a window. -/
noncomputable def firstTreeSourceWindowCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) : ℂ :=
  (monomialBasis n).coord (firstTreeWindowLabels sites n S)
    (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c (firstTreeWindowSite sites n) i)

/-- Compatibility is proved for the actual source coefficients, with no
envelope, nonsingularity or extra source hypothesis. -/
theorem firstTreeSourceWindowCoefficient_extend
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) {m n : ℕ} (h : m ≤ n)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites m) :
    firstTreeSourceWindowCoefficient Q L T D twist ζ radius c sites m i S =
      firstTreeSourceWindowCoefficient Q L T D twist ζ radius c sites n i S := by
  have he := firstTreeCanonicalSourceSeriesTerm_coordinate_restrict Q L T D twist ζ radius c
    (firstTreeWindowSite sites n) (Fin.castLE h) (fun _ _ hij => hij) i
    (firstTreeWindowLabels sites m S)
  rw [firstTreeWindowLabels_extend sites h S hS] at he
  exact he

/-- Supports of the two physical fields, before chiral decomposition. -/
def FirstTreePhysicalSupport (S : Finset FieldOccurrence) : Prop :=
  ∀ x ∈ S, x.1 = 0 ∨ x.1 = 1

/-- A finite window containing the spatial coordinates of a support. -/
def firstTreeSupportWindowSize (sites : ℕ ≃ (ℤ × ℤ)) (S : Finset FieldOccurrence) : ℕ :=
  S.sup (fun x => sites.symm x.2+1)

theorem firstTreeWindowSupport_physical (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites n) :
    FirstTreePhysicalSupport S := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hS hx)
  unfold firstTreeWindowOutput
  split_ifs <;> simp

theorem firstTreePhysicalSupport_subset_window (sites : ℕ ≃ (ℤ × ℤ))
    (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S) :
    S ⊆ firstTreeWindowSupport sites (firstTreeSupportWindowSize sites S) := by
  intro x hx
  let n := firstTreeSupportWindowSize sites S
  have hxn : sites.symm x.2 < n := by
    have h := Finset.le_sup (f := fun x : FieldOccurrence => sites.symm x.2+1) hx
    change sites.symm x.2+1 ≤ n at h
    omega
  rcases hS x hx with hc | hc
  · apply Finset.mem_image.mpr
    refine ⟨⟨sites.symm x.2,by omega⟩,Finset.mem_univ _,?_⟩
    change firstTreeWindowOutput sites n ⟨sites.symm x.2,by omega⟩ = x
    simp only [firstTreeWindowOutput,hxn,dif_pos,Equiv.apply_symm_apply]
    exact Prod.ext hc.symm rfl
  · apply Finset.mem_image.mpr
    refine ⟨⟨n+sites.symm x.2,by omega⟩,Finset.mem_univ _,?_⟩
    change firstTreeWindowOutput sites n ⟨n+sites.symm x.2,by omega⟩ = x
    have hnot : ¬ n+sites.symm x.2 < n := by omega
    simp only [firstTreeWindowOutput,hnot,dif_neg,Nat.add_sub_cancel_left,Equiv.apply_symm_apply]
    exact Prod.ext hc.symm rfl

theorem firstTreeSupportWindowSize_le (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstTreeSupportWindowSize sites S ≤ n := by
  apply Finset.sup_le
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hS hx)
  unfold firstTreeWindowOutput
  split_ifs with hj
  · simpa only [Equiv.symm_apply_apply] using Nat.succ_le_of_lt hj
  · simp only [Equiv.symm_apply_apply]
    have h := j.isLt
    omega

/-- A single global source summand. Its coefficient is extracted on the
smallest enumeration prefix containing its support. Nonphysical slots
are absent from the source interaction and consequently have coefficient zero. -/
noncomputable def firstTreeSourceGlobalCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) : ℂ :=
  if FirstTreePhysicalSupport S then
    firstTreeSourceWindowCoefficient Q L T D twist ζ radius c sites
      (firstTreeSupportWindowSize sites S) i S else 0

/-- Extraction in any containing window gives the same global source
coefficient. In particular, its complex value is independent of window size. -/
theorem firstTreeSourceGlobalCoefficient_eq_window
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstTreeSourceGlobalCoefficient Q L T D twist ζ radius c sites i S =
      firstTreeSourceWindowCoefficient Q L T D twist ζ radius c sites n i S := by
  have hphysical := firstTreeWindowSupport_physical sites n S hS
  rw [firstTreeSourceGlobalCoefficient,if_pos hphysical]
  exact firstTreeSourceWindowCoefficient_extend Q L T D twist ζ radius c sites
    (firstTreeSupportWindowSize_le sites n S hS) i S
    (firstTreePhysicalSupport_subset_window sites S hphysical)

end TiltedIsing.Impl.RG
