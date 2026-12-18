-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderRecovery
public import TiltedIsing.Impl.Transfer.InterfaceDecoderAtoms
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoder
public import TiltedIsing.Impl.Interface.InterfaceReferenceCubeTilted

/-! # The lower-stage records of the encoder determine the lower stages of the history

§6.2.6 [`sec:height-decoding`], recovering the heights: by Lemma 3.18 [`lem:sos-column-component`], one component at the
horizontal reference face `p_z` of a column `z` records all changes to this column in the first two inverse moves, and
at each move the changed cubes form a vertical interval. This is used in the proof of
Theorem 6.3 [`thm:interface-gff-complete`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  For a pair `(M, X)` of a
physical tiling and a complete history over its reference, `s` a diagonal site and `c` a cube over
`s` (`diagProj c = s`), the surface datum of the encoded configuration at `s` lists the cube `c`, as an
offset from the reference cube over `s`,

* in the first-stage changes of one of its records iff `X.lower.intermediate c ≠ phi c`
  (`interfaceDatum_firstStage_iff`);
* in the second-stage changes of one of its records iff `X.lower.finalSurface c ≠ X.lower.intermediate c`
  (`interfaceDatum_secondStage_iff`),

provided every visible group meeting `s` is planar at `s` (the datum at `s` is not the exceptional
value `none`).  This is the recovery lemma of the decoder: precision follows from
`interfaceHistory_intermediate_ne_iff` and `interfaceHistory_final_ne_iff`; recovery from the
footprint covering of changed cubes (`InterfaceDecoderRecovery.lean`), the planar component of the
hexagon of the cube, and the finiteness of the changed cubes on each diagonal fibre.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

/-! ## Finiteness of the changes on a diagonal fibre -/

section Fibre

theorem tilted_fibre_true_below {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x : ℤ × ℤ) :
    ∃ K : ℤ, ∀ k ≤ K, σ (diagonalFibrePoint x k) = true := by
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have ha : (0 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  set N : ℝ := ((n : ℕ) : ℝ)
  set a : ℝ := ((Θ₁ : ℕ) : ℝ)
  set b : ℝ := ((Θ₂ : ℕ) : ℝ)
  have hA : 0 < N + a + b := by linarith
  set C : ℝ := N / 2 + a * ((x.1 : ℝ) + 1 / 2) + b * ((x.2 : ℝ) + 1 / 2) + (M : ℝ) * N with hC
  obtain ⟨k₀, hk₀⟩ := exists_int_lt (-C / (N + a + b))
  have hk₀' : (k₀ : ℝ) * (N + a + b) < -C := (lt_div_iff₀ hA).mp hk₀
  refine ⟨k₀, fun k hk => ?_⟩
  have hkr : (k : ℝ) ≤ k₀ := by exact_mod_cast hk
  have hk' : (k : ℝ) * (N + a + b) < -C := by nlinarith
  have hslab : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (diagonalFibrePoint x k) := by
    unfold TiltedIsing.InBottomSlab diagonalFibrePoint
    simp only [Int.cast_add]
    have h2 : (a * ((x.1 : ℝ) + k + 1 / 2) + b * ((x.2 : ℝ) + k + 1 / 2)) / N <
        -(M : ℝ) - ((k : ℝ) + 1 / 2) := by
      rw [div_lt_iff₀ hN]
      nlinarith [hk', hC]
    linarith
  exact hσ.2.1 _ hslab

theorem tilted_fibre_false_above {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x : ℤ × ℤ) :
    ∃ K : ℤ, ∀ k ≥ K, σ (diagonalFibrePoint x k) = false := by
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have ha : (0 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  set N : ℝ := ((n : ℕ) : ℝ)
  set a : ℝ := ((Θ₁ : ℕ) : ℝ)
  set b : ℝ := ((Θ₂ : ℕ) : ℝ)
  have hA : 0 < N + a + b := by linarith
  set C : ℝ := (M : ℝ) * N - a * ((x.1 : ℝ) + 1 / 2) - b * ((x.2 : ℝ) + 1 / 2) - N / 2 with hC
  refine ⟨⌈C / (N + a + b)⌉ + 1, fun k hk => ?_⟩
  have hlt' : ⌈C / (N + a + b)⌉ < k := by omega
  have h1 : C / (N + a + b) < (k : ℝ) :=
    (Int.le_ceil _).trans_lt (by exact_mod_cast hlt')
  have h1' : C < (k : ℝ) * (N + a + b) := (div_lt_iff₀ hA).mp h1
  have hslab : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (diagonalFibrePoint x k) := by
    unfold TiltedIsing.InTopSlab diagonalFibrePoint
    simp only [Int.cast_add]
    have h2 : (M : ℝ) - ((k : ℝ) + 1 / 2) <
        (a * ((x.1 : ℝ) + k + 1 / 2) + b * ((x.2 : ℝ) + k + 1 / 2)) / N := by
      rw [lt_div_iff₀ hN]
      nlinarith [h1', hC]
    linarith
  exact hσ.2.2 _ hslab

/-- Two tilted configurations differ at finitely many cubes of each diagonal fibre. -/
theorem tilted_fibre_diff_finite {n Θ₁ Θ₂ : ℕ+} {M M' : ℕ} {σ τ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (hτ : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M')
    (x : ℤ × ℤ) :
    {k : ℤ | σ (diagonalFibrePoint x k) ≠ τ (diagonalFibrePoint x k)}.Finite := by
  obtain ⟨K₁, h₁⟩ := tilted_fibre_true_below hσ x
  obtain ⟨K₂, h₂⟩ := tilted_fibre_true_below hτ x
  obtain ⟨K₃, h₃⟩ := tilted_fibre_false_above hσ x
  obtain ⟨K₄, h₄⟩ := tilted_fibre_false_above hτ x
  refine (Set.finite_Icc (min K₁ K₂) (max K₃ K₄)).subset ?_
  intro k hk
  simp only [Set.mem_setOf_eq] at hk
  constructor
  · by_contra hlt
    push Not at hlt
    have := h₁ k (by omega)
    have := h₂ k (by omega)
    simp_all
  · by_contra hlt
    push Not at hlt
    have := h₃ k (by omega)
    have := h₄ k (by omega)
    simp_all

end Fibre

/-! ## Finiteness of the relative cubes over a finite planar component -/

section Finite

variable {L : AddSubgroup HexCoord}

theorem planarRelativeCubes_finite (S : Set (QuotientHexVertex L)) (C : Set Cube) (x : ℤ × ℤ)
    (ref : Cube) (hcomp : (planarComponent L S (blackVertex x)).Finite)
    (hfib : ∀ s : ℤ × ℤ, {k : ℤ | C (diagonalFibrePoint s k)}.Finite) :
    (planarRelativeCubes L S C x ref).Finite := by
  set comp := planarComponent L S (blackVertex x) with hcompdef
  have hD : {s : ℤ × ℤ | blackVertex s ∈ comp}.Finite := by
    refine (hcomp.preimage (f := blackVertex) ?_)
    intro a _ b _ hab
    simpa [blackVertex] using hab
  have hT : {c : Cube | C c ∧ CubeOver comp c}.Finite := by
    refine (hD.biUnion (fun s _ => ((hfib s).image (diagonalFibrePoint s)))).subset ?_
    intro c hc
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    refine ⟨diagProj c, ?_, c.2.2, ?_, ?_⟩
    · have := hc.2 0
      rwa [hexTri_zero] at this
    · have : diagonalFibrePoint (diagProj c) c.2.2 = c := by
        simp [diagonalFibrePoint, diagProj]
      rw [this]
      exact hc.1
    · simp [diagonalFibrePoint, diagProj]
  refine (hT.image (fun c => c - ref)).subset ?_
  intro d hd
  refine ⟨ref + d, ⟨hd.1, hd.2⟩, by abel⟩

end Finite

/-! ## The datum at a site -/

section Datum

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)

/-- The visible groups of the encoder are the regrouped groups of the history. -/
theorem interfaceObservation_eq_groups :
    interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M) (fun _ => True) X =
      interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X := by
  unfold interfacePerturbedCompleteObservation interfaceHistoryGroups
  simp

/-- The planarity hypothesis at a site: every visible group meeting the site is planar there. -/
def InterfaceDatumPlanar (s : ℤ × ℤ) : Prop :=
  ∀ G ∈ (interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X).filter
      (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G s),
    PlanarAt (diagonalLattice n Θ₁ Θ₂)
      (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G) s

/-- At a planar site, the datum is the finite set of records of the groups meeting the site. -/
theorem interfaceDatum_eq_some (s : ℤ × ℤ) (h : InterfaceDatumPlanar U β M X s) :
    (interfaceJointEncode U β M X).1 s =
      some (((interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X).filter
        (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G s)).image
          (fun G => interfaceGroupDatum (interfaceWitnessEnlargement U β M) G s)) := by
  change interfaceSurfaceDatum (interfaceWitnessEnlargement U β M)
    (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M)
      (fun _ => True) X) s = _
  rw [interfaceObservation_eq_groups]
  unfold interfaceSurfaceDatum
  exact if_pos h

/-- The expanded patterns of the enlargement cover those of the atoms. -/
theorem interfaceWitnessEnlargement_cover' (B : Finset (InterfaceAtomOf M)) :
    mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ interfaceWitnessEnlargement U β M B :=
  interfaceWitnessEnlargement_cover U β M B

/-- **The first-stage recovery lemma**: at a site `s` where every visible group meeting `s` is
planar, a cube `c` over `s` is listed (as an offset from the reference cube over `s`) in the
first-stage changes of one of the records at `s` iff the history changes it at stage 1. -/
theorem interfaceDatum_firstStage_iff (s : ℤ × ℤ) (hs : InterfaceDatumPlanar U β M X s)
    (c : Cube) (hc : diagProj c = s) :
    (∃ g ∈ interfaceDecGroups (interfaceJointEncode U β M X).1 s,
        c - referenceCube (interfaceReferenceSurface M).1 s ∈ g.firstStageChanges) ↔
      X.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c := by
  subst hc
  unfold interfaceDecGroups
  rw [interfaceDatum_eq_some U β M X _ hs]
  simp only [Option.getD_some, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨g, ⟨G, ⟨hG, hmeet⟩, rfl⟩, hmem⟩
    unfold interfaceGroupDatum planarRelativeCubeFinset at hmem
    simp only at hmem
    split_ifs at hmem with hfin
    · have hmem' := hfin.mem_toFinset.mp hmem
      have hcG : c ∈ interfaceGroupFirstStageSet G := by
        have := hmem'.1
        simpa using this
      obtain ⟨a, ha, hac⟩ := hcG
      exact (interfaceHistory_intermediate_ne_iff X c).2
        ⟨a, interfaceHistoryGroups_atoms_subset _ X G hG ha, hac⟩
    · simp at hmem
  · intro h
    obtain ⟨a, ha, hac⟩ := (interfaceHistory_intermediate_ne_iff X c).1 h
    obtain ⟨g, hg, hag⟩ := interfaceHistoryAtoms_mem_group
      (interfaceWitnessEnlargement U β M) X a ha
    have hfoot : ∀ u ∈ cubeProjectionTriangles c, quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
        interfaceGroupTriangles (interfaceWitnessEnlargement U β M) g := fun u hu =>
      Finset.mem_coe.mpr
        (interfaceGroup_changedCube_footprint_stage (interfaceWitnessEnlargement_cover' U β M) hag
          c (Or.inl hac) u hu)
    have hmeet : InterfaceGroupMeets (interfaceWitnessEnlargement U β M) g (diagProj c) :=
      blackVertex_diagProj_mem_planarPreimage _ c hfoot
    refine ⟨interfaceGroupDatum (interfaceWitnessEnlargement U β M) g (diagProj c),
      ⟨g, ⟨hg, hmeet⟩, rfl⟩, ?_⟩
    have hplan := hs g (Finset.mem_filter.mpr ⟨hg, hmeet⟩)
    have hfinite : (planarRelativeCubes (diagonalLattice n Θ₁ Θ₂)
        (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) g)
        (interfaceGroupFirstStageSet g) (diagProj c)
        (referenceCube (interfaceReferenceSurface M).1 (diagProj c))).Finite := by
      refine planarRelativeCubes_finite _ _ _ _ hplan (fun s' => ?_)
      have : {k : ℤ | interfaceGroupFirstStageSet g (diagonalFibrePoint s' k)} =
          ⋃ a ∈ interfaceGroupAtoms g, {k : ℤ | a.history.lower.intermediate (diagonalFibrePoint s' k) ≠
            (interfaceReferenceSurface M).1 (diagonalFibrePoint s' k)} := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
        exact Iff.rfl
      rw [this]
      refine Set.Finite.biUnion (Finset.finite_toSet _) (fun a _ => ?_)
      obtain ⟨M₁, h₁⟩ := a.history.lower.intermediatePeriodic
      obtain ⟨M₂, h₂⟩ := (interfaceReferenceSurface M).2
      exact tilted_fibre_diff_finite h₁ h₂ s'
    unfold interfaceGroupDatum planarRelativeCubeFinset
    simp only
    rw [dif_pos hfinite, Set.Finite.mem_toFinset]
    have e : referenceCube (interfaceReferenceSurface M).1 (diagProj c) +
        (c - referenceCube (interfaceReferenceSurface M).1 (diagProj c)) = c := by abel
    refine ⟨?_, ?_⟩
    · rw [e]
      exact ⟨a, hag, hac⟩
    · rw [e]
      exact cubeOver_planarComponent_of_footprint _ c hfoot

/-- **The second-stage recovery lemma**: at a site `s` where every visible group meeting `s` is
planar, a cube `c` over `s` is listed in the second-stage changes of one of the records at `s` iff
the history changes it at stage 2. -/
theorem interfaceDatum_secondStage_iff (s : ℤ × ℤ) (hs : InterfaceDatumPlanar U β M X s)
    (c : Cube) (hc : diagProj c = s) :
    (∃ g ∈ interfaceDecGroups (interfaceJointEncode U β M X).1 s,
        c - referenceCube (interfaceReferenceSurface M).1 s ∈ g.secondStageChanges) ↔
      X.lower.finalSurface c ≠ X.lower.intermediate c := by
  subst hc
  unfold interfaceDecGroups
  rw [interfaceDatum_eq_some U β M X _ hs]
  simp only [Option.getD_some, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨g, ⟨G, ⟨hG, hmeet⟩, rfl⟩, hmem⟩
    unfold interfaceGroupDatum planarRelativeCubeFinset at hmem
    simp only at hmem
    split_ifs at hmem with hfin
    · have hmem' := hfin.mem_toFinset.mp hmem
      have hcG : c ∈ interfaceGroupSecondStageSet G := by
        have := hmem'.1
        simpa using this
      obtain ⟨a, ha, hac⟩ := hcG
      exact (interfaceHistory_final_ne_iff X c).2
        ⟨a, interfaceHistoryGroups_atoms_subset _ X G hG ha, hac⟩
    · simp at hmem
  · intro h
    obtain ⟨a, ha, hac⟩ := (interfaceHistory_final_ne_iff X c).1 h
    obtain ⟨g, hg, hag⟩ := interfaceHistoryAtoms_mem_group
      (interfaceWitnessEnlargement U β M) X a ha
    have hchg : a.history.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c ∨
        a.history.lower.finalSurface c ≠ (interfaceReferenceSurface M).1 c ∨
        a.history.interface c ≠ (interfaceReferenceSurface M).1 c := by
      by_contra hno
      push Not at hno
      exact hac (hno.2.1.trans hno.1.symm)
    have hfoot : ∀ u ∈ cubeProjectionTriangles c, quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
        interfaceGroupTriangles (interfaceWitnessEnlargement U β M) g := fun u hu =>
      Finset.mem_coe.mpr
        (interfaceGroup_changedCube_footprint_stage (interfaceWitnessEnlargement_cover' U β M) hag
          c hchg u hu)
    have hmeet : InterfaceGroupMeets (interfaceWitnessEnlargement U β M) g (diagProj c) :=
      blackVertex_diagProj_mem_planarPreimage _ c hfoot
    refine ⟨interfaceGroupDatum (interfaceWitnessEnlargement U β M) g (diagProj c),
      ⟨g, ⟨hg, hmeet⟩, rfl⟩, ?_⟩
    have hplan := hs g (Finset.mem_filter.mpr ⟨hg, hmeet⟩)
    have hfinite : (planarRelativeCubes (diagonalLattice n Θ₁ Θ₂)
        (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) g)
        (interfaceGroupSecondStageSet g) (diagProj c)
        (referenceCube (interfaceReferenceSurface M).1 (diagProj c))).Finite := by
      refine planarRelativeCubes_finite _ _ _ _ hplan (fun s' => ?_)
      have : {k : ℤ | interfaceGroupSecondStageSet g (diagonalFibrePoint s' k)} =
          ⋃ a ∈ interfaceGroupAtoms g, {k : ℤ | a.history.lower.finalSurface (diagonalFibrePoint s' k) ≠
            a.history.lower.intermediate (diagonalFibrePoint s' k)} := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
        exact Iff.rfl
      rw [this]
      refine Set.Finite.biUnion (Finset.finite_toSet _) (fun a _ => ?_)
      obtain ⟨M₁, h₁⟩ := a.history.lower.finalPeriodic
      obtain ⟨M₂, h₂⟩ := a.history.lower.intermediatePeriodic
      exact tilted_fibre_diff_finite h₁ h₂ s'
    unfold interfaceGroupDatum planarRelativeCubeFinset
    simp only
    rw [dif_pos hfinite, Set.Finite.mem_toFinset]
    have e : referenceCube (interfaceReferenceSurface M).1 (diagProj c) +
        (c - referenceCube (interfaceReferenceSurface M).1 (diagProj c)) = c := by abel
    refine ⟨?_, ?_⟩
    · rw [e]
      exact ⟨a, hag, hac⟩
    · rw [e]
      exact cubeOver_planarComponent_of_footprint _ c hfoot

end Datum

/-! ## Statement

Source: §6.2.6 [`sec:height-decoding`], recovering the heights (one component at the horizontal reference face `p_z`
records all changes to column `z` in the first two inverse moves, by Lemma 3.18 [`lem:sos-column-component`]), as used in
the proof of Theorem 6.3 [`thm:interface-gff-complete`].  Lean: `interfaceDatum_firstStage_iff` and
`interfaceDatum_secondStage_iff`.  Quantifiers: all of the perturbation `U`, `beta`, `n Theta_1 Theta_2`,
the tiling `M`, the complete history `X` over its reference, a diagonal site `s`, a cube `c` with
`diagProj c = s`.  Premise: `InterfaceDatumPlanar U beta M X s` (every visible group meeting `s` is planar
at `s`, i.e. the surface datum at `s` is not the exceptional value `none`; a cylinder event, discharged
in the limit by `InterfaceJointGroupsFinitePlanar`).  Conclusion: `c` minus the reference cube over `s`
is listed in the first-stage (resp. second-stage) changes of a record at `s` iff
`X.lower.intermediate c ≠ phi c` (resp. `X.lower.finalSurface c ≠ X.lower.intermediate c`).  Constants: none. -/

end

end TiltedIsing.Impl.Transfer

end
