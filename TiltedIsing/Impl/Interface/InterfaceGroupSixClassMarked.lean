-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarkedCore
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassGroup
public import TiltedIsing.Impl.Interface.InterfaceConcreteAnalyticInputs
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsMarks

/-! # The witness alternative of the connecting-union estimate at the concrete objects

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  This file proves `InterfaceWitnessAlternativeStatement`
(`InterfaceConcreteAnalyticInputs`) at the source's concrete witness family `interfaceSixClassFamily`
(`𝒲_n^U`, §4 [`sec:model-grassmann`]) and the concrete enlargement `interfaceWitnessEnlargementFn` (§4 [`sec:model-grassmann`]): the
`thin` label is `interfaceThinGroup β` and the bad event is `ℬ_x^U(⌈c_w R r⌉)` of `𝒲_n^U` on the edges of the
tiling `M`.  The proof is the source's own: the tiles outside the `fat` group patterns are at most the
cost `Q`; a `fat` group exists; the six-class verification of `prop:sos-conditional-locality` makes the
union of the tiles meeting the marked union a member of `𝒲_n^U` of size `m ≥ cR diam U ≥ cRr`.

The geometry of a `fat` group (a regrouped component of a compatible family of base components, hence the
union of the fat group patterns of the two copies) is `interfaceFatGroup_presentation`; the abstract
union step, with the remainder and the marks in the remainder, is `interfaceMarkedUnion_core`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open TiltedIsing.Impl.Interface.QuotientBudget
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- **The six-class presentation of a genuine fat group** (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the geometric
statement `interfaceFatGroup_presentation` for a genuine group, i.e. a regrouped group of a complete
history, whose base components are compatible (`interfaceBudgetDecomposeGroups_projectedDisjoint`). -/
theorem interfaceGenuine_presentation {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ g : Finset (Finset (InterfaceAtomOf M)),
        interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g →
      ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M) g →
      interfaceHistoryBudget β ≤ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)).card ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)
          (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)),
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
            (historyThinThreshold β + interfaceCoverC * historyLength β / interfaceHistoryBudget β)
            (interfaceCoverC * historyRadius β ^ 2 / historyLength β)
            (faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
              (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)).card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ (faceSetTiles (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)
            (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) := by
  obtain ⟨β₀, h⟩ := interfaceFatGroup_presentation U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ M hs hs2 g hgen hfat => ?_⟩
  obtain ⟨X, hX⟩ := hgen
  have hS : InterfaceAtomsCompatible
      (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
        (interfaceReferenceSurface M)) X (interfacePositiveBudget_historyFootprintsInReference X)).1 :=
    fun a ha b hb hne => (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂
        (interfaceReferenceSurface M)) X (interfacePositiveBudget_historyFootprintsInReference X)).2.2
      a ha b hb hne
  exact h β hβ M hs hs2 _ hS g hX hfat

/-- **The witness alternative of the connecting-union estimate at the concrete objects, with a real
radius** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  There is `β₀ ≥ 1` such that for every `β ≥ β₀` there is `N` with: for every
torus with `n ≥ N`, every physical tiling `M`, every observation set `A` and every real radius `r`, the
`InterfaceMarkedWitnessInput` holds for the concrete enlargement `interfaceWitnessEnlargement U β M`, the
mark footprints, the `thin` label `interfacePerturbedGeometricGroupIsThin β (2 B)`, ball radius `r`,
footprint constant `C₁ = 6 C₀` and the bad event `ℬ_x^U(⌈R_β r/1024000⌉)` of `𝒲_n^U` on the edges of `M`. -/
theorem interfaceMarkedWitnessInput_concrete {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
      N ≤ (n : ℕ) → ∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ),
      InterfaceMarkedWitnessInput U hn M (interfaceWitnessEnlargement U β M)
        (interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M))
        (interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M)) A r
        (fun x => interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂ x
          ⌈1 / 1024000 * historyRadius β * r⌉₊
          (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M)))
        (6 * (C₀ : ℝ)) β := by
  classical
  obtain ⟨β₁, hpres⟩ := interfaceGenuine_presentation U
  obtain ⟨β₂, hbad⟩ := Filter.eventually_atTop.mp (interfaceTileUnion_badEvent U)
  obtain ⟨hC, hc, -⟩ := interfaceCover_spec
  refine ⟨max (max β₁ β₂) 1, le_max_right _ _, fun β hβ => ?_⟩
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβ3 : 1 ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨N₁, hN₁⟩ := hbad β hβ2
  refine ⟨max (max N₁ 7) ⌈3 * historyRadius β / interfaceCoverc⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn3 hN M A r
  have hnN₁ : N₁ ≤ (n : ℕ) := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hn7 : (7 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hnR : 3 * historyRadius β / interfaceCoverc ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hsys3 := flatTorusSystole_ge_third n Θ₁ Θ₂
  have hsys1 : historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ := by
    have h1 : 3 * historyRadius β ≤ interfaceCoverc * (n : ℝ) :=
      (div_le_iff₀ hc).mp hnR |>.trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_left hsys3 hc.le]
  have hsys2 : 2 < flatTorusSystole n Θ₁ Θ₂ := by linarith
  intro L₁ L₂ J₁ J₂ hgen hL hJ x hxA ξ hξ hxU hQ hdiam hcost
  obtain ⟨⟨G₁, M₁⟩, ⟨G₂, M₂⟩⟩ := ξ
  obtain ⟨hG₁L, hG₂L, -, -, hpw₁, hpw₂, -⟩ := hξ
  obtain ⟨hψ, Mh, hMh⟩ := interface_reference_matching M
  have hE := interfaceWitnessEnlargement_props U β M
  have hφm := sosPhysicalImageReference_monotone M
  have href : ∀ g : Finset (Finset (InterfaceAtomOf M)),
      (↑(mixedFamilyPattern (interfaceWitnessEnlargement U β M) g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
    fun g q hq => interfaceGroupPattern_mem_reference hE g (Finset.mem_coe.mp hq)
  have hgenG : ∀ g, g ∈ G₁ ∨ g ∈ G₂ →
      interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g := by
    intro g hg
    rcases hg with h | h
    · exact hgen g (hG₁L h)
    · exact hgen g (hL (hG₂L h))
  exact interfaceMarkedUnion_core U hβ3 hψ Mh hMh
    (fun g => faceSetTiles (interfaceReferenceSurface M) hφm
      (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g))
    (interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
      (interfaceWitnessEnlargement U β M))
    (fun g => interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g))
    (interfaceMarkFootprint U hn3 M.1 M.2 (interfaceReferenceSurface M))
    (fun y => U.family.mass (interfacePhysicalContactWorld U hn3 M.1) y) (6 * (C₀ : ℝ))
    (fun g => faceSetTiles_subset_tiling _)
    (fun g => (periodicPatternSupport_faceSetTiles (href g)).symm)
    (fun y => by
      have := interfaceMarkFootprint_card_le U hn3 M.1 M.2 (interfaceReferenceSurface M) hφm y
      exact_mod_cast this)
    (by positivity)
    G₁ G₂ M₁ M₂
    (fun g hg => hpres β hβ1 M hsys1 hsys2 g (hgenG g (Finset.mem_union.mp hg)))
    (fun g hg g' hg' hne => faceSetTiles_disjoint (hpw₁ hg hg' hne))
    (fun g hg g' hg' hne => faceSetTiles_disjoint (hpw₂ hg hg' hne))
    (interfaceMarkedUnion U (interfacePhysicalContactWorld U hn3 M.1)
      (fun g => interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g))
      (interfaceMarkFootprint U hn3 M.1 M.2 (interfaceReferenceSurface M)) ((G₁, M₁), (G₂, M₂)))
    (by unfold interfaceMarkedUnion; convert rfl) x _ (fun t ht => by
      obtain ⟨b, hb, rfl⟩ := ht
      exact ⟨b, hb, (periodicTileEdge_project n Θ₁ Θ₂ b (hψ.1 b hb)).symm⟩) r hxU hQ.2 hdiam hcost
    (hN₁ n Θ₁ Θ₂ hnN₁)

/-- The concrete enlargement `interfaceWitnessEnlargementFn` has the three unconditional properties
(`InterfaceEnlargementPropsAll`) used by the connecting-union estimate. -/
theorem interfaceWitnessEnlargementFn_propsAll :
    InterfaceEnlargementPropsAll interfaceWitnessEnlargementFn :=
  fun {_} U β {_ _ _} M => interfaceWitnessEnlargement_props U β M

/-- **`InterfaceWitnessAlternativeStatement` at the concrete objects** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the witness
alternative of the connecting-union estimate for the source's family `𝒲_n^U` (`interfaceSixClassFamily`)
and the source's enlargement (`interfaceWitnessEnlargementFn`), with `C₁ = 6 C₀`, `c_w = 1/1024000`,
`c_* = 1`.  The compact slope range is not used (the geometry is uniform in the torus). -/
theorem interfaceWitnessAlternativeStatement_concrete :
    InterfaceWitnessAlternativeStatement (fun {_} U β n Θ₁ Θ₂ => interfaceSixClassFamily U β n Θ₁ Θ₂)
      interfaceWitnessEnlargementFn := by
  intro C₀ U K hK
  obtain ⟨β₀, hβ₀, h⟩ := interfaceMarkedWitnessInput_concrete U
  refine ⟨6 * (C₀ : ℝ), 1 / 1024000, 1, β₀, by norm_num, by norm_num, by linarith, ?_⟩
  intro β hβ
  obtain ⟨N, hN⟩ := h β hβ
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hKs hn3 M r hr A
  exact hN hn3 hn M A (r : ℝ)

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceWitnessAlternativeStatement_concrete`, `interfaceMarkedWitnessInput_concrete`

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("If `Q<β^{-1/10}m`, the three-class estimate following `eq:sos-two-copy-budget` with `k=C_1M` gives `B_x^U(cRr)`"), with `𝒲_n^U` of §4 [`sec:model-grassmann`] and the enlargement of §4 [`sec:model-grassmann`].
Lean: `InterfaceWitnessAlternativeStatement (fun {_} U β n Θ₁ Θ₂ => interfaceSixClassFamily U β n Θ₁ Θ₂)
interfaceWitnessEnlargementFn` (statement of `InterfaceConcreteAnalyticInputs`, unchanged): `∀ U K`,
`∃ C₁ c_w c_* β₀` (here `C₁ = 6C₀`, `c_w = 1/1024000`, `c_* = 1`, `β₀` absolute in `U`), `∀ β ≥ β₀`, `∃ n₀`,
`∀` tori with `n₀ ≤ n`, slopes in `K`, `3 ≤ n`, tilings `M`, radii `r ≤ c_* n`, `A`: `InterfaceMarkedWitnessInput`
for the concrete enlargement, mark footprints `interfaceMarkFootprint`, `thin := interfaceThinGroup β`, ball
radius `r`, bad event `ℬ_x^U(⌈c_w R_β r⌉)` of `𝒲_n^U` on the edges of `M`.  The slope range `K` is not used and
the radius constraint `r ≤ c_* n` is not used (the geometry is uniform in the torus; for `r` larger than the
diameter the hypotheses are vacuous).  `interfaceMarkedWitnessInput_concrete` has a real radius.  Premises: none
(all discharged: `interfaceFatGroup_presentation` for the fat groups, `interfaceBudgetDecomposeGroups_projectedDisjoint`
for compatibility, `interfaceMarkFootprint_card_le` for the marks, `interfaceSixClassFamily_referenceEvent` for the
diameter step).
-/
