-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasComponents
import TiltedIsing.Impl.RG.CanonicalMatchingSupport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternNonempty

/-! # Overlap grouping of the actual auxiliary row enlargements -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "G" => auxiliaryNormalizedGasData U s 0
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Contact" => U.family.Plaquette (some s)

/-- Every tile of the actual auxiliary matching has a contact reference
face carrying its tile code. -/
theorem auxiliaryContactReferenceTile_surjOn
    (t : PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂)
    (ht : t ∈ canonicalMatchingTiles (S₀).matching) :
    ∃ q : ↥Ref, auxiliaryContactReferenceTile U s q = t := by
  obtain ⟨hb, hor⟩ := canonicalMatchingTiles_spec (S₀).matching t ht
  let z := t.1.1
  let q := (auxiliaryContactReferenceEquiv U s).symm (auxiliaryReferenceFaceOrbitEquiv S₀ z)
  have hq : (auxiliaryContactReferenceTile U s q).1 = t.1 := by
    change (((auxiliaryReferenceFaceOrbitEquiv S₀).symm (auxiliaryContactReferenceEquiv U s q)), true) = t.1
    rw [show auxiliaryContactReferenceEquiv U s q = auxiliaryReferenceFaceOrbitEquiv S₀ z from
      Equiv.apply_symm_apply _ _, Equiv.symm_apply_apply]
    exact Prod.ext rfl hb.symm
  refine ⟨q, Prod.ext hq ?_⟩
  exact (canonicalMatchingTiles_spec (S₀).matching _ (auxiliaryContactReferenceTile_mem U s q)).2.trans
    ((congrArg (S₀).matching.orientation hq).trans hor.symm)

private theorem auxiliaryGas_contactWindow_of_tiles
    (g : (G).Config) (W : Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂))
    (hraw : auxiliaryGasPatternTiles U s 0 g ⊆ W) (hW : W ⊆ canonicalMatchingTiles (S₀).matching) :
    ∃ V : Finset Contact, (G).pattern g ⊆ V ∧ V ⊆ Ref ∧
      (V.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) = W := by
  let code := auxiliaryContactReferenceTile U s
  let Q := (Ref).attach.filter (fun q => code q ∈ W)
  let val : ↥Ref ↪ Contact := Function.Embedding.subtype (· ∈ Ref)
  let V := Q.map val
  have hsub (q : ↥Ref) : q ∈ Q ↔ code q ∈ W := by simp [Q]
  have hV : V.subtype (· ∈ Ref) = Q := by
    ext q
    rw [Finset.mem_subtype, Finset.mem_map]
    exact ⟨fun ⟨r, hr, he⟩ => (Subtype.ext he : r = q) ▸ hr,
      fun h => ⟨q, h, rfl⟩⟩
  refine ⟨V, ?_, ?_, ?_⟩
  · intro q hq
    let q' : ↥Ref := ⟨q, auxiliaryNormalizedGas_pattern_subset U s 0 g hq⟩
    exact Finset.mem_map_of_mem val
      ((hsub q').mpr (hraw (Finset.mem_map_of_mem code (Finset.mem_subtype.mpr hq))))
  · intro q hq
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hq
    exact r.property
  · rw [hV]
    ext t
    constructor
    · rintro ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ht
      exact (hsub q).mp hq
    · intro ht
      obtain ⟨q, rfl⟩ := auxiliaryContactReferenceTile_surjOn U s t (hW ht)
      exact Finset.mem_map_of_mem code ((hsub q).mpr ht)

/-- The source high-cost test keeps the raw auxiliary pattern. In the
low-cost branch the actual contact window reads exactly as the periodic
tube enlargement, with the doubled-budget remainder bound. Regrouping an
arbitrary finite family by these windows contains the raw support of each
resulting block (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_exists_enlargedGroupWindows
    (hS : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    ∃ Q : (G).Config → Finset Contact,
      (∀ g, (G).pattern g ⊆ Q g ∧ Q g ⊆ Ref ∧
        (((G).pattern g).card ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g →
          Q g = (G).pattern g) ∧
        (interfaceHistoryBudget β * auxiliaryGasCost U s g < ((G).pattern g).card →
          ∃ (ι : Type) (_ : Fintype ι) (J : ι → StraightRow),
            (∀ i, L ≤ (J i).length ∧ AuxiliaryGasOriginalIncidenceRow U s g (J i) ∧
              ((J i).tiles : Set _) ⊆
              surfacePlaquetteImage (auxiliaryReference S₀) ∧
              Set.InjOn (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) ((J i).tiles : Set _)) ∧
            (((Q g).subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) : Set _) =
              periodicStackEnlargement (S₀).n (S₀).Θ₁ (S₀).Θ₂
                (surfacePlaquetteImage (auxiliaryReference S₀))
                (auxiliaryGasPatternTiles U s 0 g) (fun i => .inr (J i)) L R ∧
            (0 < β →
              ((periodicRowRemainder (S₀).n (S₀).Θ₁ (S₀).Θ₂ (auxiliaryGasPatternTiles U s 0 g)
                (fun i => .inr (J i)) L).card : ℝ) ≤
                  max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) *
                    (((G).pattern g).card : ℝ) / interfaceHistoryBudget β) ∧
            ((G).Valid g → ∑ i : ι, (J i).length ≤ 75 * ((G).pattern g).card) ∧
            AuxiliaryGasCoversLongIncidences U s g L J)) ∧
      ∀ F : Finset (G).Config,
        let D := mixedComponents Q F
        IsOverlapPartition Q F D ∧ ∀ C ∈ D,
          (G).pattern (familyConfig C) ⊆ mixedFamilyPattern Q C ∧
          mixedFamilyPattern Q C ⊆ Ref := by
  choose ι hι J W hrows hexpand hraw hW hbudget hmass hall using
    fun g : (G).Config => auxiliaryGas_retainedEnlargement U s hS g L hL β R hR
  choose V hcontain hRef hcode using
    fun g : (G).Config => auxiliaryGas_contactWindow_of_tiles U s g (W g) (hraw g) (hW g)
  let Q (g : (G).Config) : Finset Contact :=
    if ((G).pattern g).card ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g then
      (G).pattern g else V g
  have hsub (g : (G).Config) : (G).pattern g ⊆ Q g := by
    unfold Q
    split_ifs
    · exact Finset.Subset.refl _
    · exact hcontain g
  have href (g : (G).Config) : Q g ⊆ Ref := by
    unfold Q
    split_ifs
    · exact auxiliaryNormalizedGas_pattern_subset U s 0 g
    · exact hRef g
  refine ⟨Q, fun g => ⟨hsub g, href g, fun h => ite_eq_left h, ?_⟩, ?_⟩
  · intro hlow
    have hQ : Q g = V g := ite_eq_right hlow.not_ge
    refine ⟨ι g, hι g, J g, hrows g, ?_, fun hβ => hbudget g hβ hlow, hmass g, hall g⟩
    rw [hQ, hcode]
    exact hexpand g
  · intro F D
    refine ⟨mixedComponents_isOverlapPartition Q F, ?_⟩
    intro C _
    constructor
    · intro q hq
      obtain ⟨x, hx, hqx⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨g, hg, hxg⟩ := exists_member_of_mem_support hx
      exact Finset.mem_biUnion.mpr ⟨g, hg, hsub g (Finset.mem_biUnion.mpr ⟨x, hxg, hqx⟩)⟩
    · intro q hq
      obtain ⟨g, _, hqg⟩ := Finset.mem_biUnion.mp hq
      exact href g hqg

/-- The exact signed auxiliary gas sum on an active matching factors
over the actual enlarged overlap blocks. This keeps the original
multiplicities and includes the empty valid family (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_tsum_eq_enlargedComponents_prod
    (hS : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (t : ℝ) :
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
    let H := auxiliaryNormalizedGasData U s t
    (∑' g : H.Config, H.weight g) =
      ∑' F : {F : Finset H.Config // ValidFamily H.ov F},
        ∏ C ∈ mixedComponents Q F.val, H.weight (familyConfig C) := by
  intro Q H
  rw [H.weight_tsum_eq]
  apply tsum_congr
  intro F
  let D := mixedComponents Q F.val
  have hD := mixedComponents_isOverlapPartition Q F.val
  have hdis : Set.PairwiseDisjoint (D : Set (Finset H.Config)) id := by
    intro A ha B hb hab
    apply Finset.disjoint_left.mpr
    intro g hg hgb
    exact (hD.2.2 ha hb hab g hg g hgb).1 rfl
  have sub (C : Finset H.Config) (hC : C ∈ D) : C ⊆ F.val := by
    intro g hg
    rw [← hD.1]
    exact Finset.mem_biUnion.mpr ⟨C, hC, hg⟩
  change (∏ g ∈ F.val, H.weight g) = ∏ C ∈ D, H.weight (familyConfig C)
  calc
    (∏ g ∈ F.val, H.weight g) = ∏ g ∈ D.biUnion id, H.weight g :=
      congrArg (fun S => ∏ g ∈ S, H.weight g) hD.1.symm
    _ = ∏ C ∈ D, ∏ g ∈ C, H.weight g := Finset.prod_biUnion (f := H.weight) hdis
    _ = ∏ C ∈ D, H.weight (familyConfig C) := by
      apply Finset.prod_congr rfl
      intro C hC
      have h : ValidFamily H.ov C :=
        ⟨fun g hg => F.2.1 g (sub C hC hg),
          fun a ha b hb hab => F.2.2 a (sub C hC ha) b (sub C hC hb) hab⟩
      exact (familyConfig_prod H.ov H.weight
        (fun _ _ hs => GasData.weight_add hs) H.weight_zero C h).symm

end
end TiltedIsing.Impl.RG
