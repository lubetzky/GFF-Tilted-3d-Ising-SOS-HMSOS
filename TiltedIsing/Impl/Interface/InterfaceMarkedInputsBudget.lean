-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsAssembly

/-! # The enhanced a priori budget input from the rooted shifted activity bound

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (`eq:interface-perturbed-marked-two-copy-budget`): the
enhanced sum over the admissible collections of groups and attached marks on a prescribed union `V`
is at most `exp(o(1)|V|)`. The source obtains it from the `thin` envelope `e^{-A_β|P|}`, the `fat`
envelope `e^{o(1)|P|}` with rooted entropy `o(1)` (the rooted bound of the shifted complete group
activity, `prop:interface-mixed-envelopes`), the per-group change count and the mark budget. The
mark budget and the product expansion are the `interfacePerturbedMarkedFamilyBudget_of_rootBound`; the rooted activity bound is the single
remaining RG-side input, stated here exactly (`InterfaceRootedGroupActivityBound`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface.QuotientBudget
open scoped Classical symmDiff ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

universe u v

/-- The marked family budget of `interfacePerturbedMarkedFamilyBudget_of_rootBound`, with the constants
`C, c, β₀` chosen before the (arbitrary) group and tile types: the constants of the proof
depend only on `U` (they come from `interfacePerturbedTwoCopyMarkSum_le_of_enhancement`); the
statement quantifies the types first, which would let the constants depend on the torus. The
proof is that of the theorem (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), verbatim. -/
theorem interfaceMarkedFamilyBudget_of_rootBound_uniform {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
    ∀ {Group : Type u} {Tile : Type v} (w : Option U.family.Sector)
      (pattern : Group → Finset Tile) (change : Group → Finset (U.family.Plaquette w))
      (energy : Group → ℝ) (thin : Group → Prop)
      (L₁ L₂ : Finset Group) (J₁ J₂ : Finset (U.family.Label w))
      (V : Finset Tile) (ε a C₁ ζ η : ℝ), a * C₁ ≤ β / 8 → 0 ≤ ζ →
    (∀ g ∈ L₁ ∪ L₂, (pattern g).Nonempty) →
    (∀ g ∈ L₁ ∪ L₂, ((change g).card : ℝ) ≤ 2 * (pattern g).card + energy g) →
    let γ := 2 * C * Real.exp (-c * β)
    let orig := interfacePerturbedEnhancedGroupActivity pattern energy thin (β - ε) (2 * ε) a
    let shifted := interfacePerturbedEnhancedGroupActivity pattern energy thin
      (β - ε - γ) (2 * ε + 2 * γ) a
    (∀ x, (∑ g ∈ (L₁ ∪ L₂).filter (fun g => x ∈ pattern g),
      shifted g * Real.exp (-ζ * (pattern g).card)) ≤ η) →
    let attached (D : Finset (U.family.Plaquette w)) (J : Finset (U.family.Label w)) :=
      (J.filter fun x => ∃ p ∈ D, p ∈ U.family.carrier w x).powerset
    let factor (x : U.family.Label w) := interfacePositiveMarkWeight U.family β w x *
      Real.exp (a * C₁ * (U.family.mass w x : ℝ))
    (∑ S₁ ∈ interfacePerturbedContainedFamilies pattern L₁ V,
      ∑ S₂ ∈ interfacePerturbedContainedFamilies pattern L₂ V,
        let D := S₁.biUnion change ∪ S₂.biUnion change
        ((∏ g ∈ S₁, orig g) * (∏ g ∈ S₂, orig g)) *
          (∑ M₁ ∈ attached D J₁, ∑ M₂ ∈ attached D J₂,
            (∏ x ∈ M₁, factor x) * (∏ x ∈ M₂, factor x))) ≤
      Real.exp ((2 * ζ + 2 * η) * V.card) := by
  classical
  obtain ⟨C, c, β₀, hC, hc, hmark⟩ := interfacePerturbedTwoCopyMarkSum_le_of_enhancement U
  refine ⟨C, c, β₀, hC, hc, ?_⟩
  intro β hβ Group Tile w pattern change energy thin L₁ L₂ J₁ J₂ V ε a C₁ ζ η ha hζ
    hpattern hchange γ orig shifted hroot attached factor
  refine le_trans ?_ (interfacePerturbedTwoCopyGroupSum_le_of_rootBound pattern L₁ L₂ V
    shifted ζ η hζ (fun _ => Real.exp_nonneg _) hpattern hroot)
  apply Finset.sum_le_sum
  intro S₁ hS₁
  apply Finset.sum_le_sum
  intro S₂ hS₂
  let D := S₁.biUnion change ∪ S₂.biUnion change
  have hcopy (L S : Finset Group) (hS : S ∈ interfacePerturbedContainedFamilies pattern L V)
      (hsub : L ⊆ L₁ ∪ L₂) :
      (((S.biUnion change).card : ℕ) : ℝ) ≤ ∑ g ∈ S, (2 * ((pattern g).card : ℝ) + energy g) := by
    have hSL := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hcards : ((S.biUnion change).card : ℝ) ≤ ∑ g ∈ S, ((change g).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := change))
    exact hcards.trans (Finset.sum_le_sum fun g hg => hchange g (hsub (hSL hg)))
  have hD : (D.card : ℝ) ≤
      (∑ g ∈ S₁, (2 * ((pattern g).card : ℝ) + energy g)) +
      (∑ g ∈ S₂, (2 * ((pattern g).card : ℝ) + energy g)) := by
    have hcard : (D.card : ℝ) ≤ ((S₁.biUnion change).card : ℝ) + (S₂.biUnion change).card := by
      exact_mod_cast (Finset.card_union_le (S₁.biUnion change) (S₂.biUnion change))
    exact hcard.trans (add_le_add
      (hcopy L₁ S₁ hS₁ fun _ => Finset.mem_union_left _)
      (hcopy L₂ S₂ hS₂ fun _ => Finset.mem_union_right _))
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hb := hmark β hβ (a * C₁) ha w D J₁ J₂
  refine (mul_le_mul_of_nonneg_left hb ?_).trans
    (interfacePerturbedAbsorbAttachedMarks pattern energy thin S₁ S₂ β ε a γ hγ D.card hD)
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)

/-- Membership in a union with the classical decidability instance (generic type, so that the
instance agrees with the one of `interfaceMarkedFamilyBudget_of_rootBound_uniform`). -/
theorem interfaceMem_of_mem_union_of_subset {α : Type*} {L₁ L₂ : Finset α} (hL : L₂ ⊆ L₁) {g : α}
    (hg : g ∈ L₁ ∪ L₂) : g ∈ L₁ :=
  (Finset.mem_union.mp hg).elim id fun h' => hL h'

/-- **The rooted shifted activity bound** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], `prop:interface-mixed-envelopes`
as consumed by `lem:connecting-union-budget` through `hroot` of
`interfacePerturbedMarkedFamilyBudget_of_rootBound`): for every finite list `L` of genuine groups and
every triangle `t`, the sum over the groups of `L` whose footprint contains `t` of the shifted
enhanced activity (`interfacePerturbedEnhancedGroupActivity` with the original geometry kept fixed,
energy coefficient `β - ε - γ`, pattern coefficient `2ε + 2γ`, `thin` enhancement `a`) weighted by
`exp(-ζ |footprint|)` is at most the rooted entropy `η`. Here `ε = ‖U‖ e^{-c‖U‖ β}` and `γ` is the
shift of the absorption of the last energy factor (eq. (6.37) [`eq:interface-perturbed-marked-two-copy-budget`]). -/
def InterfaceRootedGroupActivityBound {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (thin : Finset (Finset (InterfaceAtomOf M)) → Prop) (β a γ ζ η : ℝ) : Prop :=
  ∀ L : Finset (Finset (Finset (InterfaceAtomOf M))), (∀ g ∈ L, interfaceGenuineGroup enl g) →
    ∀ t : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      (∑ g ∈ L.filter (fun g => t ∈ interfaceFaceFootprint (mixedFamilyPattern enl g)),
        interfacePerturbedEnhancedGroupActivity
          (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g)) interfacePerturbedGroupEnergy
          thin (β - U.normC * Real.exp (-U.normc * β) - γ)
          (2 * (U.normC * Real.exp (-U.normc * β)) + 2 * γ) a g *
          Real.exp (-ζ * ((interfaceFaceFootprint (mixedFamilyPattern enl g)).card : ℝ))) ≤ η

/-- **Field `budget`, from the rooted bound.** There are constants `C, c, β₀ > 0` depending only on
`U` such that, for `β ≥ β₀`, the budget input of the connecting-union estimate holds with
`b(β) = 2ζ + 2η` as soon as the rooted shifted activity bound holds with shift
`γ = 2 C e^{-cβ}`, enhancement `a = kβ^{2/5}/4`, `a C₁ ≤ β/8` and `ζ ≥ 0`. The group-side
hypotheses (nonempty footprints, the change count) are proved here. PROVEN UNDER FURTHER
ASSUMPTIONS (the enlargement properties `hE`; `InterfaceRootedGroupActivityBound`). -/
theorem interfaceMarkedBudgetInput_of_rootBound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
        (hE : InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
          (hφ := sosPhysicalImageReference_monotone M) enl)
        (thin : Finset (Finset (InterfaceAtomOf M)) → Prop) (k : ℝ) (b : ℝ → ℝ)
        (C₁ ζ η : ℝ),
      k * β ^ (2 / 5 : ℝ) / 4 * C₁ ≤ β / 8 → 0 ≤ ζ → b β = 2 * ζ + 2 * η →
      InterfaceRootedGroupActivityBound U M enl thin β (k * β ^ (2 / 5 : ℝ) / 4)
        (2 * C * Real.exp (-c * β)) ζ η →
      InterfaceMarkedBudgetInput U hn M enl thin k b C₁ β := by
  obtain ⟨C, c, β₀, hC, hc, h⟩ := interfaceMarkedFamilyBudget_of_rootBound_uniform.{0, 0} U
  refine ⟨C, c, β₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ hn M enl hE thin k b C₁ ζ η ha hζ hb hroot
  intro L₁ L₂ J₁ J₂ hgen hL hJ V hV
  have hpat : ∀ g ∈ L₁, (interfaceFaceFootprint (mixedFamilyPattern enl g)).Nonempty := by
    intro g hg
    obtain ⟨X, hX⟩ := hgen g hg
    have hc := interfaceGroup_footprint_connected hE _ hX
    obtain ⟨⟨t, ht⟩⟩ := hc.nonempty
    exact ⟨t, Finset.mem_coe.mp ht⟩
  have hchg : ∀ g ∈ L₁, ((interfaceGroupContactChange' U hn M.1 M.2 g).card : ℝ) ≤
      2 * ((interfaceFaceFootprint (mixedFamilyPattern enl g)).card : ℝ) +
        interfacePerturbedGroupEnergy g := by
    intro g hg
    obtain ⟨X, hX⟩ := hgen g hg
    exact interfaceGroupContactChange'_card_le U hn M.1 M.2 hE X hX
  have key := h β hβ (interfacePhysicalContactWorld U hn M.1)
    (fun g => interfaceFaceFootprint (mixedFamilyPattern enl g))
    (interfaceGroupContactChange' U hn M.1 M.2) interfacePerturbedGroupEnergy thin L₁ L₂ J₁ J₂ V
    (U.normC * Real.exp (-U.normc * β)) (k * β ^ (2 / 5 : ℝ) / 4) C₁ ζ η ha hζ
    (fun g hg => hpat g (interfaceMem_of_mem_union_of_subset hL hg))
    (fun g hg => hchg g (interfaceMem_of_mem_union_of_subset hL hg))
    (fun t => by
      refine le_trans (le_of_eq ?_) (hroot L₁ hgen t)
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext g
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h' | h', ht⟩
        · exact ⟨h', ht⟩
        · exact ⟨hL h', ht⟩
      · rintro ⟨h', ht⟩
        exact ⟨Or.inl h', ht⟩)
  unfold interfaceMarkedFamilySum
  rw [hb]
  exact key

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfaceRootedGroupActivityBound`, `interfaceMarkedBudgetInput_of_rootBound`

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (enhanced a priori bound `eq:interface-perturbed-marked-two-copy-budget`):
"The remaining energy coefficient is `β - Cε_β`, with the geometric labels fixed. Reserving half the energy as in
`prop:history-group-tails` still gives the `thin` bound `e^{-A_β|P|}` with `A_β = cβ^{2/5}`. For `fat`
groups the auxiliary sum `eq:interface-perturbed-auxiliary-budget` gives `e^{o_β(1)|P|}` and the same rooted
entropy bound applies.".
`InterfaceRootedGroupActivityBound U M enl thin β a γ ζ η`: for every finite list `L` of genuine groups
and every triangle `t`, `Σ_{g ∈ L, t ∈ footprint g} shifted g · e^{-ζ|footprint g|} ≤ η`, where `shifted`
is the enhanced group activity with energy coefficient `β - ε - γ`, pattern coefficient `2ε + 2γ`, thin
enhancement `a` (geometry fixed at the original `β`), `ε = normC e^{-normc β}`. This is exactly the
`hroot` hypothesis of the `interfacePerturbedMarkedFamilyBudget_of_rootBound`, for the concrete
groups. It is NOT proved: it is the RG-side output (thin envelope + fat rooted entropy,
`prop:interface-mixed-envelopes`, the row/dot cover).
`interfaceMarkedBudgetInput_of_rootBound`: constants `C, c, β₀ > 0` depending only on `U`; then
`β ≥ β₀`, every torus and tiling, enlargement with `InterfaceEnlargementProps`, `thin`, `k`, `b`,
`C₁, ζ, η` with `k β^{2/5}/4 · C₁ ≤ β/8` (so `a C₁ ≤ β/8`), `0 ≤ ζ`, `b β = 2ζ + 2η`, and the rooted bound
with `γ = 2 C e^{-cβ}`, `a = kβ^{2/5}/4`: conclusion `InterfaceMarkedBudgetInput` (the budget field).
Nonempty footprints and the change count `|change g| ≤ 2|footprint| + E` are proved (not premises).
`interfaceMarkedFamilyBudget_of_rootBound_uniform` is the `interfacePerturbedMarkedFamilyBudget_of_rootBound` with the existential constants hoisted before the
types `Group`, `Tile` (the statement lets the constants depend on the types).
-/
