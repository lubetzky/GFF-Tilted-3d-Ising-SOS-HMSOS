-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasHmark

/-! # The anchored mark bound `hmark`, summed over labels

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`].  Combining `interfaceMarkLabelSum_le` (the marks of one label)
with `interfaceAnchoredLabelSum_le` (the contact norm summed over anchors), the anchor sets
`Pw = {reference plaquettes of the faces of W}` (`|Pw| ≤ |W|`) and `D = ⋃_{B ∈ 𝒳} change(B)`
(`|D| ≤ 4|W| + ∑ E_B`), we obtain, for `t ≥ max(t_0, 4 C_0 log 3)`,

`∑_{marks with footprint in W, required components in 𝒳} |mark weight| ≤ δ_t (5|W| + ∑_{B ∈ 𝒳} E_B)`,
`δ_t = ‖U‖ e^{-c t}`,

i.e. the premise `hmark` of `GasData.absWeight_tsum_le` with `ρ = 5 δ_t |W|`, `e_B = δ_t E_B`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The excess of an expanded component is nonnegative (each base component has excess at least `2`). -/
theorem interfaceExpandedComponentExcess_nonneg (B : Finset (InterfaceAtomOf M)) :
    0 ≤ interfaceExpandedComponentExcess M B :=
  Finset.sum_nonneg fun a _ => (by linarith [interfaceProposedGroupEnergy_ge_two a])

/-- Pairwise expanded-disjoint components of a family with patterns in `Wf` have total pattern size at most
`|Wf|`. -/
theorem interfaceGasPatterns_card_sum_le (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (𝒳 : Finset (InterfaceGasComp M)) (h𝒳 : InterfaceGasCompatible M 𝒳)
    (hW : ∀ B ∈ 𝒳, interfaceExpandedComponentPattern M B.1 ⊆ Wf) :
    ∑ B ∈ 𝒳, (interfaceExpandedComponentPattern M B.1).card ≤ Wf.card := by
  classical
  rw [← Finset.card_biUnion (fun B hB B' hB' hne => h𝒳 B hB B' hB' hne)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hW)

/-- The number of contact planes changed by a good family: `|D| ≤ 4 |Wf| + ∑ E_B`. -/
theorem interfaceGasChange_card_bound (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (𝒳 : Finset (InterfaceGasComp M)) (h𝒳 : InterfaceGasCompatible M 𝒳)
    (hPattern : ∀ B ∈ 𝒳, interfaceExpandedComponentPattern M B.1 ⊆ Wf) :
    ((𝒳.biUnion (interfaceCompChange U hn M)).card : ℝ) ≤
      4 * (Wf.card : ℝ) + ∑ B ∈ 𝒳, interfaceExpandedComponentExcess M B.1 := by
  classical
  have hQ : (∑ B ∈ 𝒳, ((interfaceExpandedComponentPattern M B.1).card : ℝ)) ≤ (Wf.card : ℝ) := by
    have := interfaceGasPatterns_card_sum_le M Wf 𝒳 h𝒳 hPattern
    exact_mod_cast this
  have h1 : (𝒳.biUnion (interfaceCompChange U hn M)).card ≤
      ∑ B ∈ 𝒳, (interfaceCompChange U hn M B).card := Finset.card_biUnion_le
  have h1' : ((𝒳.biUnion (interfaceCompChange U hn M)).card : ℝ) ≤
      ∑ B ∈ 𝒳, ((interfaceCompChange U hn M B).card : ℝ) := by
    exact_mod_cast h1
  have h2 : ∑ B ∈ 𝒳, ((interfaceCompChange U hn M B).card : ℝ) ≤
      ∑ B ∈ 𝒳, (4 * ((interfaceExpandedComponentPattern M B.1).card : ℝ) +
        interfaceExpandedComponentExcess M B.1) :=
    Finset.sum_le_sum fun B _ => interfaceCompChange_card_le U hn M B
  have h3 : ∑ B ∈ 𝒳, (4 * ((interfaceExpandedComponentPattern M B.1).card : ℝ) +
        interfaceExpandedComponentExcess M B.1) =
      4 * ∑ B ∈ 𝒳, ((interfaceExpandedComponentPattern M B.1).card : ℝ) +
        ∑ B ∈ 𝒳, interfaceExpandedComponentExcess M B.1 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  linarith

/-- Assembly of the anchored sums over the two anchor sets. -/
theorem interfaceAnchoredAssembly_le (t : ℝ) (ht : U.threshold ≤ t)
    (P D : Finset (U.family.Plaquette (interfacePhysicalContactWorld U hn M.1))) :
    ∑' x : InterfaceContactLabelOf U hn M,
        ((if ∃ p ∈ P, p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x then
          ENNReal.ofReal |U.family.coefficient (interfacePhysicalContactWorld U hn M.1) x| *
            ENNReal.ofReal (Real.exp (-(3 * t * (interfaceContactLabelMass U hn M x : ℝ) / 4)))
          else 0) +
         (if ∃ p ∈ D, p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x then
          ENNReal.ofReal |U.family.coefficient (interfacePhysicalContactWorld U hn M.1) x| *
            ENNReal.ofReal (Real.exp (-(3 * t * (interfaceContactLabelMass U hn M x : ℝ) / 4)))
          else 0)) ≤
      ENNReal.ofReal (((P.card : ℝ) + (D.card : ℝ)) * (U.normC * Real.exp (-U.normc * t))) := by
  have hδ0 : 0 ≤ U.normC * Real.exp (-U.normc * t) := mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  rw [ENNReal.tsum_add]
  have h1 := interfaceAnchoredLabelSum_le U t ht (interfacePhysicalContactWorld U hn M.1) P
  have h2 := interfaceAnchoredLabelSum_le U t ht (interfacePhysicalContactWorld U hn M.1) D
  have h3 := add_le_add h1 h2
  refine h3.trans (le_of_eq ?_)
  rw [← add_mul, ENNReal.ofReal_mul (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

/-- Real arithmetic of the final assembly. -/
theorem interfaceMarkSum_real (δ a b W E : ℝ) (hδ : 0 ≤ δ) (ha : a ≤ W) (hb : b ≤ 4 * W + E) :
    (a + b) * δ ≤ δ * (5 * W + E) := by
  nlinarith [mul_le_mul_of_nonneg_right ha hδ, mul_le_mul_of_nonneg_right hb hδ]

/-- **The anchored absolute mark sum** (`ℝ≥0∞` form of `hmark`). -/
theorem interfaceMarkSum_le (β t : ℝ) (ht : U.threshold ≤ t) (ht4 : 4 * (C₀ : ℝ) * Real.log 3 ≤ t)
    (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (𝒳 : Finset (InterfaceGasComp M))
    (hgood : (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ Wf) 𝒳) :
    ∑' m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x,
        ENNReal.ofReal (if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 m
          then |(interfaceMarkedGasData U hn M β t).mw m.1 m.2| else 0) ≤
      ENNReal.ofReal (U.normC * Real.exp (-U.normc * t) *
        (5 * (Wf.card : ℝ) + ∑ B ∈ 𝒳, interfaceExpandedComponentExcess M B.1)) := by
  classical
  have ht0 : 0 ≤ t := U.threshold_pos.le.trans ht
  have h𝒳 : InterfaceGasCompatible M 𝒳 := hgood.2
  have hδ0 : 0 ≤ U.normC * Real.exp (-U.normc * t) := mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  have hPattern : ∀ B ∈ 𝒳, interfaceExpandedComponentPattern M B.1 ⊆ Wf := fun B hB q hq =>
    hgood.1 B hB q (interfaceWitnessEnlargement_cover U β M B.1 hq)
  have hPw : ((Wf.image (fun q => interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1)).card : ℝ) ≤
      (Wf.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have hD := interfaceGasChange_card_bound U hn M Wf 𝒳 h𝒳 hPattern
  have hreal := interfaceMarkSum_real (U.normC * Real.exp (-U.normc * t)) _ _ _ _ hδ0 hPw hD
  rw [ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum fun x =>
    interfaceMarkLabelSum_le U hn M β t ht4 ht0 Wf 𝒳 h𝒳 x).trans ?_
  refine (interfaceAnchoredAssembly_le U hn M t ht _ _).trans ?_
  exact ENNReal.ofReal_le_ofReal hreal

/-- **`hmark` at the interface objects** (the premise of `GasData.absWeight_tsum_le`, real form): for
`t ≥ max(t_0, 4 C_0 log 3)`, every finite set `Wf` of reference faces and every good family `𝒳` of gas components,
the mark sum is summable and at most `ρ + ∑_{B ∈ 𝒳} e_B` with `ρ = 5 δ_t |Wf|`, `e_B = δ_t E_B`,
`δ_t = ‖U‖ e^{-c t}`. -/
theorem interfaceMarkedGas_hmark (β t : ℝ) (ht : U.threshold ≤ t)
    (ht4 : 4 * (C₀ : ℝ) * Real.log 3 ≤ t)
    (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (𝒳 : Finset (InterfaceGasComp M))
    (hgood : (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ Wf) 𝒳) :
    Summable (fun m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x =>
        if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 m
          then |(interfaceMarkedGasData U hn M β t).mw m.1 m.2| else 0) ∧
      ∑' m : Σ x, (interfaceMarkedGasData U hn M β t).Mk x,
          (if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 m
            then |(interfaceMarkedGasData U hn M β t).mw m.1 m.2| else 0) ≤
        (U.normC * Real.exp (-U.normc * t)) * (5 * (Wf.card : ℝ)) +
          ∑ B ∈ 𝒳, (U.normC * Real.exp (-U.normc * t)) * interfaceExpandedComponentExcess M B.1 := by
  classical
  set g : (Σ x, (interfaceMarkedGasData U hn M β t).Mk x) → ℝ := fun m =>
    if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 m
      then |(interfaceMarkedGasData U hn M β t).mw m.1 m.2| else 0 with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m => by
    simp only [hg]; split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hle := interfaceMarkSum_le U hn M β t ht ht4 Wf 𝒳 hgood
  have hδ0 : 0 ≤ U.normC * Real.exp (-U.normc * t) := mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  have hE : 0 ≤ ∑ B ∈ 𝒳, interfaceExpandedComponentExcess M B.1 :=
    Finset.sum_nonneg fun B _ => interfaceExpandedComponentExcess_nonneg M B.1
  have hc0 : 0 ≤ U.normC * Real.exp (-U.normc * t) *
      (5 * (Wf.card : ℝ) + ∑ B ∈ 𝒳, interfaceExpandedComponentExcess M B.1) :=
    mul_nonneg hδ0 (by positivity)
  have hfin : ∑' m, ENNReal.ofReal (g m) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hsum : Summable g := by
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (hg0 _)] using this
  refine ⟨hsum, ?_⟩
  have h1 : ENNReal.ofReal (∑' m, g m) ≤ ENNReal.ofReal (U.normC * Real.exp (-U.normc * t) *
      (5 * (Wf.card : ℝ) + ∑ B ∈ 𝒳, interfaceExpandedComponentExcess M B.1)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hg0 hsum]
    exact hle
  have h2 := (ENNReal.ofReal_le_ofReal_iff hc0).mp h1
  calc _ ≤ _ := h2
    _ = _ := by rw [mul_add, ← Finset.mul_sum]

end

end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] (proof of `prop:interface-perturbed-absolute-history`), eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`].
* `interfaceMarkedGas_hmark U hn M β t ht ht4 Wf 𝒳 hgood`: for `t ≥ t_0 := U.threshold` and `t ≥ 4 C_0 log 3`
  (the reserved decay absorbs `3^{C_0 m_X}`; the source's "for `t` large"), any geometry parameter `β`, any finite
  set `Wf` of reference faces and any good family `𝒳` (`GasData.GoodFamily`: components with enlarged footprint in
  `Wf`, pairwise expanded-disjoint), the sum of the absolute weights of the marks with footprint in `Wf` and
  required components in `𝒳` is summable with sum at most `5 δ_t |Wf| + ∑_{B ∈ 𝒳} δ_t E_B`, `δ_t = ‖U‖ e^{-c t}`.
  This is the premise `hmark` of `GasData.absWeight_tsum_le` at `ρ = 5 δ_t |Wf|`, `e_B = δ_t E_B`.  The source's
  bound `3 δ_t |W|` becomes `5 δ_t |Wf|` (absolute constant; see the file docstring).  PROVEN, no premise.
-/
