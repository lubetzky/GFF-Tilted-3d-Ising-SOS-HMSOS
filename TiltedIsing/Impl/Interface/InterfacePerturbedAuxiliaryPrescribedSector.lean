-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryFaces
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryPhysicalEquiv
public import TiltedIsing.Impl.Interface.InterfaceInputPrimitive
public import TiltedIsing.Impl.Interface.HistoryContactVariation

/-! # On the prescribed sector the positive primitive completion is the physical sum

Proposition 4.15 [`prop:interface-perturbed-positive-completion`]: "On the
prescribed sector it equals `Z^{[d],U}_{t,Γ}(φ)` of `eq:interface-image-weight` with `t` in place of
`β`". The auxiliary sum `F^+_{t,Λ}(M)` of `eq:interface-perturbed-positive-primitive-completion`
(§3.3.7 [`sec:interface-perturbed-positive-completion`], `interfacePerturbedPositivePrimitiveCompletion`) at the label of the sector of a
matching `M ∈ M_Γ` is the physical positive primitive completion of the lifted surface of `M`
(`interfaceInputPositivePrimitiveCompletion`, Proposition 4.15 [`prop:interface-perturbed-positive-completion`]): the sum over auxiliary histories is the
sum over physical complete histories by `physicalAuxiliaryHistoryEquiv` (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]), the weights agree
because the bijection preserves the excess and the interface, and the contact faces of the interface
agree by `interfacePerturbedContactFaces_eq_physical`; every complete history has its footprints in
the full reference patch (`interfacePositiveBudget_historyFootprintsInReference`), so the physical
sum over the unbounded fiber is the sum over all complete histories. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

/-- Presentation of `F^+` for a sector `S` given as the image of the label `s` (so that the type
`AuxiliaryInterfaceHistory S` is available): the case `N_3 > 0`. -/
theorem interfacePerturbedPositivePrimitiveCompletion_eq_tsum_of_sector {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (S : InterfaceMatchingSector)
    (h : U.sectorEquiv s = S) (hpos : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (t : ℝ) :
    interfacePerturbedPositivePrimitiveCompletion U s t =
      ∑' X : AuxiliaryInterfaceHistory S,
        ENNReal.ofReal (Real.exp
          (-t * X.history.excess + interfacePerturbedEnergy U s t X.history.interface)) := by
  subst h
  simp only [interfacePerturbedPositivePrimitiveCompletion, if_pos hpos]

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
  (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

/-- **Prescribed-sector identification** (Proposition 4.15 [`prop:interface-perturbed-positive-completion`] with §3.3.7 [`sec:interface-perturbed-positive-completion`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`]). -/
theorem interfacePerturbedPositivePrimitiveCompletion_eq_input (t : ℝ) :
    interfacePerturbedPositivePrimitiveCompletion U
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) t =
      interfaceInputPositivePrimitiveCompletion U t hn M hM
        (φ := physicalSectorReference hn M hM)
        (auxiliaryReference_isMonotone (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) := by
  have hpos : 0 < lozengeCount (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M).n
      (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M).Θ₁ (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M).Θ₂
      (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M).matching 2 :=
    Nat.pos_of_ne_zero (lozengeCount_ne_zero_of_mem M hM 2)
  rw [interfacePerturbedPositivePrimitiveCompletion_eq_tsum_of_sector U _
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M) (U.sectorEquiv.apply_symm_apply _) hpos t]
  rw [← (physicalAuxiliaryHistoryEquiv hn M hM).tsum_eq]
  unfold interfaceInputPositivePrimitiveCompletion
  rw [← (Equiv.subtypeUnivEquiv (p := fun X :
      PhysicalSectorHistory hn M hM => X.FootprintsIn
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (physicalSectorReference hn M hM) :
          Set _))
    (fun X => interfacePositiveBudget_historyFootprintsInReference X)).tsum_eq]
  refine tsum_congr fun X' => ?_
  obtain ⟨X, hX⟩ := X'
  change ENNReal.ofReal (Real.exp
      (-t * (physicalAuxiliaryHistoryEquiv hn M hM X).history.excess +
        interfacePerturbedEnergy U _ t (physicalAuxiliaryHistoryEquiv hn M hM X).history.interface))
    = interfaceInputPerturbedHistoryWeight U t hn M hM X
  unfold interfaceInputPerturbedHistoryWeight
  rw [physicalAuxiliaryHistoryEquiv_excess hn M hM X]
  have hf : interfacePerturbedContactFaces U
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) X.interface =
      interfacePhysicalContactFaces U hn M hM X.periodicInterface :=
    interfacePerturbedContactFaces_eq_physical U hn M hM X.periodicInterface
  unfold interfacePerturbedEnergy
  rw [physicalAuxiliaryHistoryEquiv_interface hn M hM X]
  change ENNReal.ofReal (Real.exp (-t * X.excess + _)) = _
  rw [hf]
  rfl

end
end TiltedIsing.Impl.Interface
end

/-!
## Prescribed-sector identification (Proposition 4.15 [`prop:interface-perturbed-positive-completion`], with §3.3.7 [`sec:interface-perturbed-positive-completion`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`])

```lean
theorem interfacePerturbedPositivePrimitiveCompletion_eq_input {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (t : ℝ) :
    interfacePerturbedPositivePrimitiveCompletion U
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) t =
      interfaceInputPositivePrimitiveCompletion U t hn M hM
        (φ := physicalSectorReference hn M hM)
        (auxiliaryReference_isMonotone (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
```

* Source: "On the prescribed sector it equals `Z^{[d],U}_{t,Γ}(φ)` of `eq:interface-image-weight` with `t` in place of `β`" (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]): node 4 at `M ∈ M_Γ` is the
  physical positive primitive completion of the lifted surface of `M`.
* Quantifier order: `n Θ₁ Θ₂`, perturbation `U`, `3 ≤ n`, `M ∈ M_Γ`, then every real `t` (no threshold
  is needed for the identity: both sides use the same `tsum`-defined contact functional).
* No premise is added: `0 < N_3(M)` is discharged by `lozengeCount_ne_zero_of_mem` (all three counts
  of a physical-sector matching are positive).
* Proof: `physicalAuxiliaryHistoryEquiv` (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]), `physicalAuxiliaryHistoryEquiv_excess/_interface`,
  `interfacePerturbedContactFaces_eq_physical`, and
  `interfacePositiveBudget_historyFootprintsInReference` (every complete history lies in the full
  reference patch, so the unbounded fibre is the type of all complete histories).
-/
