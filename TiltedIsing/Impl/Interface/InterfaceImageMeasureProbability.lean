-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAnnealedAverage
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceCompleteHistoryEquiv

/-! # The image law of the perturbed interface is a probability measure

`eq:interface-image-weight` (eq. (4.5) [`eq:interface-image-weight`]) and the complete history law
over the reference (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). It is required that
`interfaceImageMeasure` be shown to be a probability measure before the annealed clauses (3)--(4) of
`prop:interface-perturbed-conditional-locality` are consumed. For every large `β` and every torus the
image weight of a physical tiling `M` is the weight of its reference interface times the normalizer
of the complete history law over the reference (the three-stage factorization of the matching
fiber, §3.3.3 [`sec:interface-components`], as `physicalInterfaceMatchingFiberCompleteHistoryEquiv`); the normalizer is
finite and nonzero by the positive budget (`interfacePerturbedPrimitiveLaw_of_positive_budget`), and
the physical sector is finite and nonempty.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Weights

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))

/-- The contact energy with every label retained is the contact functional. -/
theorem interfaceRestrictedContactEnergy_true
    (w : Option U.family.Sector) (I : Finset (U.family.Plaquette w)) :
    restrictedContactEnergy U.family β w (fun _ => True) I =
      (interfaceContactFunctional U.family β w).U I := by
  unfold restrictedContactEnergy restrictedContactTerm interfaceContactFunctional
  simp

/-- The weight of the reference interface of a physical tiling `M`:
`exp(-β (A(φ_M) - N₀) + U(φ_M))`. -/
def interfaceReferenceWeight (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * ((TiltedIsing.isingEnergy n (interfaceReferenceSurface M).1 : ℝ) -
      torusArea n Θ₁ Θ₂) +
    (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M.1)).U
      (interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M))))

/-- The normalizer of the complete history law over the reference of `M`. -/
def interfaceCompleteHistoryNormalizer (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ≥0∞ :=
  ∑' X : InterfaceHistoryOf M,
    interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X

/-- **The image weight factorizes through the complete histories over the reference** (eq. (4.5) [`eq:interface-image-weight`]; §3.3.3 [`sec:interface-components`]): `ν(M) = exp(-β(A(φ_M) - N₀) + U(φ_M)) · Σ_X exp(-β E(X) + U(I_X) - U(φ_M))`. -/
theorem interfaceImageWeight_eq_reference_mul_normalizer (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    interfaceImageWeight U β hn M.1 M.2 =
      interfaceReferenceWeight U β hn M * interfaceCompleteHistoryNormalizer U β hn M := by
  rw [interfaceImageWeight_eq, interfaceCompleteHistoryNormalizer,
    ← (physicalInterfaceMatchingFiberCompleteHistoryEquiv M).tsum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun J => ?_
  set X := physicalInterfaceMatchingFiberCompleteHistoryEquiv M J with hX
  have hw := physicalInterfaceMatchingFiberCompleteHistoryEquiv_weight U β hn M J
  have hex := physicalInterfaceMatchingFiberCompleteHistoryEquiv_excess M J
  have hJ : interfacePerturbedWeight U β hn M.1 M.2 J.1 =
      ENNReal.ofReal (Real.exp (-β * ((TiltedIsing.isingEnergy n J.1.1 : ℝ) -
          torusArea n Θ₁ Θ₂) +
        (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M.1)).U
          (interfacePhysicalContactFaces U hn M.1 M.2 J.1.periodicSurface))) := rfl
  change interfacePerturbedWeight U β hn M.1 M.2 J.1 = _
  rw [hw]
  unfold interfacePerturbedWeight interfaceReferenceWeight interfacePerturbedCompleteHistoryWeight
    interfacePerturbedRelativeHistoryWeight
  rw [interfaceRestrictedContactEnergy_true, interfaceRestrictedContactEnergy_true,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  have hE : (TiltedIsing.isingEnergy n X.interface : ℝ) = X.excess +
      TiltedIsing.isingEnergy n (interfaceReferenceSurface M).1 := by
    unfold CompleteInterfaceHistory.excess
    ring
  have hp : UnboundedBubbleFreeInterface.periodicSurface
      (⟨X.interface, X.interfaceAdmissible⟩ : UnboundedBubbleFreeInterface n Θ₁ Θ₂) =
      X.periodicInterface := rfl
  rw [hp, hE]
  ring

end Weights

section Probability

/-- **The image law is a probability measure for large `β`** (eq. (4.5) [`eq:interface-image-weight`]).
PROVEN: with `β₀` the threshold of the positive budget, for every `β ≥ β₀` and every physical
torus, `interfaceImageMeasure` has total mass one: the image weight of a tiling is the weight of its
reference interface times the normalizer of the complete history law, which is finite and nonzero
(`interfacePerturbedPrimitiveLaw_of_positive_budget`), and the physical sector is finite and
nonempty (`gammaCompatible_finite`, `gammaCompatible_nonempty`). -/
theorem interfaceImageMeasure_isProbabilityMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
      IsProbabilityMeasure (interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn) := by
  obtain ⟨β₀, hβ₀⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn => ?_⟩
  have : Finite (RootingVolumeTorusTiling n Θ₁ Θ₂) := (gammaCompatible_finite n Θ₁ Θ₂).to_subtype
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  have hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞ := fun M =>
    let h := hβ₀ β hβ (φ := interfaceReferenceSurface M) (hφ := sosPhysicalImageReference_monotone M)
      hn M.1 M.2
    ⟨h.1, h.2.1⟩
  have href : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceReferenceWeight U β hn M ≠ 0 ∧ interfaceReferenceWeight U β hn M ≠ ∞ := fun M =>
    ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  have hmass : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceImageMass U β hn M ≠ 0 ∧ interfaceImageMass U β hn M ≠ ∞ := fun M => by
    have e : interfaceImageMass U β hn M =
        interfaceReferenceWeight U β hn M * interfaceCompleteHistoryNormalizer U β hn M :=
      interfaceImageWeight_eq_reference_mul_normalizer U β hn M
    rw [e]
    exact ⟨mul_ne_zero (href M).1 (hZ M).1, ENNReal.mul_ne_top (href M).2 (hZ M).2⟩
  have hne : Nonempty (RootingVolumeTorusTiling n Θ₁ Θ₂) := by
    obtain ⟨M, hM⟩ := gammaCompatible_nonempty n Θ₁ Θ₂ (1 / 2) (fun z hz => by
      have h2 : (2 * (z : ℝ)) = 1 := by linarith
      have h3 : (2 * z : ℤ) = 1 := by exact_mod_cast h2
      omega)
    exact ⟨⟨M, hM⟩⟩
  obtain ⟨M₀⟩ := hne
  have h0 : ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn M ≠ 0 :=
    (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hmass M₀).1) (ENNReal.le_tsum M₀)).ne'
  have hT : ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn M ≠ ⊤ := by
    rw [tsum_fintype]
    exact (ENNReal.sum_lt_top.mpr fun M _ => lt_top_iff_ne_top.mpr (hmass M).2).ne
  refine ⟨?_⟩
  unfold interfaceImageMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      (interfaceImageMass U β hn M • Measure.dirac M) Set.univ = interfaceImageMass U β hn M := by
    intro M
    simp
  simp_rw [h]
  simp only [smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 hT

end Probability

end

end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceImageMeasure_isProbabilityMeasure`

Source: eq. (4.5) [`eq:interface-image-weight`] (the image weight of a physical tiling as the sum
over its matching fiber), the three-stage factorization §3.3.3 [`sec:interface-components`] (fiber of interfaces over the
reference `≃` complete histories, `physicalInterfaceMatchingFiberCompleteHistoryEquiv`), the complete
history law §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] and the positive budget (`interfacePerturbedPrimitiveLaw_of_positive_budget`).
Lean statement: for every admissible perturbation `U` there is `β₀` such that for every `β ≥ β₀`, every
physical torus `(n, Θ₁, Θ₂)` and `3 ≤ n`, `interfaceImageMeasure U β hn` is a probability measure.
Quantifier order: `U`, then `β₀`, then `β ≥ β₀`, then the torus (the threshold does not depend on the
torus). Premises: none beyond `β ≥ β₀`; finiteness and nonemptiness of the physical sector
(`gammaCompatible_finite`, `gammaCompatible_nonempty`, threshold `1/2`) and the finite nonzero normalizer
of the complete history law are proved. `interfaceImageWeight_eq_reference_mul_normalizer`:
`ν(M) = exp(-β(A(φ_M) - N₀) + U(φ_M)) · Σ_X exp(-β E(X) + U(I_X) - U(φ_M))` for every `β` (no threshold).
-/
