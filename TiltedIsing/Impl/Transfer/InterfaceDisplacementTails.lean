-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceLocalDecoding
public import TiltedIsing.Impl.Transfer.InterfaceTransferSteps
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitMoments

/-! # Quantitative displacement bounds in the common physical lift

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], using the bound of §6.4 [`sec:sos-physical-limit`] with the interface
budget.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped ENNReal

/-- The total absolute displacement `|H−φ| + |S−H|`. -/
noncomputable def interfacePhysicalDisplacementMagnitude (h : InterfacePhysicalHistory)
    (z : ℤ × ℤ) : ℕ :=
  (interfacePhysicalDisplacementOne h z).natAbs +
    (interfacePhysicalDisplacementTwo h z).natAbs

/-- The displacement event among histories rooted by the reference height. -/
def interfacePhysicalDisplacementEvent (r : ℕ) : Set InterfacePhysicalHistory :=
  {h | r ≤ interfacePhysicalDisplacementMagnitude h 0}

/-- The interface specialization of the bound in eq. (6.17) [`eq:sos-displacement-tail`]. -/
noncomputable def interfacePhysicalDisplacementTailBound (β C c : ℝ) (r : ℕ) : ℝ :=
  C * Real.exp (-c * β ^ ((2 : ℝ) / 5) * r) +
    C * Real.exp (-c * max (interfaceHistoryBudget β) (r : ℝ))

/-- The limiting tail at every positive integer radius, under horizontal-face conditioning. -/
def InterfaceLimitDisplacementTails
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) (β C c : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
      interfaceJointHorizontalFace) (interfaceDecode ⁻¹' interfacePhysicalDisplacementEvent r) ≤
        ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)

/-- Finite-volume and limiting displacement tails for the actual interface laws
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The finite-volume range is proportional to the torus side. -/
def InterfaceDisplacementTailStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c η β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ 1 ≤ β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
        (∀ᶠ n : ℕ+ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ η * (n : ℕ) →
          interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n
            (interfacePhysicalDisplacementEvent r) ≤
              ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)) ∧
        ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
          InterfaceJointConvergesLocally
            (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
          InterfaceJointStationaryMixing μJ →
          InterfaceJointGroupsFinitePlanar μJ →
          InterfaceLocalDecoderData (interfaceJointLaw U β θ₁ θ₂ Θ)
            (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ) μJ →
          InterfaceLimitDisplacementTails μJ β C c

/-- The first `w` sites between two graph heights already bound the size
of their containing footprint, when the projection is injective on this
length. This counts one whole vertical interval of changed cubes. -/
theorem interfaceHeightDifference_min_le_footprint_card {α : Type*} [DecidableEq α]
    (project : ℤ → α) (P : Finset α) (w : ℕ) (a b : ℤ)
    (hinj : Set.InjOn project (Set.Ico (min a b) (min a b + (w : ℤ))))
    (hcover : ∀ k : ℤ, min a b ≤ k → k < max a b → project k ∈ P) :
    min w (a - b).natAbs ≤ P.card := by
  let m := min w (a - b).natAbs
  let I := Finset.Ico (min a b) (min a b + (m : ℤ))
  have hw : m ≤ w := min_le_left _ _
  have hm : m ≤ (a - b).natAbs := min_le_right _ _
  have hI : I.card = m := by
    dsimp [I]
    rw [Int.card_Ico]
    omega
  have hinjI : Set.InjOn project (I : Set ℤ) := by
    apply hinj.mono
    intro k hk
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (show k ∈ I from hk)
    exact ⟨hl, by omega⟩
  have himage : I.image project ⊆ P := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
    exact hcover k hl (by omega)
  change m ≤ P.card
  rw [← hI, ← Finset.card_image_of_injOn hinjI]
  exact Finset.card_le_card himage

/-- With both lower-stage change intervals in the same footprint, a
displacement at least `r` forces at least `r / 2` projected sites.
Only injectivity up to the tested radius is used. -/
theorem interfaceDisplacement_requires_footprint_card {α : Type*} [DecidableEq α]
    (project : ℤ → α) (P : Finset α) (r : ℕ) (φ H S : ℤ)
    (hinj : ∀ a : ℤ, Set.InjOn project (Set.Ico a (a + (r : ℤ))))
    (h₁ : ∀ k : ℤ, min H φ ≤ k → k < max H φ → project k ∈ P)
    (h₂ : ∀ k : ℤ, min S H ≤ k → k < max S H → project k ∈ P)
    (hlarge : r ≤ (H - φ).natAbs + (S - H).natAbs) :
    r ≤ 2 * P.card := by
  have hcard₁ := interfaceHeightDifference_min_le_footprint_card project P r H φ (hinj _) h₁
  have hcard₂ := interfaceHeightDifference_min_le_footprint_card project P r S H (hinj _) h₂
  omega

theorem measurable_interfacePhysicalDisplacementMagnitude (z : ℤ × ℤ) :
    Measurable (fun h : InterfacePhysicalHistory => interfacePhysicalDisplacementMagnitude h z) := by
  have h (j : Fin 3) : Measurable (fun H : InterfacePhysicalHistory =>
      interfacePhysicalHistoryHeight j H z) :=
    (measurable_pi_apply z).comp (measurable_interfacePhysicalHistoryHeight j)
  have hnat : Measurable Int.natAbs := measurable_of_countable _
  exact (hnat.comp ((h 1).sub (h 2))).add (hnat.comp ((h 0).sub (h 1)))

/-- Comparison with the SOS tail, for the common tail summation argument. -/
theorem interfacePhysicalDisplacementTailBound_le_sos (β C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (r : ℕ) :
    interfacePhysicalDisplacementTailBound β C c r ≤ sosPhysicalDisplacementTailBound β C c r := by
  have hbudget : Real.sqrt β ≤ interfaceHistoryBudget β :=
    (Nat.le_ceil (Real.sqrt β)).trans (historyBudget_le_interfaceHistoryBudget β)
  unfold interfacePhysicalDisplacementTailBound sosPhysicalDisplacementTailBound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (max_le_max_right (r : ℝ) hbudget)
      (neg_nonpos.mpr hc))) hC)

/-- Summing the interface displacement tail gives the source moment bound
with the common exponent `c / 2` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePhysicalDisplacement_moments_of_limit_tail
    (C c p : ℝ) (hC : 0 < C) (hc : 0 < c) (hp : 0 < p) :
    ∃ Cₚ : ℝ, 0 < Cₚ ∧ ∀ β : ℝ, 1 ≤ β →
      ∀ μ : ProbabilityMeasure InterfacePhysicalHistory,
        (∀ r : ℕ, 1 ≤ r → (μ : Measure InterfacePhysicalHistory)
          (interfacePhysicalDisplacementEvent r) ≤
            ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)) →
        Integrable (fun h => (interfacePhysicalDisplacementMagnitude h 0 : ℝ) ^ p)
          (μ : Measure InterfacePhysicalHistory) ∧
        (∫ h, (interfacePhysicalDisplacementMagnitude h 0 : ℝ) ^ p
          ∂(μ : Measure InterfacePhysicalHistory)) ≤
          Cₚ * Real.exp (-(c / 2) * β ^ ((2 : ℝ) / 5)) := by
  obtain ⟨Cₚ, hCₚ, hmoments⟩ := sosPhysicalDisplacement_moments_of_limit_tail C c p hC hc hp
  refine ⟨Cₚ, hCₚ, fun β hβ μ htail => ?_⟩
  let f : InterfacePhysicalHistory → SosPhysicalTriple :=
    fun h j => interfacePhysicalHistoryHeight j h
  have hf : Measurable f := Measurable.of_eval measurable_interfacePhysicalHistoryHeight
  let ν := μ.map f
  have hν : ∀ r : ℕ, 1 ≤ r → (ν : Measure SosPhysicalTriple) (sosPhysicalDisplacementTailEvent 0 r)
      ≤ ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r) := by
    intro r hr
    have hE : MeasurableSet (sosPhysicalDisplacementTailEvent 0 r) :=
      sosPhysicalDisplacementMagnitude_measurable 0 (measurableSet_Ici (a := r))
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hE]
    exact (htail r hr).trans
      (ENNReal.ofReal_le_ofReal (interfacePhysicalDisplacementTailBound_le_sos β C c hC.le hc.le r))
  obtain ⟨hint, hbound⟩ := hmoments β hβ ν hν
  rw [ProbabilityMeasure.toMeasure_map] at hint hbound
  refine ⟨hint.comp_measurable hf, ?_⟩
  rw [integral_map hf.aemeasurable hint.aestronglyMeasurable] at hbound
  exact hbound

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] and eq. (6.17) [`eq:sos-displacement-tail`]. `InterfaceDisplacementTailStatement`
fixes the perturbation and the compact positive slope range before the
constants and temperature threshold. The physical finite-volume law is
in the reference-rooted lift. Its event is the integer total displacement
at 0 and is bounded at integer radii up to `η n). The limiting bound
is on the same event of the actual decoder and conditioned joint law,
at every positive integer radius. The common rate uses the interface budget.
-/

end TiltedIsing.Impl.Transfer
end
