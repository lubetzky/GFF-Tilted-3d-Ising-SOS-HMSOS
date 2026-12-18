-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Frozen.Defs.InterfaceLaw
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Impl.Transfer.InterfaceJointCarrier
public import TiltedIsing.Impl.Transfer.InterfaceDecoderClauses
public import TiltedIsing.Impl.Transfer.InterfaceReconstructionRerooting
public import TiltedIsing.Impl.Transfer.InterfacePhysicalHistoryCarrier
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBand
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBandReweighting
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness
public import TiltedIsing.Impl.Transfer.SosTheoremConditional
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
public import TiltedIsing.Impl.Interface.InterfaceDecoding
public import TiltedIsing.Impl.Interface.InterfacePerturbationInstance
import TiltedIsing.Impl.Transfer.PhysicalReconstructionCore
import TiltedIsing.Impl.Transfer.PhysicalInterfaceSamplingStationarity
import TiltedIsing.Impl.Transfer.PhysicalInterfaceBandError
import TiltedIsing.Impl.Height.LogKernelIdentity

/-! # Conditional assembly of the Interface theorem

The target is `TiltedIsing.interface_gff_limits`, with the finite height
cutoff sequence retained as a quantified input. The source nodes at the
physical root, GFF transfer, and cutoff comparison remain separate Props;
this module assembles their consequences into the theorem form.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.RG
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The unbounded, physically rooted Interface height law. The observation
is the actual column-height function of the rooted bubble-free interface;
the Gibbs carrier is the entire rooted interface carrier, not a selected
finite slab representative. -/
@[expose] noncomputable def interfaceRootedHeightLaw (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) : Measure (ℤ × ℤ → ℤ) :=
  TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂))
    (fun I => (TiltedIsing.isingEnergy n I.1.1 : ℝ))
    (fun I x => TiltedIsing.columnHeight I.1.1 x -
      TiltedIsing.columnHeight I.1.1 (0, 0)) β

/-- A canonical compatible reference for each physical torus sector. The
choice is used to name the unperturbed rooted law when applying the uniform
cutoff-TV estimate. -/
noncomputable def interfaceCanonicalReference (n Θ₁ Θ₂ : ℕ+) :
    TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂ :=
  Classical.choose (TiltedIsing.Impl.Lozenge.gammaCompatible_nonempty
    n Θ₁ Θ₂ (1 / 2 : ℝ) (by
      intro z hz
      have hzreal : (1 : ℝ) = (2 : ℝ) * (z : ℝ) := by
        rw [← hz]
        norm_num
      have hzint : (1 : ℤ) = 2 * z := by exact_mod_cast hzreal
      omega))

theorem interfaceCanonicalReference_compatible (n Θ₁ Θ₂ : ℕ+) :
    interfaceCanonicalReference n Θ₁ Θ₂ ∈
      TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂ :=
  Classical.choose_spec (TiltedIsing.Impl.Lozenge.gammaCompatible_nonempty
    n Θ₁ Θ₂ (1 / 2 : ℝ) (by
      intro z hz
      have hzreal : (1 : ℝ) = (2 : ℝ) * (z : ℝ) := by
        rw [← hz]
        norm_num
      have hzint : (1 : ℤ) = 2 * z := by exact_mod_cast hzreal
      omega))

/-- The numerical clauses of Theorem 5.1 [`thm:coefficient-rg`].
`AD` is the matched real dispersion equivalence, so its invertibility is
part of its type; `HmsosInverseTranspose` states the source convention for
`L_d`. The amplitude equation is kept explicit instead of replacing it by an
arbitrary positive scalar. -/
def InterfaceDiagonalGffStatement (aU : ℝ)
    (AD Ld : Plane ≃ₗ[ℝ] Plane) (sigmaD : ℝ) : Prop :=
  0 < aU ∧
    sigmaD = Real.sqrt (aU / |LinearMap.det AD.toLinearMap|) ∧
    HmsosInverseTranspose AD Ld

/-- The eventwise form of a total-variation bound for two probability laws.
For probability measures this is the source convention
`sup_E |μ(E)-ν(E)|`; using all measurable events fixes the whole carrier,
not only the cylinder events used by local convergence. -/
def InterfaceEventTotalVariationBound {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (ε : ℝ) : Prop :=
  ∀ E : Set Ω, MeasurableSet E →
    |(μ E).toReal - (ν E).toReal| ≤ ε

def interfaceHeightCylinder (A : Finset (ℤ × ℤ))
    (η : ℤ × ℤ → ℤ) : Set (ℤ × ℤ → ℤ) :=
  {h | ∀ x ∈ A, h x = η x}

theorem interfaceHeightCylinder_measurable (A : Finset (ℤ × ℤ))
    (η : ℤ × ℤ → ℤ) : MeasurableSet (interfaceHeightCylinder A η) := by
  classical
  have hEq : interfaceHeightCylinder A η =
      Set.pi (A : Set (ℤ × ℤ)) (fun x => ({η x} : Set ℤ)) := by
    ext h
    simp [interfaceHeightCylinder, Set.pi]
  rw [hEq]
  apply (measurableSet_pi A.finite_toSet.countable).2
  left
  intro x hx
  exact measurableSet_singleton _

theorem interfaceConvergesLocally_of_eventDifferences
    (P Q : ℕ+ → Measure (ℤ × ℤ → ℤ)) (μ : Measure (ℤ × ℤ → ℤ))
    (hPProbability : ∀ n, IsProbabilityMeasure (P n))
    (hμProbability : IsProbabilityMeasure μ)
    (hQ : TiltedIsing.ConvergesLocally Q μ)
    (hDiff : ∀ A : Finset (ℤ × ℤ), ∀ η : ℤ × ℤ → ℤ,
      Tendsto (fun n =>
        (P n (interfaceHeightCylinder A η)).toReal -
          (Q n (interfaceHeightCylinder A η)).toReal)
        atTop (𝓝 0)) :
    TiltedIsing.ConvergesLocally P μ := by
  intro A η
  let E : Set (ℤ × ℤ → ℤ) := {h | ∀ x ∈ A, h x = η x}
  have hD := hDiff A η
  change Tendsto (fun n =>
    (P n E).toReal - (Q n E).toReal) atTop (𝓝 0) at hD
  have hμfinite : μ E ≠ (⊤ : ℝ≥0∞) := by
    letI := hμProbability
    exact measure_ne_top μ E
  have hQReal : Tendsto (fun n => (Q n E).toReal) atTop
      (𝓝 (μ E).toReal) := by
    exact (ENNReal.tendsto_toReal hμfinite).comp (hQ A η)
  have hsum := hD.add hQReal
  have hPReal : Tendsto (fun n => (P n E).toReal) atTop
      (𝓝 (μ E).toReal) := by
    convert hsum using 1 <;> simp only [sub_add_cancel, zero_add]
  have hPfinite : ∀ n, P n E ≠ (⊤ : ℝ≥0∞) := by
    intro n
    letI := hPProbability n
    exact measure_ne_top (P n) E
  exact (ENNReal.tendsto_toReal_iff hPfinite hμfinite).mp hPReal

theorem interfaceConvergesLocally_of_eventTV
    (P Q : ℕ+ → Measure (ℤ × ℤ → ℤ)) (μ : Measure (ℤ × ℤ → ℤ))
    (ε : ℕ+ → ℝ)
    (hPProbability : ∀ n, IsProbabilityMeasure (P n))
    (hμProbability : IsProbabilityMeasure μ)
    (hQ : TiltedIsing.ConvergesLocally Q μ)
    (hTV : ∀ A : Finset (ℤ × ℤ), ∀ η : ℤ × ℤ → ℤ,
      ∀ᶠ n : ℕ+ in atTop,
        |(P n (interfaceHeightCylinder A η)).toReal -
          (Q n (interfaceHeightCylinder A η)).toReal| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) : TiltedIsing.ConvergesLocally P μ := by
  apply interfaceConvergesLocally_of_eventDifferences P Q μ
    hPProbability hμProbability hQ
  intro A η
  have habs : Tendsto (fun n =>
      |(P n (interfaceHeightCylinder A η)).toReal -
        (Q n (interfaceHeightCylinder A η)).toReal|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hTV A η) hε
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs

noncomputable def interfaceHeightCutoffError (C : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+)
    (M : ℕ+ → ℕ) (n : ℕ+) : ℝ :=
  C * min 1 ((((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) *
    (((Θ n).1 : ℕ) + ((Θ n).2 : ℕ))) / (M n : ℝ))

theorem interfaceHeightCutoffError_tendsto_zero (C θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (Θ : ℕ+ → ℕ+ × ℕ+)
    (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) (M : ℕ+ → ℕ)
    (hM : Tendsto (fun n : ℕ+ => (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2)
      atTop atTop) (hC : 0 ≤ C) :
    Tendsto (interfaceHeightCutoffError C Θ M) atTop (𝓝 0) := by
  let f : ℕ+ → ℝ := fun n => 1 + ((Θ n).1 : ℕ) / (n : ℕ) +
    ((Θ n).2 : ℕ) / (n : ℕ)
  let g : ℕ+ → ℝ := fun n => (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2
  have hf : Tendsto f atTop (𝓝 (1 + θ₁ + θ₂)) := by
    dsimp [f]
    simpa [div_eq_mul_inv, add_assoc] using
      (tendsto_const_nhds.add (hΘ.1.add hΘ.2))
  have hBound : ∀ᶠ n : ℕ+ in atTop, f n ≤ 2 + θ₁ + θ₂ := by
    have hopen : Set.Iio (2 + θ₁ + θ₂) ∈ 𝓝 (1 + θ₁ + θ₂) :=
      Iio_mem_nhds (by linarith)
    filter_upwards [hf hopen] with n hn
    have hfn : f n ∈ Set.Iio (2 + θ₁ + θ₂) := by
      simpa only [Set.mem_preimage, Set.mem_Iio] using hn
    exact le_of_lt hfn
  have hNonneg : ∀ n : ℕ+, 0 ≤ f n := by
    intro n
    dsimp [f]
    positivity
  have hfrac : Tendsto (fun n : ℕ+ => f n / g n) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall hNonneg) hBound hM
  have hMpos : ∀ᶠ n : ℕ+ in atTop, 0 < (M n : ℝ) := by
    filter_upwards [hM.eventually_gt_atTop (1 : ℝ)] with n hn
    by_contra hnot
    have hzero : (M n : ℝ) = 0 := by
      have hnonneg : 0 ≤ (M n : ℝ) := Nat.cast_nonneg _
      exact le_antisymm (le_of_not_gt hnot) hnonneg
    have hratio : 1 < (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2 := by
      simpa only [Set.mem_preimage, Set.mem_Ioi] using hn
    rw [hzero] at hratio
    norm_num at hratio
  have hratio : Tendsto
      (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) *
        (((Θ n).1 : ℕ) + ((Θ n).2 : ℕ))) / (M n : ℝ)) atTop (𝓝 0) := by
    apply hfrac.congr'
    filter_upwards [hMpos] with n hn
    dsimp [f, g]
    field_simp
    <;> ring
  have hmin : Tendsto (fun n : ℕ+ => min 1
      ((((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) *
        (((Θ n).1 : ℕ) + ((Θ n).2 : ℕ))) / (M n : ℝ)))
      atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      exact le_min (by norm_num)
        (div_nonneg (by positivity) (Nat.cast_nonneg _))
    · intro n
      exact min_le_right _ _
    · exact hratio
  change Tendsto (fun n : ℕ+ => C * min 1
      ((((n : ℕ) : ℝ) ^ 2 + ((n : ℕ) : ℝ) *
        (((Θ n).1 : ℕ) + ((Θ n).2 : ℕ))) / (M n : ℝ))) atTop (𝓝 0)
  simpa using hmin.const_mul C

/-- Cylinder labels are the sector labels transported along the 
same-period-lattice identification. The family itself is therefore a
family over the cylinder, even though a matching is used to name a sector.
Source: Definition 3.27 [`def:interface-perturbation`]. -/
abbrev InterfaceCylinderLabels {C₀ : ℕ} (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    (s : U.family.Sector) := U.family.Label (some s)

/-- The actual transport between two names for the same cylinder. -/
noncomputable def interfaceCylinderLabelTransport {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    (s s' : U.family.Sector)
    (h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice) :
    InterfaceCylinderLabels U s ≃ InterfaceCylinderLabels U s' :=
  U.sameCylinder s s' h

/-- The common-cylinder identity for the contact coefficient itself. This
is the concrete compatibility used by the general-`U` rooted laws below;
it follows from the label, carrier, mass, coefficient, and shift
identifications in `InterfacePerturbation.sameCylinder`. -/
theorem interfaceCylinderContactEnergy_sameCylinder {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀) (t : ℝ)
    (s s' : U.family.Sector)
    (h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (I : Finset (U.family.Plaquette (some s))) :
    (TiltedIsing.Impl.Interface.interfaceContactFunctional U.family t (some s')).U
      (I.map (TiltedIsing.Impl.Interface.interfaceSameCylinderPlaquetteEquiv
        U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv s s' h).toEmbedding) =
    (TiltedIsing.Impl.Interface.interfaceContactFunctional U.family t (some s)).U I :=
  TiltedIsing.Impl.Interface.interfaceContactEnergy_sameCylinder U t s s' h I

/-- The source contact exponent on an actual unbounded physical interface.
The contact family is taken on the cylinder selected by `φ`; the 
equivalences in `U` transport its labels, carrier, mass, and coefficient
when the cylinder is presented by another matching. -/
noncomputable def interfacePerturbedPhysicalEnergy {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂)
    (I : TiltedIsing.Impl.Transfer.PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  (TiltedIsing.isingEnergy n I.1.1 : ℝ) -
    (TiltedIsing.Impl.Interface.interfaceContactFunctional U.family β
      (TiltedIsing.Impl.Interface.interfacePhysicalContactWorld U hn φ)).U
      (TiltedIsing.Impl.Interface.interfacePhysicalContactFaces U hn φ hφ
        I.1.periodicSurface) / β

/-- The empty contact family has exactly the unperturbed physical energy.
The torus-area constant is omitted from this implementation because it
cancels from the normalized Gibbs law. -/
theorem interfacePerturbedPhysicalEnergy_empty (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂)
    (I : TiltedIsing.Impl.Transfer.PhysicalInterfaceRoot n Θ₁ Θ₂) :
    interfacePerturbedPhysicalEnergy
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ I =
      (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by
  simp [interfacePerturbedPhysicalEnergy,
    TiltedIsing.Impl.Interface.emptyInterfacePerturbation,
    TiltedIsing.Impl.Interface.emptyInterfaceContactFamily,
    TiltedIsing.Impl.Interface.interfaceContactFunctional,
    TiltedIsing.Impl.Interface.contactActivity]

/-- The infinite-height rooted height law for an admissible contact
perturbation, on the actual physical root carrier. -/
@[expose] noncomputable def interfacePerturbedRootedHeightLaw {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂) :
    Measure (ℤ × ℤ → ℤ) :=
  TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂))
    (interfacePerturbedPhysicalEnergy U β hn φ hφ)
    (fun I x => TiltedIsing.columnHeight I.1.1 x -
      TiltedIsing.columnHeight I.1.1 (0, 0)) β

theorem interfacePerturbedRootedHeightLaw_empty_eq (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂) :
    interfacePerturbedRootedHeightLaw
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ =
      interfaceRootedHeightLaw β n Θ₁ Θ₂ := by
  simp [interfacePerturbedRootedHeightLaw, interfaceRootedHeightLaw,
    TiltedIsing.gibbsLaw, interfacePerturbedPhysicalEnergy_empty]

/-- A sequence of actual rooted perturbed laws, using the canonical
compatible reference matching. The finitely many periods below the physical
sector cutoff are filled by the unperturbed rooted law; they do not affect a
local-limit assertion. -/
noncomputable def interfaceCanonicalRootedHeightLawSequence {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀) (β : ℝ)
    (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) : Measure (ℤ × ℤ → ℤ) := by
  classical
  exact if hn : 3 ≤ (n : ℕ) then
    interfacePerturbedRootedHeightLaw U β hn
      (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
      (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2)
  else interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2

theorem interfaceCanonicalRootedHeightLawSequence_empty_eq (β : ℝ)
    (Θ : ℕ+ → ℕ+ × ℕ+) :
    (fun n => interfaceCanonicalRootedHeightLawSequence
      TiltedIsing.Impl.Interface.emptyInterfacePerturbation β Θ n) =
      (fun n => interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2) := by
  funext n
  by_cases hn : 3 ≤ (n : ℕ)
  · simp [interfaceCanonicalRootedHeightLawSequence, hn,
      interfacePerturbedRootedHeightLaw_empty_eq]
  · simp [interfaceCanonicalRootedHeightLawSequence, hn]

/-- The finite-band law with the same translation-invariant contact weight,
followed by physical rooting, as in Proposition 6.19 [`prop:physical-interface-law`]. -/
@[expose] noncomputable def interfacePerturbedBandHeightLaw {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂)
    (M : ℕ+) : Measure (ℤ × ℤ → ℤ) :=
  by
    classical
    exact TiltedIsing.gibbsLaw
      {σ : Cube → Bool | σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ}
      (fun σ => if hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
          TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ then
        interfacePerturbedPhysicalEnergy U β hn φ hφ
          (physicalInterfaceRootOf (physicalInterfaceBandInclusion
            ⟨⟨σ, hσ.1⟩, hσ.2⟩)) else 0)
      (fun σ x => TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight σ (0, 0)) β

private theorem gibbsLaw_congr_on {α γ : Type*} [MeasurableSpace γ]
    (S : Set α) (E E' : α → ℝ) (obs obs' : α → γ) (β : ℝ)
    (hE : ∀ a, a ∈ S → E a = E' a)
    (hobs : ∀ a, a ∈ S → obs a = obs' a) :
    TiltedIsing.gibbsLaw S E obs β = TiltedIsing.gibbsLaw S E' obs' β := by
  classical
  unfold TiltedIsing.gibbsLaw
  have hZ : (∑' a : S, ENNReal.ofReal (Real.exp (-β * E a))) =
      ∑' a : S, ENNReal.ofReal (Real.exp (-β * E' a)) := by
    apply tsum_congr
    intro a
    rw [hE a.1 a.2]
  rw [hZ]
  congr 1
  ext A hA
  simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hA]
  apply tsum_congr
  intro a
  rw [hE a.1 a.2, hobs a.1 a.2]

theorem interfacePerturbedBandHeightLaw_empty_eq (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂) (M : ℕ+) :
    interfacePerturbedBandHeightLaw
        TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ M =
      TiltedIsing.interfaceLaw β n Θ₁ Θ₂ (M : ℕ) := by
  classical
  let S : Set (Cube → Bool) :=
    {σ : Cube → Bool | σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ}
  have hS : S = {σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (M : ℕ) |
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ} := rfl
  have hE (σ : Cube → Bool) (hσ : σ ∈ S) :
      (if h : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
          TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ then
        interfacePerturbedPhysicalEnergy
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
          (physicalInterfaceRootOf (physicalInterfaceBandInclusion
            ⟨⟨σ, h.1⟩, h.2⟩)) else 0) =
      (TiltedIsing.isingEnergy n σ : ℝ) := by
    have hσ' : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ := hσ
    rw [dif_pos hσ']
    rw [interfacePerturbedPhysicalEnergy_empty]
    have hArea := TiltedIsing.Impl.Transfer.physicalInterface_area_vertical n σ
      (-physicalInterfaceRootHeight
        (physicalInterfaceBandInclusion ⟨⟨σ, hσ'.1⟩, hσ'.2⟩))
    simpa [physicalInterfaceRootOf, physicalInterfaceBandInclusion,
      physicalInterfaceVerticalAction_val] using (congrArg (fun x : ℕ => (x : ℝ)) hArea)
  have hobs (σ : Cube → Bool) (_ : σ ∈ S) :
      (fun x : ℤ × ℤ => TiltedIsing.columnHeight σ x -
        TiltedIsing.columnHeight σ (0, 0)) =
      (fun x : ℤ × ℤ => TiltedIsing.columnHeight σ x -
        TiltedIsing.columnHeight σ (0, 0)) := rfl
  change TiltedIsing.gibbsLaw S
      (fun σ => if h : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (M : ℕ) ∧
          TiltedIsing.IsBubbleFree n Θ₁ Θ₂ (M : ℕ) σ then
        interfacePerturbedPhysicalEnergy
          TiltedIsing.Impl.Interface.emptyInterfacePerturbation β hn φ hφ
          (physicalInterfaceRootOf (physicalInterfaceBandInclusion
            ⟨⟨σ, h.1⟩, h.2⟩)) else 0)
      (fun σ x => TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight σ (0, 0)) β =
    TiltedIsing.gibbsLaw S
      (fun σ => (TiltedIsing.isingEnergy n σ : ℝ))
      (fun σ x => TiltedIsing.columnHeight σ x - TiltedIsing.columnHeight σ (0, 0)) β
  exact gibbsLaw_congr_on S _ _ _ _ β hE hobs

/-- Eq. (6.31) [`eq:interface-height-cutoff-tv`], for general
admissible `U`. The measures are the actual finite-band and infinite-height
physical-root laws with the same contact weight. `U` is fixed before `K`
and the constants, so their scope is uniform over periods and reference
matchings at the prescribed perturbation bounds. `M: ℕ+` is the source's
positive cutoff; `K` is fixed before `C, β₀`. -/
def InterfaceHeightCutoffTVStatement : Prop :=
  ∀ {C₀ : ℕ} (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)), TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ n : ℕ+, ∀ Θ₁ Θ₂ : ℕ+,
          ((((Θ₁ : ℕ) : ℝ) / ((n : ℕ) : ℝ),
            ((Θ₂ : ℕ) : ℝ) / ((n : ℕ) : ℝ)) ∈ K) →
          ∀ (hn : 3 ≤ (n : ℕ))
            (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
            (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂),
            ∀ M : ℕ+,
              IsProbabilityMeasure
                (interfacePerturbedBandHeightLaw U β hn φ hφ M) ∧
              IsProbabilityMeasure
                (interfacePerturbedRootedHeightLaw U β hn φ hφ) ∧
              InterfaceEventTotalVariationBound
                (interfacePerturbedBandHeightLaw U β hn φ hφ M)
                (interfacePerturbedRootedHeightLaw U β hn φ hφ)
                (C * min 1 (((((n : ℕ) : ℝ) ^ 2 +
                  ((n : ℕ) : ℝ) * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ))) /
                  (M : ℝ))))

/-- The actual four physical fields carried by a rooted bubble-free
interface. The three other fields are its successive deterministic sorting
images (Theorem 6.3 [`thm:interface-gff-complete`]). -/
noncomputable def interfacePhysicalHistoryOfRoot {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : InterfacePhysicalHistory :=
  ⟨I.1.1, TiltedIsing.Impl.Tetris.tetris 2 I.1.1,
    TiltedIsing.Impl.Tetris.tetris 1 (TiltedIsing.Impl.Tetris.tetris 2 I.1.1),
    TiltedIsing.Impl.Tetris.tetris 0
      (TiltedIsing.Impl.Tetris.tetris 1
        (TiltedIsing.Impl.Tetris.tetris 2 I.1.1))⟩

/-- The finite-volume physical history law on the actual rooted, unbounded
bubble-free interface carrier. Its weight is the contact-perturbed Ising
weight, and the observed tuple retains the interface and all three sorting
stages (Theorem 6.3 [`thm:interface-gff-complete`]). -/
noncomputable def interfacePhysicalHistoryRootLaw {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂) :
    Measure InterfacePhysicalHistory :=
  TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂))
    (interfacePerturbedPhysicalEnergy U β hn φ hφ)
    interfacePhysicalHistoryOfRoot β

/-- The unperturbed root law used before the contact API's source cutoff.
This keeps the full physical-history carrier while the finitely many small
periods are outside the theorem's asymptotic regime. -/
noncomputable def interfacePhysicalHistoryUnperturbedRootLaw
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) : Measure InterfacePhysicalHistory :=
  TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n Θ₁ Θ₂))
    (fun I => (TiltedIsing.isingEnergy n I.1.1 : ℝ))
    interfacePhysicalHistoryOfRoot β

/-- The finite-band physical history law. Every sample is an actual
periodic interface in the prescribed height band, and the observed tuple
is obtained from its canonical physical root, so the law does not depend
on an arbitrary slab witness (Theorem 6.3 [`thm:interface-gff-complete`]; eq. (6.31) [`eq:interface-height-cutoff-tv`]). -/
noncomputable def interfacePhysicalHistoryBandLaw {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂)
    (M : ℕ) : Measure InterfacePhysicalHistory := by
  classical
  let S : Set (Cube → Bool) :=
    {σ | σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ}
  exact TiltedIsing.gibbsLaw S
    (fun σ => if hσ : σ ∈ S then
      interfacePerturbedPhysicalEnergy U β hn φ hφ
        (physicalInterfaceRootOf (physicalInterfaceBandInclusion
          ⟨⟨σ, hσ.1⟩, hσ.2⟩)) else 0)
    (fun σ => if hσ : σ ∈ S then
      interfacePhysicalHistoryOfRoot
        (physicalInterfaceRootOf (physicalInterfaceBandInclusion
          ⟨⟨σ, hσ.1⟩, hσ.2⟩))
      else ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩) β

/-- The actual law sequences used by the full Interface history-limit
statement. For all sufficiently large periods they are the perturbed
rooted law and its finite-band restriction; the unperturbed finite-period
branch is only used before the source contact-sector convention applies. -/
noncomputable def interfacePhysicalHistoryLawSequence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ)
    (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) : Measure InterfacePhysicalHistory := by
  classical
  exact if hn : 3 ≤ (n : ℕ) then
    interfacePhysicalHistoryRootLaw U β hn
      (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
      (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2)
  else interfacePhysicalHistoryUnperturbedRootLaw
    (n := n) (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) β

/-- The actual finite-height restriction sequence for the full Interface
history limit. Each cutoff-period law is the Gibbs law on the finite-band
physical configuration carrier with all four decoded histories observed. -/
noncomputable def interfacePhysicalHistoryBandLawSequence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ)
    (Θ : ℕ+ → ℕ+ × ℕ+) (M : ℕ+ → ℕ) (n : ℕ+) :
    Measure InterfacePhysicalHistory := by
  classical
  exact if hn : 3 ≤ (n : ℕ) then
    interfacePhysicalHistoryBandLaw U β hn
      (interfaceCanonicalReference n (Θ n).1 (Θ n).2)
      (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2) (M n)
  else interfacePhysicalHistoryUnperturbedRootLaw
    (n := n) (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) β

/-- The finite-volume physical history law rooted by `φ(0) = 0`: the law sequence above (rooted by
`S(0) = (T₃ I)(0) = 0`, `physicalInterfaceRootHeight`) pushed forward by the physical shift
`interfacePhysicalHistoryShift 0`, which is the common vertical rerooting by the reference height
`φ(0)` (Theorem 6.3 [`thm:interface-gff-complete`]: the histories `(I,S,H,φ)` rooted by `φ(0) = 0`; Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]: the interface law is first rooted by `S(0)=0`; Lemma 6.15 [`lem:physical-reconstruction`]: the physical laws are
rooted by the common lift `φ(0)=0`; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`]: the original interface
rooting is recovered by rerooting with the decoded integer `S(0)`). The
unrerooted sequence cannot converge locally to a law rooted by `φ(0) = 0`. -/
noncomputable def interfaceReferenceRootedHistoryLawSequence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) :
    Measure InterfacePhysicalHistory :=
  (interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n).map (interfacePhysicalHistoryShift 0)

/-- The same for the finite-height restrictions. -/
noncomputable def interfaceReferenceRootedHistoryBandLawSequence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (M : ℕ+ → ℕ) (n : ℕ+) :
    Measure InterfacePhysicalHistory :=
  (interfacePhysicalHistoryBandLawSequence U β θ₁ θ₂ Θ M n).map (interfacePhysicalHistoryShift 0)

/-- Joint finite-volume law families on the joint-limit carrier: the type of the parameter `P` of the
decoding and reconstruction contracts (a schema until the finite-volume encoder is defined). -/
abbrev InterfaceJointLawFamily :=
  ∀ {C₀ : ℕ}, (U : InterfacePerturbation C₀) → ℝ → ℝ → ℝ → (ℕ+ → ℕ+ × ℕ+) → ℕ+ →
    ProbabilityMeasure InterfaceJointLimitConfiguration

/-- Source histories are rooted by the reference height `φ(0)=0`. -/
def InterfacePhysicalHistoryRooted (h : InterfacePhysicalHistory) : Prop :=
  TiltedIsing.columnHeight h.reference (0, 0) = 0

/-- Both phases have star-connected paths to their respective infinite
vertical ends, as stated in Theorem 6.3 [`thm:interface-gff-complete`]. -/
def InterfaceTwoPhaseInfiniteEnds (I : Cube → Bool) : Prop :=
  ∀ c : Cube, ∃ γ : ℕ → Cube,
    γ 0 = c ∧
    (∀ k, StarAdj (γ k) (γ (k + 1))) ∧
    (∀ k, I (γ k) = I c) ∧
    (if I c then
      Tendsto (fun k => (γ k).2.2) atTop atBot
    else Tendsto (fun k => (γ k).2.2) atTop atTop)

/-- The three deterministic sorting identities in the source complete
theorem, Theorem 6.3 [`thm:interface-gff-complete`]. -/
def InterfacePhysicalHistoryValid (h : InterfacePhysicalHistory) : Prop :=
  TiltedIsing.Impl.Tetris.tetris 2 h.interface = h.sorting ∧
    TiltedIsing.Impl.Tetris.tetris 1 h.sorting = h.middle ∧
    TiltedIsing.Impl.Tetris.tetris 0 h.middle = h.reference

/-- Local convergence of physical histories on every finite cube window. -/
def InterfacePhysicalHistoryConvergesLocally
    (P : ℕ+ → Measure InterfacePhysicalHistory)
    (μ : Measure InterfacePhysicalHistory) : Prop :=
  ∀ (A : Finset Cube) (η : Cube → Bool × Bool × Bool × Bool),
    Tendsto (fun n => P n (interfacePhysicalHistoryCylinder A η)) atTop
      (𝓝 (μ (interfacePhysicalHistoryCylinder A η)))

/-- The sorting identities of the source theorem with the domain condition of the Tetris maps:
`T₃ I = S`, `T₂ S = H`, `T₁ H = φ` presuppose that each map is defined on its argument, i.e. that
the fibers in the corresponding direction have ends (Definition 2.1 [`def:tetris-charge`]; Theorem 6.3 [`thm:interface-gff-complete`]; Proposition 6.19 [`prop:physical-interface-law`]). The
bare identities `InterfacePhysicalHistoryValid` do not assert the ends: the Lean `tetris` is a total
extension and a fiber without ends has charge `0 - 0`. -/
def InterfacePhysicalHistorySourceValid (h : InterfacePhysicalHistory) : Prop :=
  InterfacePhysicalHistoryValid h ∧ InterfacePhysicalHistoryFiberEnds h

/-- The base datum field of a plane lozenge tiling `M`: the orientation `M.val (blackVertex x)` of
the reference lozenge anchored at each site `x`. This is the base coordinate of the joint carrier;
it determines `M` (every dimer has a black endpoint) and, unlike the rooted diagonal height, it is
translation covariant under pure reindexing of sites. -/
def interfaceBlackOrientationField (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    ℤ × ℤ → InterfaceJointLimitBase :=
  fun x => M.val (blackVertex x)

theorem measurable_interfaceBlackOrientationField :
    Measurable interfaceBlackOrientationField :=
  Measurable.of_eval fun x => (measurable_pi_apply (blackVertex x)).comp measurable_subtype_coe

/-- Identification of the decoded reference with the reference surface of the base tiling: under the horizontal-face-conditioned law, almost surely the base orientation field
`x.2` is the black-orientation field of a plane lozenge tiling `M`, and the column heights of the
decoded reference history are the Palm reference heights `physicalPalmReferenceHeight M` of `M` (the
reference surface rooted by the horizontal face at the origin, whence `φ(0) = 0`).  A constant
decoder does not satisfy this clause.  It is what identifies the first marginal of the reconstructed
coupling with `Palm.map physicalPalmReferenceHeight`. -/
def InterfaceDecoderReferenceSurface
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (decode : InterfaceJointLimitConfiguration → InterfacePhysicalHistory) : Prop :=
  ∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration)
      interfaceJointHorizontalFace),
    ∃ M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching,
      interfaceBlackOrientationField M = x.2 ∧
        ∀ v : ℤ × ℤ, TiltedIsing.columnHeight (decode x).reference v =
          physicalPalmReferenceHeight M v

/-- The decoding step of the source with its substantive clauses
(the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`]): a measurable decoder map from the joint configuration to the physical history
whose output, under the horizontal-face-conditioned law `μJ(· | A₃(o))`, satisfies the sorting
identities with the domain of the Tetris maps, the rooting `φ(0) = 0` and the two-phase ends, and
which is (a) locally determined by a finite diagonal patch, (a') identified with the reference
surface of the base tiling, (b) translation covariant (the
horizontal face over the physical column `v` is at the diagonal site
`(v₁ - φ(v), v₂ - φ(v))`, and decoding from there is the physical translation with rerooting) and
(c) in agreement with the finite-volume construction (the decoded finite-volume joint law reproduces
the finite-volume physical law `Q` on every cylinder, asymptotically). The finite-volume joint
laws `P` and physical laws `Q` are parameters (no encoder defining `P` is constructed here). The
previous contract `InterfaceJointPhysicalDecoderStatement` (a measurable map with only the
almost-sure identities, determination clause, and no relation to `P`) held for a constant
decoder and is removed. -/
def InterfaceJointPhysicalDecoderContent
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (Q : ℕ+ → Measure InterfacePhysicalHistory)
    (μJ : ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop :=
  ∃ decode : InterfaceJointLimitConfiguration → InterfacePhysicalHistory,
    Measurable decode ∧
    (∀ᵐ x ∂(ProbabilityTheory.cond (μJ : Measure InterfaceJointLimitConfiguration) interfaceJointHorizontalFace),
      InterfacePhysicalHistorySourceValid (decode x) ∧
      InterfacePhysicalHistoryRooted (decode x) ∧
      InterfaceTwoPhaseInfiniteEnds (decode x).interface) ∧
    InterfaceDecoderLocalDetermination μJ decode ∧
    InterfaceDecoderTranslationCovariant μJ decode ∧
    InterfaceDecoderReferenceSurface μJ decode ∧
    InterfaceDecoderFiniteVolumeAgreement P Q decode

/-- Stationarity under horizontal translations and ergodicity of the
physical-history law. -/
def InterfacePhysicalHistoryStationaryErgodic
    (μ : ProbabilityMeasure InterfacePhysicalHistory) : Prop :=
  (∀ v : ℤ × ℤ,
    MeasurePreserving (interfacePhysicalHistoryShift v) μ μ) ∧
  ∀ E : Set InterfacePhysicalHistory, MeasurableSet E →
    (∀ v : ℤ × ℤ, interfacePhysicalHistoryShift v ⁻¹' E = E) →
      (μ : Measure InterfacePhysicalHistory) E = 0 ∨
        (μ : Measure InterfacePhysicalHistory) E = 1

/-- The three mean-gradient clauses of Theorem 6.3 [`thm:interface-gff-complete`]. -/
def InterfacePhysicalHistoryMeanSlopes
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (θ₁ θ₂ : ℝ) : Prop :=
  ∀ j : Fin 3, ∀ i : Fin 2,
    Integrable
      (fun h : ℤ × ℤ → ℤ =>
        ((h (physicalSlopeBaseStep i) - h 0 : ℤ) : ℝ))
      ((μ.map (interfacePhysicalHistoryHeight j) :
        ProbabilityMeasure (ℤ × ℤ → ℤ)) : Measure (ℤ × ℤ → ℤ)) ∧
    (∫ h : ℤ × ℤ → ℤ,
      ((h (physicalSlopeBaseStep i) - h 0 : ℤ) : ℝ)
      ∂((μ.map (interfacePhysicalHistoryHeight j) :
        ProbabilityMeasure (ℤ × ℤ → ℤ)) : Measure (ℤ × ℤ → ℤ))) =
      -(if i.val = 0 then θ₁ else θ₂)

/-- The complete general-`U` theorem statement. `P∞` denotes the source's
rooted physical-history laws and `Pband` their finite-height restrictions;
the proposition contains the source conclusions over those actual law
families, rather than a height-only projection. The scaling limit of the
sorting height `S` is the physical form `(σ/ρ₃) GFF ∘ (L A⁻¹)` of
`eq:physical-gff-form` (eq. (6.2) [`eq:physical-gff-form`]), with `A = I - e αᵀ`,
`α = (ρ₁,ρ₂)`, `ρ = physicalFaceDensities θ₁ θ₂` the coordinate matrix of
`eq:physical-coordinate-matrix`, and `σ, L` the diagonal parameters.
Source: Theorem 6.3 [`thm:interface-gff-complete`].

The finite-volume histories are rooted by `φ(0) = 0`
(`interfaceReferenceRootedHistoryLawSequence`, Theorem 6.3 [`thm:interface-gff-complete`]), consistently with the limit
predicate `InterfacePhysicalHistoryRooted` and the rerooted shift; the almost-sure clause carries
the domain of the Tetris maps (`InterfacePhysicalHistorySourceValid`, Definition 2.1 [`def:tetris-charge`]; Proposition 6.19 [`prop:physical-interface-law`]); and the
decoded integer `S(x)` converges jointly with the history (`InterfaceDecodedIntegerJointConvergence`,
eq. (6.19) [`eq:palm-reference-slopes`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`]), which is what the rerooting by the decoded integer back to the
original interface rooting consumes. -/
def InterfaceGffCompleteStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
          ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
            ∃! μ : ProbabilityMeasure InterfacePhysicalHistory,
              InterfacePhysicalHistoryConvergesLocally
                (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n)
                (μ : Measure _) ∧
              InterfaceDecodedIntegerJointConvergence
                (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n)
                (μ : Measure _) ∧
              InterfacePhysicalHistoryStationaryErgodic μ ∧
              (∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory),
                InterfacePhysicalHistorySourceValid h ∧
                InterfacePhysicalHistoryRooted h ∧
                InterfaceTwoPhaseInfiniteEnds h.interface) ∧
              InterfacePhysicalHistoryMeanSlopes μ θ₁ θ₂ ∧
              ∃ (aU : ℝ) (AD Ld : Plane ≃ₗ[ℝ] Plane),
                InterfaceDiagonalGffStatement aU AD Ld
                  (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)) ∧
                (∃ A : Plane ≃ₗ[ℝ] Plane,
                  (∀ (x : Plane) (i : Fin 2), A x i = x i -
                    (physicalFaceDensities θ₁ θ₂ 0 * x 0 +
                      physicalFaceDensities θ₁ θ₂ 1 * x 1)) ∧
                  HasGFFScalingLimit
                    (μ.map (interfacePhysicalHistoryHeight 0))
                    (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|) /
                      physicalFaceDensities θ₁ θ₂ 2)
                    (A.symm.trans Ld)) ∧
                ∀ M : ℕ+ → ℕ,
                  Tendsto (fun n : ℕ+ => (M n : ℝ) /
                    ((n : ℕ) : ℝ) ^ 2) atTop atTop →
                  InterfacePhysicalHistoryConvergesLocally
                    (fun n => interfaceReferenceRootedHistoryBandLawSequence U β θ₁ θ₂ Θ M n)
                    (μ : Measure _)

/-- The base marginal of a joint limiting law: the law of the reference orientations. -/
noncomputable def interfaceJointBaseLaw
    (μ : ProbabilityMeasure InterfaceJointLimitConfiguration) :
    Measure (ℤ × ℤ → InterfaceJointLimitBase) :=
  (μ : Measure InterfaceJointLimitConfiguration).map Prod.snd

/-- The law of the reference orientations of a stationary lozenge law. -/
noncomputable def interfaceLozengeBaseLaw (L : StationaryErgodicLozengeLaw) :
    Measure (ℤ × ℤ → InterfaceJointLimitBase) :=
  L.measure.map interfaceBlackOrientationField

/-- The finite-window convergence predicate for a concrete sequence of joint laws on the product
carrier: for every surface window `A`, base window `C` and window value `s`, the window atom
converges (the countable discrete cylinder convention of Lemma 6.7 [`lem:joint-limit`];
the form of `jointLimitLocally`). -/
def InterfaceJointConvergesLocally
    (P : ℕ+ → Measure InterfaceJointLimitConfiguration)
    (μ : Measure InterfaceJointLimitConfiguration) : Prop :=
  ∀ (A C : Finset (ℤ × ℤ))
    (s : (A → InterfaceJointLimitSurface) × (C → InterfaceJointLimitBase)),
    Tendsto (fun n => jointLimitWindowLaw (P n) A C {s}) atTop
      (𝓝 (jointLimitWindowLaw μ A C {s}))

/-- Horizontal-face conditioning preserves the joint local limit, expressed on every finite-window
event. The positive limiting face probability is explicit so the conditional ratios are defined.
Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
def InterfaceJointHorizontalConditioningStatement
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration)
    (μ : ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop :=
  0 < (μ : Measure InterfaceJointLimitConfiguration).real interfaceJointHorizontalFace ∧
  Tendsto (fun n => (P n : Measure InterfaceJointLimitConfiguration).real
      interfaceJointHorizontalFace) atTop
    (𝓝 ((μ : Measure InterfaceJointLimitConfiguration).real
      interfaceJointHorizontalFace)) ∧
  ∀ (A C : Finset (ℤ × ℤ))
    (S : Set ((A → InterfaceJointLimitSurface) × (C → InterfaceJointLimitBase))),
    Tendsto
      (fun n =>
        (P n : Measure InterfaceJointLimitConfiguration).real
            (interfaceJointHorizontalFace ∩ jointLimitProjection A C ⁻¹' S) /
          (P n : Measure InterfaceJointLimitConfiguration).real
            interfaceJointHorizontalFace) atTop
      (𝓝 ((μ : Measure InterfaceJointLimitConfiguration).real
            (interfaceJointHorizontalFace ∩ jointLimitProjection A C ⁻¹' S) /
        (μ : Measure InterfaceJointLimitConfiguration).real
          interfaceJointHorizontalFace))

/-- Stationarity and mixing of the source's joint reference-and-group law under common horizontal
rerooting (reindexing of sites; the data are relative to the site, see `InterfaceJointCarrier`). The
mixing clause is over all measurable events of the product sigma-algebra. -/
def InterfaceJointStationaryMixing
    (μ : ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop :=
  (∀ v : ℤ × ℤ, MeasurePreserving (interfaceJointLimitShift v) μ μ) ∧
    ∀ E F : Set InterfaceJointLimitConfiguration,
      MeasurableSet E → MeasurableSet F →
        Tendsto (fun v : ℤ × ℤ =>
          (μ : Measure InterfaceJointLimitConfiguration).real
            (E ∩ interfaceJointLimitShift v ⁻¹' F)) cofinite
          (𝓝 ((μ : Measure InterfaceJointLimitConfiguration).real E *
            (μ : Measure InterfaceJointLimitConfiguration).real F))

/-- Every limiting group is finite and planar (Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): almost surely no surface datum is the exceptional value `none`. -/
def InterfaceJointGroupsFinitePlanar
    (μ : ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop :=
  ∀ᵐ config ∂(μ : Measure InterfaceJointLimitConfiguration), ∀ x, (config.1 x).isSome

/-- Joint-limit contract for a concrete sequence `P` of the actual finite-volume diagonal/group
laws, on the product carrier with the cylinder sigma-algebra. It keeps the entire finite
geometric group and transition-height data in the window atoms and states the limiting groups'
finiteness and planarity as an almost-sure assertion about the limit. Source:
Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the law sequence is the perturbed
tiling and group law described there. -/
def InterfaceJointDiagonalLimitStatement
    (P : ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop :=
  ∃! μ : ProbabilityMeasure InterfaceJointLimitConfiguration,
    InterfaceJointConvergesLocally (fun n => (P n : Measure _)) (μ : Measure _) ∧
      InterfaceJointStationaryMixing μ ∧
      InterfaceJointHorizontalConditioningStatement P μ ∧
      InterfaceJointGroupsFinitePlanar μ

/-- The exact one-third-stage-defect assertion in
`thm:interface-gff-complete#unique-third-stage-defect`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
def InterfaceUniqueThirdStageDefectStatement : Prop :=
  ∀ (reference construction : Cube → Bool) (x : PhysicalColumn)
    (F G : ThirdStageGroupValue reference construction),
    thirdStageComponentContains
      (thirdStageChangedColumns reference construction) F.component x →
    thirdStageComponentContains
      (thirdStageChangedColumns reference construction) G.component x →
    F.component = G.component

/-- The exact finite-volume agreement child of the proof of Theorem 6.3 [`thm:interface-gff-complete`],
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
def InterfaceDecodingFiniteVolumeAgreementStatement : Prop :=
  ∀ reference construction : Cube → Bool,
    ∀ P : SpecifiedInterfacePatch reference construction,
      ∀ c, c ∈ P.cubes →
        decodeSpecifiedInterfaceCube reference construction P.groupValues c =
          construction c

/-- The local decoder proves uniqueness of the third-stage defect at
a fixed physical column (source child §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceDecoding_uniqueThirdStageDefect_node :
    InterfaceUniqueThirdStageDefectStatement := by
  intro reference construction x F G hF hG
  exact TiltedIsing.Impl.Interface.interfaceDecoding_uniqueThirdStageDefect
    reference construction x F G hF hG

/-- The decoding step in the proof of Theorem 6.3 [`thm:interface-gff-complete`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) for the joint-law family `P`: the
premises are the outputs of Corollary 6.14 [`cor:history-joint-diagonal`] (local convergence,
stationarity and mixing, finiteness and planarity of every limiting group) and the conclusion is the
decoder with its substantive clauses, `InterfaceJointPhysicalDecoderContent`, relative to the actual
finite-volume joint laws `P` and the actual `φ`-rooted finite-volume physical laws. The previous
version asserted only a measurable map with almost-sure identities and held for every `P`. The family `P` is a parameter (schema)
until the finite-volume encoder is defined; the separately proved uniqueness and finite-volume
agreement children have their own node declarations below. The premise
`InterfaceJointHorizontalConditioningStatement` supplies `0 < μJ(A₃(o))` and the
convergence of the conditioned laws, so that the almost-sure clauses under `μJ(· | A₃(o))` are not
vacuous: the horizontal-face event is a cylinder event of probability tending to `ρ₃ > 0`
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). It implies the large-`β` form `InterfaceDecodingStatementLargeBeta`
(`interfaceDecodingStatementLargeBeta_of_all`). -/
def InterfaceDecodingStatement (P : InterfaceJointLawFamily) : Prop :=
  ∀ {C₀ : ℕ} (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ), 0 < β → 0 < θ₁ → 0 < θ₂ →
    ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (P U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        InterfaceJointGroupsFinitePlanar μJ →
        InterfaceJointHorizontalConditioningStatement
          (fun n => P U β θ₁ θ₂ Θ n) μJ →
        InterfaceJointPhysicalDecoderContent (fun n => P U β θ₁ θ₂ Θ n)
          (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) μJ

/-- The decoding step at SUFFICIENTLY LARGE `β`: the source's decoding
(the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) is applied to the joint limit of
Corollary 6.14 [`cor:history-joint-diagonal`], which exists for `β` large; the threshold depends on the
perturbation `U` and the compact slope range `K` and is chosen before `β`, the slopes and the winding
sequence, exactly as in `InterfaceCoefficientRgApplicationStatement` (Theorem 6.3 [`thm:interface-gff-complete`], "the slopes
lie in a compact subset of `(0,∞)²`", §6.4 [`sec:sos-physical-limit`]: "sufficiently large `β`").  The body is that of
`InterfaceDecodingStatement`, which quantified over every `β > 0` and is strictly stronger (see
`interfaceDecodingStatementLargeBeta_of_all`). -/
def InterfaceDecodingStatementLargeBeta (P : InterfaceJointLawFamily) : Prop :=
  ∀ {C₀ : ℕ} (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (P U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        InterfaceJointGroupsFinitePlanar μJ →
        InterfaceJointHorizontalConditioningStatement
          (fun n => P U β θ₁ θ₂ Θ n) μJ →
        InterfaceJointPhysicalDecoderContent (fun n => P U β θ₁ θ₂ Θ n)
          (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) μJ

/-- The all-`β` decoding statement implies the large-`β` one (take `β₀ = 1`; the positivity of the
slopes comes from `CompactPositiveSlopes`). -/
theorem interfaceDecodingStatementLargeBeta_of_all (P : InterfaceJointLawFamily)
    (h : InterfaceDecodingStatement P) : InterfaceDecodingStatementLargeBeta P := by
  intro C₀ U K hK
  refine ⟨1, one_pos, fun β hβ θ₁ θ₂ hθ Θ hΘ => ?_⟩
  exact h U β θ₁ θ₂ (lt_of_lt_of_le one_pos hβ) (hK.2 _ hθ).1 (hK.2 _ hθ).2 Θ hΘ

/-- The physical-reconstruction application downstream of decoding, in the COMMON LIFT. It records
the Palm reference height `φ` (rooted by `φ(0)=0`), the stationary ergodic finite-second-moment
displacement `R = 𝔥 - φ` of the common-lift coupling `Q` (so `𝔥 = φ + R` has `𝔥(0) = R(0)`), the
integrability of the self-rooted heights, and the local convergence of the original `S(0)=0`-rooted
interface height laws to the SELF-ROOTING `Q.map (h ↦ h - h(0))` of the common-lift second marginal
(Lemma 6.15 [`lem:physical-reconstruction`]: "a further vertical rerooting by a decoded integer
preserves local convergence to the correspondingly rerooted limit"; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`]).
Source: `lem:physical-reconstruction` and `prop:physical-interface-law`, Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], and Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`] (the displacement is stationary
in the common lift). The previous version asserted `Q.map Prod.snd = μ` with `μ` the `S(0)=0`-rooted
limit; since both `φ(0) = 0` and `μ(0) = 0` almost surely, the displacement vanishes identically and
`μ = μφ`. Its decoder input is the substantive
`InterfaceJointPhysicalDecoderContent` and its two compiled child facts are explicit so the
dependency path is visible. -/
def InterfacePhysicalReconstructionStatement (P : InterfaceJointLawFamily) : Prop :=
  ∀ {C₀ : ℕ} (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ), 0 < β → 0 < θ₁ → 0 < θ₂ →
    ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (P U β θ₁ θ₂ Θ n : Measure _)) (μJ : Measure _) →
        InterfaceJointStationaryMixing μJ →
        InterfaceJointGroupsFinitePlanar μJ →
        InterfaceJointHorizontalConditioningStatement
          (fun n => P U β θ₁ θ₂ Θ n) μJ →
        InterfaceJointPhysicalDecoderContent (fun n => P U β θ₁ θ₂ Θ n)
          (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) μJ →
        InterfaceUniqueThirdStageDefectStatement →
        InterfaceDecodingFiniteVolumeAgreementStatement →
        ∀ L : StationaryErgodicLozengeLaw, HmsosMixingLozengeLaw L →
          interfaceJointBaseLaw μJ = interfaceLozengeBaseLaw L →
          ∃ μφ : ProbabilityMeasure (ℤ × ℤ → ℤ),
            (μφ : Measure _) =
              (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight ∧
            ∃ Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)),
              ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst) =
                (μφ : Measure (ℤ × ℤ → ℤ)) ∧
              (∀ i : Fin 2,
                Integrable (fun φ : ℤ × ℤ → ℤ =>
                  ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
                    (μφ : Measure _) ∧
                (∫ φ : ℤ × ℤ → ℤ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
                    ∂(μφ : Measure _)) =
                  -lozengeOrientationDensity L i.castSucc /
                    lozengeOrientationDensity L 2) ∧
              HmsosStationaryErgodicDisplacement
                ((Q : Measure _).map hmsosTransferDisplacement) ∧
              Integrable
                (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
                (Q : Measure _) ∧
              (∀ x : ℤ × ℤ,
                Integrable (fun h : ℤ × ℤ → ℤ => (h x : ℝ))
                  ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map
                    hmsosPhysicalRootedHeight)) ∧
              ConvergesLocally
                (fun n => interfaceCanonicalRootedHeightLawSequence U β Θ n)
                (Q.map hmsosPhysicalRootedHeight)

/-- A scale at which the actual rooted interface partition is finite in
every physical sector. This names the torus-scale availability clause in
the Interface coefficient-RG application. -/
abbrev InterfaceCoefficientRgScale {C₀ : ℕ}
    (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀) (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) : Prop :=
  ∀ (hn : 3 ≤ (n : ℕ)) (φ : TiltedIsing.Impl.Lozenge.TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ TiltedIsing.Impl.Lozenge.gammaCompatible n Θ₁ Θ₂),
      physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤

/-- The Interface coefficient-RG application, modeled on the boundary
`SosCoefficientRgApplicationStatement`. The law sequence is indexed by the
actual perturbation, temperature, slope, and winding sequence, with the full
joint group and transition carrier. Both frozen external inputs are explicit.
The torus threshold is selected after β and K. The output is the source
Theorem 5.1 [`thm:coefficient-rg`]. -/
def InterfaceCoefficientRgApplicationStatement
    (P : ∀ {C₀ : ℕ},
      (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀) →
      ℝ → ℝ → ℝ → (ℕ+ → ℕ+ × ℕ+) →
      ℕ+ → ProbabilityMeasure InterfaceJointLimitConfiguration) : Prop :=
  ∀ {C₀ : ℕ} (U : TiltedIsing.Impl.Interface.InterfacePerturbation C₀),
    (_ : TiltedIsing.Impl.Dimers.HoneycombTorusParitySignInput) →
    (_ : TiltedIsing.Impl.Dimers.WeightedBulkLocalStatisticsInput) →
    ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        (∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
          Nonempty (InterfaceCoefficientRgScale U β n Θ₁ Θ₂)) ∧
        ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
          ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
            ∃! μ : ProbabilityMeasure InterfaceJointLimitConfiguration,
              InterfaceJointConvergesLocally
                (fun n => (P U β θ₁ θ₂ Θ n : Measure _)) (μ : Measure _) ∧
              InterfaceJointStationaryMixing μ ∧
              InterfaceJointHorizontalConditioningStatement
                (P U β θ₁ θ₂ Θ) μ ∧
              InterfaceJointGroupsFinitePlanar μ ∧
              (∀ i : Fin 3,
                (μ : Measure InterfaceJointLimitConfiguration)
                  {config | config.2 0 = i} =
                    ENNReal.ofReal (physicalFaceDensities θ₁ θ₂ i)) ∧
              ∃ L : StationaryErgodicLozengeLaw,
                HmsosMixingLozengeLaw L ∧
                (∀ i : Fin 3,
                  lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
                interfaceJointBaseLaw μ = interfaceLozengeBaseLaw L ∧
                ∃ (aU : ℝ) (AD Ld : Plane ≃ₗ[ℝ] Plane),
                  InterfaceDiagonalGffStatement aU AD Ld
                    (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)) ∧
                  Nonempty (SosBulkSourceResponseData L) ∧
                  HmsosDiagonalCovarianceParameters
                    (hmsosDiagonalHeightLaw L) aU AD Ld ∧
                  HmsosDiagonalHeightSecondMoment L ∧
                  HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
                    (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)) Ld 1

/-- A form of the physical-height transfer step, Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`], including both the Palm reference transfer and its
common-lift version. It is `HmsosPhysicalHeightTransferStatement`, which has weaker Sobolev
thresholds than Proposition 6.6 and assumes in addition mixing of the diagonal law. The provider is
the model-generic contract. -/
abbrev InterfacePhysicalHeightTransferStatement :=
  HmsosPhysicalHeightTransferStatement

/-- Literature inputs needed by the coefficient-RG application.
These remain explicit external hypotheses; they are not folded into a source
theorem statement. -/
def InterfaceR1Inputs : Prop :=
  TiltedIsing.Impl.Dimers.HoneycombTorusParitySignInput ∧
    TiltedIsing.Impl.Dimers.WeightedBulkLocalStatisticsInput

/-- `thm:interface-gff-complete#u-zero-specialization`, the proof of Theorem 6.3 [`thm:interface-gff-complete`],
written as the exact frozen theorem-form conclusion. This is a source-node
contract and is not itself a proof of that specialization. -/
def InterfaceUZeroSpecializationStatement : Prop :=
  ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
    ∀ (Θ : ℕ+ → ℕ+ × ℕ+), IsAdmissibleWinding θ₁ θ₂ Θ →
      ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
        ∀ M : ℕ+ → ℕ,
          Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
            ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
              ConvergesLocally
                (fun n ↦ TiltedIsing.interfaceLaw β n (Θ n).1 (Θ n).2 (M n)) μ ∧
              (∀ x : ℤ × ℤ,
                Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure _)) ∧
              ∃ s : ℝ, 0 < s ∧
                ∃ L : Plane ≃ₗ[ℝ] Plane, HasGFFScalingLimit μ s L

/-- The finite-patch portion of the exact decoding contract is already
proved by the read-only Interface decoding provider. -/
theorem interfaceDecodingFiniteVolumeAgreement_node :
    InterfaceDecodingFiniteVolumeAgreementStatement := by
  intro reference construction P c hc
  exact TiltedIsing.Impl.Interface.interfaceDecoding_finiteVolumeAgreement
    reference construction P c hc

end TiltedIsing.Impl.Transfer

end
