-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeEmbeddedSupport
public import TiltedIsing.Impl.Probability.JointDiagonalCorollary
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeEncoder

/-! # Encoding for the interface kernel-law target

Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the base coordinate is
an orientation of the reference tiling; the surface coordinate is the
site-relative record of complete groups. The finite patch is a square about
the origin. `Good` expresses that the observed sites lie in the inner half
of the radius-r window. The planar condition is the absence of the nonplanar
marker in the surface coordinate. `interfaceKernelLawK` selects the physical
restricted law of an embedded realization of the patch, with empty planar
data for unrealizable patches; `interfaceKernelLawKt` selects at period `n`.
The equality of physical laws across realizations and the almost-sure
realizability of sampled finite-volume patches are the two fields of
`KernelLawObservationInputs`. They are not proved here. The three consumer
binder types are `interfaceKernelLaw_isMarkovKernel`,
`interfaceKernelLaw_hlift_of_inputs`, and `interfaceKernelLaw_hKplanar`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped Classical

/-- Local orientation data used by the joint encoder. -/
abbrev InterfaceKernelLawV := InterfaceJointLimitBase

/-- Site-relative group data used by the joint encoder. -/
abbrev InterfaceKernelLawW := InterfaceJointLimitSurface

/-- A finite square of orientation coordinates around the window. The margin
is supplied explicitly because it depends on the fixed inverse temperature. -/
def interfaceKernelLawPatch (margin : ℕ) (_A : Finset (ℤ × ℤ)) (r : ℕ) :
    Finset (ℤ × ℤ) :=
  (Finset.Icc (-(↑(r + margin) : ℤ)) (↑(r + margin) : ℤ)).product
    (Finset.Icc (-(↑(r + margin) : ℤ)) (↑(r + margin) : ℤ))

/-- The observation set lies within the inner half of the window. -/
def interfaceKernelLawGood (A : Finset (ℤ × ℤ)) (r : ℕ) : Prop :=
  ∀ x ∈ A, 2 * (|x.1| + |x.2|) ≤ (r : ℤ)

/-- A surface datum records finite planar groups. -/
def interfaceKernelLawPlanar (w : InterfaceKernelLawW) : Prop := w.isSome

/-- Every finite observation window eventually lies in the inner half. -/
theorem interfaceKernelLawGood_eventually (A : Finset (ℤ × ℤ)) :
    ∀ᶠ r in Filter.atTop, interfaceKernelLawGood A r := by
  classical
  have h : ∀ x : A, ∀ᶠ r : ℕ in Filter.atTop,
      2 * (|x.1.1| + |x.1.2|) ≤ (r : ℤ) := by
    intro x
    filter_upwards [Filter.eventually_ge_atTop (Int.toNat (2 * (|x.1.1| + |x.1.2|)))] with r hr
    exact Int.toNat_le.mp hr
  have hh := Filter.eventually_all.mpr h
  filter_upwards [hh] with r hr x hx
  exact hr ⟨x, hx⟩

/-- A physical realization of an encoded patch on an embedded ball. The finite-sum
condition is carried by the realization, so its restricted law is well-defined. -/
structure InterfaceKernelLawRealization {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ)
    (b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV) where
  n : ℕ+
  a : ℕ+
  c : ℕ+
  hn : 3 ≤ (n : ℕ)
  M : RootingVolumeTorusTiling n a c
  patch_eq : (interfaceKernelLawPatch margin A r).restrict (interfaceJointBaseField M) = b
  hA : ∀ x ∈ A, hexL1 x (⌊(0 : DiagonalPoint).1⌋, ⌊(0 : DiagonalPoint).2⌋) ≤
    ⌈3 * (r : ℝ)⌉ + 5
  hsmall : 2 * (⌈3 * (r : ℝ)⌉ + 5) < (n : ℤ)
  finite_sum : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
    U β hn M.1 M.2
    (interfacePerturbedRetainClosedContactInWindow U hn M.1 M.2 (interfaceReferenceSurface M)
      (sosTriangleBall n a c (flatTorusProjection n a c 0) r))
    (interfacePerturbedWindowFaces (interfaceReferenceSurface M)
      (sosTriangleBall n a c (flatTorusProjection n a c 0) r)) ≠ ⊤

/-- Restricted physical group law associated with an embedded realization. -/
noncomputable def interfaceKernelLawRealizationLaw {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q : InterfaceKernelLawRealization U β margin A r b) : PMF (A → InterfaceKernelLawW) :=
  interfaceKernelLawRestrictedSites U β q.hn q.M
    (interfacePerturbedRetainClosedContactInWindow U q.hn q.M.1 q.M.2 (interfaceReferenceSurface q.M)
      (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
    (interfaceWitnessEnlargement U β q.M)
    (interfacePerturbedWindowFaces (interfaceReferenceSurface q.M)
      (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
    (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q.n q.a q.c) (blackVertex x))))
    q.finite_sum A

/-- Embedded physical realizations produce planar observations. -/
theorem interfaceKernelLawRealizationLaw_planar {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q : InterfaceKernelLawRealization U β margin A r b) :
    ∀ᵐ s ∂(interfaceKernelLawRealizationLaw q).toMeasure, ∀ x : A, interfaceKernelLawPlanar (s x) := by
  exact interfaceKernelLawRestrictedSites_planar_of_ball U β q.hn q.M _ _ _ 0 r q.finite_sum A q.hA q.hsmall

/-- The selected physical law on a realizable patch; unrealized patches carry
an empty planar observation. -/
noncomputable def interfaceKernelLawMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ)
    (b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV) : Measure (A → InterfaceKernelLawW) :=
  if h : Nonempty (InterfaceKernelLawRealization U β margin A r b) then
    (interfaceKernelLawRealizationLaw (Classical.choice h)).toMeasure
  else Measure.dirac (fun _ => some ∅)

/-- The finite-volume law selects a realization with the prescribed period. -/
noncomputable def interfaceKernelLawFiniteMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) (n : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ)
    (b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV) : Measure (A → InterfaceKernelLawW) :=
  if h : ∃ q : InterfaceKernelLawRealization U β margin A r b, (q.n : ℕ) = n then
    (interfaceKernelLawRealizationLaw h.choose).toMeasure
  else Measure.dirac (fun _ => some ∅)

/-- Patch-indexed selected restricted law. -/
noncomputable def interfaceKernelLawK {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ) :
    Kernel (interfaceKernelLawPatch margin A r → InterfaceKernelLawV) (A → InterfaceKernelLawW) :=
  Kernel.ofFunOfCountable (interfaceKernelLawMeasure U β margin A r)

/-- Patch-indexed restricted law at period `n`. -/
noncomputable def interfaceKernelLawKt {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin n : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ) :
    Kernel (interfaceKernelLawPatch margin A r → InterfaceKernelLawV) (A → InterfaceKernelLawW) :=
  Kernel.ofFunOfCountable (interfaceKernelLawFiniteMeasure U β margin n A r)

/-- Remaining physical comparisons: equality of restricted observations for
realizations of a common patch, and finite-volume realizability on sampled patches. -/
structure KernelLawObservationInputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) (P : ℕ → Measure InterfaceJointLimitConfiguration) : Prop where
  comparison : ∀ A r (b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV)
    (q q' : InterfaceKernelLawRealization U β margin A r b),
    interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q'
  realizable : ∀ A r, interfaceKernelLawGood A r → ∀ᶠ n in Filter.atTop,
    ∀ᵐ p ∂P n, ∃ q : InterfaceKernelLawRealization U β margin A r
      ((interfaceKernelLawPatch margin A r).restrict p.2), (q.n : ℕ) = n

/-- The selected patch law is a Markov kernel. -/
theorem interfaceKernelLaw_isMarkovKernel {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) : ∀ A r, IsMarkovKernel (interfaceKernelLawK U β margin A r) := by
  intro A r
  constructor
  intro b
  change IsProbabilityMeasure (interfaceKernelLawMeasure U β margin A r b)
  unfold interfaceKernelLawMeasure
  split_ifs <;> infer_instance

/-- Comparison of actual realizations yields the consumer's kernel-law equality. -/
theorem interfaceKernelLaw_hlift_of_inputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) (P : ℕ → Measure InterfaceJointLimitConfiguration)
    (h : KernelLawObservationInputs U β margin P) :
    ∀ A r, interfaceKernelLawGood A r → ∀ᶠ n in Filter.atTop,
      ∀ᵐ p ∂P n, interfaceKernelLawKt U β margin n A r
        ((interfaceKernelLawPatch margin A r).restrict p.2) =
      interfaceKernelLawK U β margin A r ((interfaceKernelLawPatch margin A r).restrict p.2) := by
  intro A r hg
  filter_upwards [h.realizable A r hg] with n hn
  filter_upwards [hn] with p hp
  change interfaceKernelLawFiniteMeasure U β margin n A r _ = interfaceKernelLawMeasure U β margin A r _
  unfold interfaceKernelLawFiniteMeasure interfaceKernelLawMeasure
  rw [dite_eq_left hp, dite_eq_left ⟨hp.choose⟩]
  rw [h.comparison A r _ hp.choose (Classical.choice ⟨hp.choose⟩)]

/-- Every value of the selected patch law is supported on planar groups. -/
theorem interfaceKernelLaw_hKplanar {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (margin : ℕ) : ∀ A r, interfaceKernelLawGood A r →
      ∀ b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV,
      ∀ᵐ s ∂(interfaceKernelLawK U β margin A r b), ∀ x : A, interfaceKernelLawPlanar (s x) := by
  intro A r _ b
  change ∀ᵐ s ∂(interfaceKernelLawMeasure U β margin A r b), ∀ x : A, interfaceKernelLawPlanar (s x)
  unfold interfaceKernelLawMeasure
  split_ifs with h
  · exact interfaceKernelLawRealizationLaw_planar (Classical.choice h)
  · simp [interfaceKernelLawPlanar]

end TiltedIsing.Impl.Interface
