-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalCutoffAssembly
public import TiltedIsing.Impl.Ising.GasRepresentationProof
public import TiltedIsing.Impl.Ising.ContourKernelCarrier
import Mathlib.Tactic

/-! # The finite-cylinder interface/spin-window law

This module supplies the missing joint observation in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. The configuration is erased, its interface is rooted by
the third-sorting-stage height at the window column, and the spin field is shifted by the same
vertical amount before restriction to the window.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory TiltedIsing
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris

/-- The finite rooted interface/spin-window observation carrier. -/
abbrev IsingRootedSpinWindow (n Θ₁ Θ₂ : ℕ+) (A : Finset Cube) :=
  PhysicalInterfaceRoot n Θ₁ Θ₂ × (A → Bool)

/-- The vertical displacement that roots an erased interface at the origin of the window.
The shift is the negative third-stage column height, as in Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
@[expose] def isingJointCutoffWindowRerootShift {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) : ℤ :=
  -physicalInterfaceRootHeight
    (physicalInterfaceBandInclusion (erasureInterfaceOfConfig n Θ₁ Θ₂ M σ))

/-- The measurable observation of one finite-cylinder Ising configuration: erase and root the
interface, and apply the same vertical rerooting to the queried spin window. -/
@[expose] def isingJointCutoffWindowObserve {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (A : Finset Cube) (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    IsingRootedSpinWindow n Θ₁ Θ₂ A :=
  (isingCutoffRootOf σ,
    A.restrict (interfaceVerticalTranslate σ.1 (isingJointCutoffWindowRerootShift σ)))

/-- The finite-volume Gibbs law on configurations, before erasure or rooting. -/
@[expose] def isingFiniteCylinderConfigGibbsLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Measure (TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :=
  TiltedIsing.gibbsLaw Set.univ (fun σ => (TiltedIsing.isingEnergy n σ.1 : ℝ)) id β

/-- The finite-cylinder joint law on the rooted erased interface and the vertically rerooted
spin window. It is the image of the finite-volume Gibbs law under the source observation map
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
@[expose] def isingFiniteCylinderJointWindowLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (A : Finset Cube) : Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A) :=
  (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M).map (isingJointCutoffWindowObserve A)

/-- Relative one-sheet Gibbs weight in the fiber over a fixed erased interface. -/
@[expose] def isingOneSheetFiberRelativeWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) : ℝ :=
  Real.exp (-β * ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
    (TiltedIsing.isingEnergy n I.1.1 : ℝ)))

/-- The compatible contour-family Boltzmann weight in the same fiber. -/
@[expose] def isingInterfaceContourFamilyWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I) : ℝ :=
  ∏ γ ∈ F.1, contourActivity n Θ₁ Θ₂ M β γ

/-- The one-sheet conditional law observed jointly with its rooted interface. -/
@[expose] def isingOneSheetFiberJointWindowLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) (A : Finset Cube) :
    Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A) :=
  isingLawOfWeights (isingOneSheetFiberRelativeWeight β n Θ₁ Θ₂ M I)
    (fun σ =>
      (physicalInterfaceRootOf (physicalInterfaceBandInclusion I),
        A.restrict (interfaceVerticalTranslate σ.1.1
          (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion I)))))

/-- The contour-family window law in the same rooted frame. -/
@[expose] def isingInterfaceContourFamilyJointWindowLaw (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) (A : Finset Cube) :
    Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A) :=
  isingLawOfWeights (isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M I)
    (fun F =>
      (physicalInterfaceRootOf (physicalInterfaceBandInclusion I),
        A.restrict (interfaceVerticalTranslate
          (contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)
          (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion I)))))

/-- The finite cylinder Gibbs law conditioned on the one-sheet event, observed jointly with the
rooted interface and rerooted spin window. Its unnormalized atoms are the finite-volume Gibbs
weights restricted to the one-sheet subtype. -/
@[expose] def isingOneSheetCylinderJointWindowLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (A : Finset Cube) : Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A) :=
  isingLawOfWeights
    (fun σ : IsingOneSheetConfig n Θ₁ Θ₂ M =>
      Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)))
    (fun σ => isingJointCutoffWindowObserve A σ.1)

/-- The annealed contour-family representation of the one-sheet joint law. The family is
weighted by its finite-gas activity and the reference interface by its Ising area energy. -/
@[expose] def isingContourFamilyCylinderJointWindowLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (A : Finset Cube) : Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A) :=
  isingLawOfWeights
    (fun p : Σ I : ErasureInterface n Θ₁ Θ₂ M,
        InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I =>
      Real.exp (-β * (TiltedIsing.isingEnergy n p.1.1 : ℝ)) *
        isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M p.1 p.2)
    (fun p =>
      (physicalInterfaceRootOf (physicalInterfaceBandInclusion p.1),
        A.restrict (interfaceVerticalTranslate
          (contourFamilyToggle n Θ₁ Θ₂ M p.1.1 p.2.1)
          (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion p.1)))))

private noncomputable def isingOneSheetConfigErasureFiberEquiv
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsingOneSheetConfig n Θ₁ Θ₂ M ≃
      Σ I : ErasureInterface n Θ₁ Θ₂ M, OneSheetErasureFiber n Θ₁ Θ₂ M I where
  toFun σ := ⟨erasureInterfaceOfConfig n Θ₁ Θ₂ M σ.1,
    ⟨σ.1, rfl, σ.2⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨I, σ, hI, hK⟩
    cases hI
    rfl

private noncomputable def isingOneSheetConfigContourFamilyEquiv
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsingOneSheetConfig n Θ₁ Θ₂ M ≃
      Σ I : ErasureInterface n Θ₁ Θ₂ M, InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I :=
  (isingOneSheetConfigErasureFiberEquiv n Θ₁ Θ₂ M).trans
    (Equiv.sigmaCongrRight fun I => oneSheetFiberContourEquiv n Θ₁ Θ₂ M I)

private theorem isingLawOfWeights_equiv_observe_sigma
    {α γ Ω : Type*} [MeasurableSpace Ω]
    (e : α ≃ γ) (w : α → ℝ) (v : γ → ℝ)
    (hw : ∀ a, w a = v (e a)) (observe : γ → Ω) :
    isingLawOfWeights w (observe ∘ e) = isingLawOfWeights v observe := by
  classical
  ext E hE
  rw [isingLawOfWeights_apply w (observe ∘ e) E hE,
    isingLawOfWeights_apply v observe E hE]
  simp only [Function.comp_apply]
  have hden : (∑' a, ENNReal.ofReal (w a)) = ∑' b, ENNReal.ofReal (v b) := by
    simpa only [hw] using e.tsum_eq (fun b => ENNReal.ofReal (v b))
  have hnum :
      (∑' a, E.indicator (fun _ => ENNReal.ofReal (w a)) (observe (e a))) =
        ∑' b, E.indicator (fun _ => ENNReal.ofReal (v b)) (observe b) := by
    simpa only [hw] using e.tsum_eq
      (fun b => E.indicator (fun _ => ENNReal.ofReal (v b)) (observe b))
  rw [hden, hnum]

private theorem isingOneSheetFiberRelativeWeight_eq_contourFamilyWeight
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    isingOneSheetFiberRelativeWeight β n Θ₁ Θ₂ M I σ =
      isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M I
        (oneSheetFiberContourEquiv n Θ₁ Θ₂ M I σ) := by
  let F := oneSheetFiberContourEquiv n Θ₁ Θ₂ M I σ
  have henergy := oneSheetContourFamily_energy_decomposition n Θ₁ Θ₂ M I σ
  have harea : (TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n I.1.1 : ℝ) =
      ∑ γ ∈ F.1, (contourArea n Θ₁ Θ₂ M γ : ℝ) := by
    have h := congrArg (fun z : ℕ => (z : ℝ)) henergy
    have hF : F.1 = oneSheetContourFamily n Θ₁ Θ₂ M I σ := rfl
    rw [hF]
    push_cast at h
    linarith
  rw [isingOneSheetFiberRelativeWeight, isingInterfaceContourFamilyWeight,
    harea, Finset.mul_sum, Real.exp_sum]
  have hF : F.1 = oneSheetContourFamily n Θ₁ Θ₂ M I σ := rfl
  rw [hF]
  simp [contourActivity]

private theorem isingOneSheetConfigWeight_eq_contourFamilyWeight
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : IsingOneSheetConfig n Θ₁ Θ₂ M) :
    Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)) =
      (Real.exp (-β * (TiltedIsing.isingEnergy n
        (isingOneSheetConfigContourFamilyEquiv n Θ₁ Θ₂ M σ).1.1 : ℝ)) *
        isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M
          (isingOneSheetConfigContourFamilyEquiv n Θ₁ Θ₂ M σ).1
          (isingOneSheetConfigContourFamilyEquiv n Θ₁ Θ₂ M σ).2) := by
  let I := erasureInterfaceOfConfig n Θ₁ Θ₂ M σ.1
  let s : OneSheetErasureFiber n Θ₁ Θ₂ M I := ⟨σ.1, rfl, σ.2⟩
  let F := oneSheetFiberContourEquiv n Θ₁ Θ₂ M I s
  have hI : (isingOneSheetConfigContourFamilyEquiv n Θ₁ Θ₂ M σ).1 = I := rfl
  have hF : (isingOneSheetConfigContourFamilyEquiv n Θ₁ Θ₂ M σ).2 = F := rfl
  have hrel := isingOneSheetFiberRelativeWeight_eq_contourFamilyWeight β n Θ₁ Θ₂ M I s
  have hfactor : Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)) =
      Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) *
        isingOneSheetFiberRelativeWeight β n Θ₁ Θ₂ M I s := by
    rw [isingOneSheetFiberRelativeWeight]
    rw [← Real.exp_add]
    congr 1
    ring
  have hresult := hfactor.trans (congrArg
    (fun x => Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) * x) hrel)
  change Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)) =
    Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) *
      isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M I F
  exact hresult

/-- Conditioning the finite-cylinder Gibbs law on `K = 1` and observing the rooted interface
and rerooted spin window is exactly the annealed contour-family window law.  This is the joint
form of the contour bijection in `eq:ising-one-sheet-gas` (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingJointCutoff_oneSheetCylinderJointWindowLaw_eq_contourFamilyLaw
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube) :
    isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A =
      isingContourFamilyCylinderJointWindowLaw β n Θ₁ Θ₂ M A := by
  let e := isingOneSheetConfigContourFamilyEquiv n Θ₁ Θ₂ M
  let obs : (Σ I : ErasureInterface n Θ₁ Θ₂ M,
      InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I) →
      IsingRootedSpinWindow n Θ₁ Θ₂ A := fun p =>
    (physicalInterfaceRootOf (physicalInterfaceBandInclusion p.1),
      A.restrict (interfaceVerticalTranslate
        (contourFamilyToggle n Θ₁ Θ₂ M p.1.1 p.2.1)
        (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion p.1))))
  have hobs : (fun σ : IsingOneSheetConfig n Θ₁ Θ₂ M =>
      isingJointCutoffWindowObserve A σ.1) = obs ∘ e := by
    funext σ
    let I := erasureInterfaceOfConfig n Θ₁ Θ₂ M σ.1
    let s : OneSheetErasureFiber n Θ₁ Θ₂ M I := ⟨σ.1, rfl, σ.2⟩
    let F := oneSheetFiberContourEquiv n Θ₁ Θ₂ M I s
    have hF : e σ = ⟨I, F⟩ := rfl
    have hspin : contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1 = σ.1.1 := by
      change contourFamilyToggle n Θ₁ Θ₂ M I.1.1
        (oneSheetContourFamily n Θ₁ Θ₂ M I s) = σ.1.1
      exact oneSheetContourFamily_reconstruct n Θ₁ Θ₂ M I s
    change isingJointCutoffWindowObserve A σ.1 = obs (e σ)
    rw [hF]
    dsimp [obs, isingJointCutoffWindowObserve, isingJointCutoffWindowRerootShift]
    apply Prod.ext
    · rfl
    · exact (congrArg (fun τ => A.restrict (interfaceVerticalTranslate τ
        (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion I)))) hspin).symm
  have hw : ∀ σ : IsingOneSheetConfig n Θ₁ Θ₂ M,
      Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)) =
        (fun p : Σ I : ErasureInterface n Θ₁ Θ₂ M,
            InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I =>
          Real.exp (-β * (TiltedIsing.isingEnergy n p.1.1 : ℝ)) *
            isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M p.1 p.2) (e σ) := by
    intro σ
    exact isingOneSheetConfigWeight_eq_contourFamilyWeight β n Θ₁ Θ₂ M σ
  calc
    isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A =
        isingLawOfWeights
          (fun σ : IsingOneSheetConfig n Θ₁ Θ₂ M =>
            Real.exp (-β * (TiltedIsing.isingEnergy n σ.1.1 : ℝ)))
          (obs ∘ e) := by
            unfold isingOneSheetCylinderJointWindowLaw
            rw [hobs]
    _ = isingLawOfWeights
        (fun p : Σ I : ErasureInterface n Θ₁ Θ₂ M,
          InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I =>
            Real.exp (-β * (TiltedIsing.isingEnergy n p.1.1 : ℝ)) *
              isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M p.1 p.2) obs :=
      isingLawOfWeights_equiv_observe_sigma e _ _ hw obs
    _ = isingContourFamilyCylinderJointWindowLaw β n Θ₁ Θ₂ M A := by
      unfold isingContourFamilyCylinderJointWindowLaw
      rfl

/- Statement — finite-cylinder joint observation and its one-sheet contour law
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

The finite-cylinder joint law is defined by:

```lean
def isingFiniteCylinderJointWindowLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (A : Finset Cube) :
    Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A) :=
  (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ M).map
    (isingJointCutoffWindowObserve A)
```

* The domain law is the finite-volume Gibbs law on all admissible configurations.
* The map erases and roots the interface at the window column, then shifts the spin field by
  the same vertical amount and restricts it to `A`.

Verbatim Lean statement of the one-sheet contour identification:

```lean
theorem isingJointCutoff_oneSheetCylinderJointWindowLaw_eq_contourFamilyLaw
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (A : Finset Cube) :
    isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ M A =
      isingContourFamilyCylinderJointWindowLaw β n Θ₁ Θ₂ M A
```

* The event `K = 1` is the subtype `IsingOneSheetConfig` in the first measure.
* The interface/fiber decomposition and the fiberwise bijection are the equivalence
  `isingOneSheetConfigContourFamilyEquiv`.
* Pointwise Gibbs weights agree by the contour-area energy decomposition; the common
  normalization is preserved by reindexing along that equivalence.
* The observation agrees pointwise by contour reconstruction, including the common vertical
  reroot of the spin window. -/

/-- Reindexing a normalized finite Gibbs law by an equivalence preserves its observable law
when the Boltzmann weights agree pointwise. -/
private theorem isingLawOfWeights_equiv_observe
    {α γ Ω : Type*} [MeasurableSpace Ω]
    (e : α ≃ γ) (w : α → ℝ) (v : γ → ℝ)
    (hw : ∀ a, w a = v (e a)) (observe : γ → Ω) :
    isingLawOfWeights w (observe ∘ e) = isingLawOfWeights v observe := by
  classical
  ext E hE
  rw [isingLawOfWeights_apply w (observe ∘ e) E hE,
    isingLawOfWeights_apply v observe E hE]
  simp only [Function.comp_apply]
  have hden : (∑' a, ENNReal.ofReal (w a)) = ∑' b, ENNReal.ofReal (v b) := by
    simpa only [hw] using e.tsum_eq (fun b => ENNReal.ofReal (v b))
  have hnum :
      (∑' a, E.indicator (fun _ => ENNReal.ofReal (w a)) (observe (e a))) =
        ∑' b, E.indicator (fun _ => ENNReal.ofReal (v b)) (observe b) := by
    simpa only [hw] using e.tsum_eq
      (fun b => E.indicator (fun _ => ENNReal.ofReal (v b)) (observe b))
  rw [hden, hnum]

/-- On each fixed erased-interface fiber, the finite-cylinder one-sheet Gibbs law observed in a
rooted spin window is exactly the compatible contour-family window law. The proof uses the
finite one-sheet contour bijection and its energy decomposition (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingJointCutoff_oneSheetFiberWindowLaw_eq_contourFamilyWindowLaw
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset Cube) :
    isingOneSheetFiberJointWindowLaw β n Θ₁ Θ₂ M I A =
      isingInterfaceContourFamilyJointWindowLaw β n Θ₁ Θ₂ M I A := by
  let e := oneSheetFiberContourEquiv n Θ₁ Θ₂ M I
  let obs : InterfaceCompatibleContourFamily n Θ₁ Θ₂ M I →
      IsingRootedSpinWindow n Θ₁ Θ₂ A := fun F =>
    (physicalInterfaceRootOf (physicalInterfaceBandInclusion I),
      A.restrict (interfaceVerticalTranslate
        (contourFamilyToggle n Θ₁ Θ₂ M I.1.1 F.1)
        (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion I))))
  have hobs :
      (fun σ : OneSheetErasureFiber n Θ₁ Θ₂ M I =>
        (physicalInterfaceRootOf (physicalInterfaceBandInclusion I),
          A.restrict (interfaceVerticalTranslate σ.1.1
            (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion I))))) =
        obs ∘ e := by
    funext σ
    dsimp [obs, e]
    have hrec := oneSheetContourFamily_reconstruct n Θ₁ Θ₂ M I σ
    have hspin : contourFamilyToggle n Θ₁ Θ₂ M I.1.1
        ((oneSheetFiberContourEquiv n Θ₁ Θ₂ M I σ).1) = σ.1.1 := by
      simpa [oneSheetFiberContourEquiv, oneSheetFiberToCompatibleContourFamily] using hrec
    apply Prod.ext
    · rfl
    · exact (congrArg (fun s => A.restrict (interfaceVerticalTranslate s
        (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion I)))) hspin).symm
  have hw : ∀ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
      isingOneSheetFiberRelativeWeight β n Θ₁ Θ₂ M I σ =
        isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M I (e σ) := by
    intro σ
    exact isingOneSheetFiberRelativeWeight_eq_contourFamilyWeight β n Θ₁ Θ₂ M I σ
  calc
    isingOneSheetFiberJointWindowLaw β n Θ₁ Θ₂ M I A =
        isingLawOfWeights (isingOneSheetFiberRelativeWeight β n Θ₁ Θ₂ M I)
          (obs ∘ e) := by
            unfold isingOneSheetFiberJointWindowLaw
            rw [hobs]
    _ = isingLawOfWeights (isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M I) obs :=
      isingLawOfWeights_equiv_observe e _ _ hw obs
    _ = isingInterfaceContourFamilyJointWindowLaw β n Θ₁ Θ₂ M I A := by
      unfold isingInterfaceContourFamilyJointWindowLaw
      rfl

end TiltedIsing.Impl.Ising
end
