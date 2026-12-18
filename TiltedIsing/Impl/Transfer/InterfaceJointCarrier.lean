-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointDiagonalCorollary
public import TiltedIsing.Impl.Tetris.DotArrow

/-! # The joint reference-and-groups carrier of Corollary 6.14 [`cor:history-joint-diagonal`]

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The joint limit lives on the product
`(ℤ² → surface datum) × (ℤ² → base datum)` with the product (cylinder) sigma-algebra, the countable
discrete cylinder convention of `lem:joint-limit` (Lemma 6.7 [`lem:joint-limit`]). The
discrete sigma-algebra on this uncountable product is excluded, since an atomless probability
measure on the full power set of a set of cardinality `𝔠` is not provable in ZFC
(Banach--Kuratowski 1929, Ulam 1930).

Carrier conventions (a statement of what the stationarity clause means, not an extra hypothesis).

* The base datum at a site `x` is the orientation `M.val (blackVertex x) ∈ Fin 3` of the reference
 lozenge anchored there. It carries no height: heights of a rooted tiling are not translation
 invariant, so a coordinate `diagonalHeight` together with stationarity under reindexing of sites
 would force the zero field. The height field is a
 function of the base orientations and is not part of the carrier.
* The surface datum at a site `x` is the finite set of complete geometric history groups whose
 pattern contains `x` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "Let `ℛ_A` list the complete geometric groups meeting `A`, including their column transition heights"), or `none` when some such group is not finite and planar (it wraps the torus or leaves
 every finite window). The exceptional value makes finiteness and planarity of the limiting groups
 (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) a statement about the limit.
* Every coordinate stored in a group datum at the site `x` is RELATIVE to `x`: the pattern and the
 third-stage columns are offsets from `x`, cube coordinates of changed cubes are offsets from the
 reference cube over `x`, and transition heights are relative to the reference column height at the
 site. This is what makes the reindexing action `interfaceJointLimitShift`, which moves only the
 site, the translation action of the source, so that stationarity and mixing under it are the source
 conditions (Lemma 6.7 [`lem:joint-limit`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl TiltedIsing.Impl.Tetris

/-- A finite transition profile is the exact discrete data of one changed
physical column: its lower tail value and the finite set of heights where
the value changes. This is the countable transition carrier required by
the decoding step, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
structure InterfaceColumnTransitionData where
  lowerTail : Bool
  heights : Finset ℤ

/-- The binary sequence determined by its value below all transitions and
the finite set of heights where it flips. This is the source's countable
third-stage column datum, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
def InterfaceColumnTransitionData.value (d : InterfaceColumnTransitionData)
    (z : ℤ) : Bool :=
  if Even (d.heights.filter fun k => k < z).card then d.lowerTail else !d.lowerTail

/-- One finite planar geometric history group from the source's joint
kernel. Its support and each stage's changed cubes are finite, and its
third-stage columns are carried by explicit finite transition data. All
coordinates are relative to the site at which the group is recorded (see the
module docstring).
Source: Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`],
and the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
structure InterfaceJointLimitGroup where
  pattern : Finset (ℤ × ℤ)
  firstStageChanges : Finset Cube
  secondStageChanges : Finset Cube
  thirdStageColumns : Finset ((ℤ × ℤ) × InterfaceColumnTransitionData)
  excess : ℕ

/-- Finite transition profiles form a countable set. -/
instance interfaceColumnTransitionData_countable : Countable InterfaceColumnTransitionData :=
  Function.Injective.countable
    (f := fun d : InterfaceColumnTransitionData => (d.lowerTail, d.heights))
    (by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)

/-- Geometric groups with finite planar records form a countable set (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the groups are recorded together with their column transition heights, and Lemma 6.15 [`lem:physical-reconstruction`] takes the defect values in "a countable discrete space"). -/
instance interfaceJointLimitGroup_countable : Countable InterfaceJointLimitGroup :=
  Function.Injective.countable
    (f := fun g : InterfaceJointLimitGroup =>
      (g.pattern, g.firstStageChanges, g.secondStageChanges, g.thirdStageColumns, g.excess))
    (by
      rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl)

/-- The base datum at a site of the diagonal plane: the orientation of the reference lozenge
anchored there (`M.val (blackVertex x)`, the datum of `lozengeOrientationDensity`). -/
abbrev InterfaceJointLimitBase := Fin 3

/-- The surface datum at a site: the finite set of complete geometric groups whose pattern contains
the site, or `none` when one of them is not finite and planar. -/
abbrev InterfaceJointLimitSurface := Option (Finset InterfaceJointLimitGroup)

/-- The surface data form a countable set; its sigma-algebra is discrete. -/
instance instMeasurableSpaceInterfaceJointLimitSurface :
    MeasurableSpace InterfaceJointLimitSurface := ⊤

instance instDiscreteMeasurableSpaceInterfaceJointLimitSurface :
    DiscreteMeasurableSpace InterfaceJointLimitSurface :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The source joint-limit carrier: surface data (groups) and base data (reference orientations)
at every site of `ℤ²`, with the product sigma-algebra. The first component is the
surface, the second the base, as in `JointDiagonalConfig`. -/
abbrev InterfaceJointLimitConfiguration :=
  JointDiagonalConfig InterfaceJointLimitBase InterfaceJointLimitSurface

/-- Horizontal common rerooting on the source joint-limit carrier: the translation action of the
source, which moves the site and nothing else (see the module docstring for the relative
encoding). -/
def interfaceJointLimitShift (v : ℤ × ℤ) (config : InterfaceJointLimitConfiguration) :
    InterfaceJointLimitConfiguration :=
  (fun x => config.1 (x + v), fun x => config.2 (x + v))

theorem measurable_interfaceJointLimitShift (v : ℤ × ℤ) :
    Measurable (interfaceJointLimitShift v) :=
  jointLimitReindex_measurable (V := InterfaceJointLimitBase) (W := InterfaceJointLimitSurface)
    (fun x => x + v) (fun x => x + v)

/-- The shift is the translation action of the joint-limit library for the group `ℤ²`. -/
theorem interfaceJointLimitShift_eq (v : ℤ × ℤ) :
    interfaceJointLimitShift v =
      jointLimitTranslation (V := InterfaceJointLimitBase) (W := InterfaceJointLimitSurface)
        (Multiplicative.ofAdd v) := by
  funext config
  simp only [interfaceJointLimitShift, jointLimitTranslation, jointLimitReindex]
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · refine congrArg config.1 ?_
    change x + v = x - Multiplicative.toAdd (Multiplicative.ofAdd v)⁻¹
    simp
  · refine congrArg config.2 ?_
    change x + v = x - Multiplicative.toAdd (Multiplicative.ofAdd v)⁻¹
    simp

/-- The horizontal face: the reference lozenge at the origin has orientation `2`. -/
def interfaceJointHorizontalFace : Set InterfaceJointLimitConfiguration :=
  {config | config.2 0 = 2}

theorem measurableSet_interfaceJointHorizontalFace :
    MeasurableSet interfaceJointHorizontalFace := by
  have hf : Measurable (fun config : InterfaceJointLimitConfiguration => config.2 0) :=
    (measurable_pi_apply (0 : ℤ × ℤ)).comp measurable_snd
  exact hf (measurableSet_singleton (2 : Fin 3))

end TiltedIsing.Impl.Transfer

end
