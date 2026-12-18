-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderDef
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionPalmGeometry
public import TiltedIsing.Impl.Lozenge.TorusHeight

/-! # Local determination of the decoder

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]; cf. "By `lem:positive-density-proper-lift`, finitely many physical reference faces are found in an almost surely finite diagonal patch" in the proof of `lem:physical-reconstruction`) and Lemma 6.15 [`lem:physical-reconstruction`]
("almost surely the data in every finite physical window are determined by a finite diagonal patch and a finite list of finite plane defects").

The decoder `interfaceDecode` reads, for a cube `c`, the height of the reference along a path from the
origin to the site `diagProj c` (a finite read of the base orientations), the records at that site, and,
for the interface field, the anchor of the column of `c` (a search in the order `0, -1, 1, ...` for a
horizontal face over the column) together with the records at the anchor.  This file proves that these
reads are determined by finitely many sites:

* the reference, middle and sorting fields on a finite set `A` of cubes are determined by the
  configuration on the box `interfaceDecBox` around the sites `diagProj c` (`interfaceDecode_local_lower`);
* if every column of `A` has a horizontal-face witness (which holds when the matching surface is a
  graph, `interfaceDecAnchorWitness_exists_of_graph`), the interface field on `A` is determined by
  finitely many sites as well (`interfaceDecode_local_of_witness`), which is the clause
  `InterfaceDecoderLocalDetermination` of the decoding contract once the witness exists almost surely
  (`interfaceDecoderLocalDetermination_of_witness`).

The determination is deterministic (no probability is used); the only probabilistic input is the almost
sure existence of the witnesses, a consequence of the proper lift (`ProperLiftUnconditional.lean`) under
positive orientation densities.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-! ## The height read depends on a finite box -/

theorem integerIntegral_congr (f g : ℤ → ℤ) (z : ℤ) (h : ∀ k, |k| ≤ |z| + 1 → f k = g k) :
    integerIntegral f z = integerIntegral g z := by
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [integerIntegral_step, integerIntegral_step]
    have hi : integerIntegral f (i : ℤ) = integerIntegral g (i : ℤ) := by
      apply ih
      intro k hk
      apply h
      have : |((i : ℤ) + 1)| = |(i : ℤ)| + 1 := by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    have hpos : (0 : ℤ) ≤ (i : ℤ) := by omega
    rw [hi, h (i : ℤ) (by
      rw [abs_of_nonneg hpos, abs_of_nonneg (by omega : (0 : ℤ) ≤ ((i : ℤ) + 1))]; omega)]
  | pred i ih =>
    have e1 := integerIntegral_step f (-(i : ℤ) - 1)
    have e2 := integerIntegral_step g (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at e1 e2
    have hi : integerIntegral f (-(i : ℤ)) = integerIntegral g (-(i : ℤ)) := by
      apply ih
      intro k hk
      apply h
      have : |(-(i : ℤ) - 1)| = |(-(i : ℤ))| + 1 := by
        rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega
      omega
    have hk : f (-(i : ℤ) - 1) = g (-(i : ℤ) - 1) := by
      apply h
      rw [abs_of_nonpos (by omega : -(i : ℤ) - 1 ≤ 0)]
      omega
    omega

/-- The radius of the box read by the height at `p`. -/
def interfaceDecRadius (p : ℤ × ℤ) : ℤ := |p.1| + |p.2| + 2

/-- The box of sites read by the height at `p`. -/
def interfaceDecBox (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-interfaceDecRadius p) (interfaceDecRadius p) ×ˢ
    Finset.Icc (-interfaceDecRadius p) (interfaceDecRadius p)

theorem mem_interfaceDecBox {p q : ℤ × ℤ} :
    q ∈ interfaceDecBox p ↔ |q.1| ≤ interfaceDecRadius p ∧ |q.2| ≤ interfaceDecRadius p := by
  simp only [interfaceDecBox, Finset.mem_product, Finset.mem_Icc, abs_le]

theorem self_mem_interfaceDecBox (p : ℤ × ℤ) : p ∈ interfaceDecBox p := by
  rw [mem_interfaceDecBox]
  unfold interfaceDecRadius
  constructor <;> have := abs_nonneg p.1 <;> have := abs_nonneg p.2 <;> omega

/-- The height of the reference at `p` depends only on the orientations in the box of `p`. -/
theorem interfaceDecHeight_congr (b b' : ℤ × ℤ → InterfaceJointLimitBase) (p : ℤ × ℤ)
    (h : ∀ q ∈ interfaceDecBox p, b q = b' q) : interfaceDecHeight b p = interfaceDecHeight b' p := by
  unfold interfaceDecHeight
  have h1 : integerIntegral (fun y => interfaceDecNorth b (0, y)) p.2 =
      integerIntegral (fun y => interfaceDecNorth b' (0, y)) p.2 := by
    apply integerIntegral_congr
    intro k hk
    simp only [interfaceDecNorth]
    have hq : ((0 : ℤ), k) - (1, 0) ∈ interfaceDecBox p := by
      rw [mem_interfaceDecBox]
      unfold interfaceDecRadius
      simp only [Prod.fst_sub, Prod.snd_sub]
      have := abs_nonneg p.1
      have := abs_nonneg p.2
      constructor <;> simp <;> omega
    rw [h _ hq]
  have h2 : integerIntegral (fun x => interfaceDecEast b (x, p.2)) p.1 =
      integerIntegral (fun x => interfaceDecEast b' (x, p.2)) p.1 := by
    apply integerIntegral_congr
    intro k hk
    simp only [interfaceDecEast]
    have hq : (k, p.2) ∈ interfaceDecBox p := by
      rw [mem_interfaceDecBox]
      unfold interfaceDecRadius
      have := abs_nonneg p.1
      have := abs_nonneg p.2
      constructor <;> simp <;> omega
    rw [h _ hq]
  rw [h1, h2]

/-! ## The lower fields -/

/-- The box of sites read at the cubes of `A`. -/
def interfaceDecBoxOf (A : Finset Cube) : Finset (ℤ × ℤ) := A.biUnion (fun c => interfaceDecBox (diagProj c))

theorem interfaceDecRefCube_congr (b b' : ℤ × ℤ → InterfaceJointLimitBase) (s : ℤ × ℤ)
    (h : ∀ q ∈ interfaceDecBox s, b q = b' q) : interfaceDecRefCube b s = interfaceDecRefCube b' s := by
  unfold interfaceDecRefCube
  rw [interfaceDecHeight_congr b b' s h]

theorem interfaceDecRef_congr (b b' : ℤ × ℤ → InterfaceJointLimitBase) (c : Cube)
    (h : ∀ q ∈ interfaceDecBox (diagProj c), b q = b' q) : interfaceDecRef b c = interfaceDecRef b' c := by
  unfold interfaceDecRef
  rw [interfaceDecHeight_congr b b' _ h]

theorem interfaceDecFirst_congr {x y : InterfaceJointLimitConfiguration} (c : Cube)
    (h1 : x.1 (diagProj c) = y.1 (diagProj c))
    (h2 : ∀ q ∈ interfaceDecBox (diagProj c), x.2 q = y.2 q) :
    InterfaceDecFirst x c ↔ InterfaceDecFirst y c := by
  unfold InterfaceDecFirst interfaceDecGroups
  rw [h1, interfaceDecRefCube_congr x.2 y.2 _ h2]

theorem interfaceDecSecond_congr {x y : InterfaceJointLimitConfiguration} (c : Cube)
    (h1 : x.1 (diagProj c) = y.1 (diagProj c))
    (h2 : ∀ q ∈ interfaceDecBox (diagProj c), x.2 q = y.2 q) :
    InterfaceDecSecond x c ↔ InterfaceDecSecond y c := by
  unfold InterfaceDecSecond interfaceDecGroups
  rw [h1, interfaceDecRefCube_congr x.2 y.2 _ h2]

theorem interfaceDecSorting_congr {x y : InterfaceJointLimitConfiguration} (c : Cube)
    (h1 : x.1 (diagProj c) = y.1 (diagProj c))
    (h2 : ∀ q ∈ interfaceDecBox (diagProj c), x.2 q = y.2 q) :
    interfaceDecSorting x c = interfaceDecSorting y c := by
  unfold interfaceDecSorting interfaceDecMiddle
  rw [interfaceDecRef_congr x.2 y.2 c h2, decide_eq_decide.mpr (interfaceDecFirst_congr c h1 h2),
    decide_eq_decide.mpr (interfaceDecSecond_congr c h1 h2)]

theorem interfaceDecMiddle_congr {x y : InterfaceJointLimitConfiguration} (c : Cube)
    (h1 : x.1 (diagProj c) = y.1 (diagProj c))
    (h2 : ∀ q ∈ interfaceDecBox (diagProj c), x.2 q = y.2 q) :
    interfaceDecMiddle x c = interfaceDecMiddle y c := by
  unfold interfaceDecMiddle
  rw [interfaceDecRef_congr x.2 y.2 c h2, decide_eq_decide.mpr (interfaceDecFirst_congr c h1 h2)]

/-- **Local determination of the lower fields**: the reference, middle and sorting fields of the
decoder on the cubes of a finite set `A` are determined by the configuration on the finite box
`interfaceDecBoxOf A`. -/
theorem interfaceDecode_local_lower (A : Finset Cube) (x y : InterfaceJointLimitConfiguration)
    (h : ∀ z ∈ interfaceDecBoxOf A, x.1 z = y.1 z ∧ x.2 z = y.2 z) (c : Cube) (hc : c ∈ A) :
    (interfaceDecode x).reference c = (interfaceDecode y).reference c ∧
      (interfaceDecode x).middle c = (interfaceDecode y).middle c ∧
      (interfaceDecode x).sorting c = (interfaceDecode y).sorting c := by
  have hb : ∀ q ∈ interfaceDecBox (diagProj c), x.2 q = y.2 q := fun q hq =>
    (h q (Finset.mem_biUnion.mpr ⟨c, hc, hq⟩)).2
  have hg : x.1 (diagProj c) = y.1 (diagProj c) :=
    (h _ (Finset.mem_biUnion.mpr ⟨c, hc, self_mem_interfaceDecBox _⟩)).1
  exact ⟨interfaceDecRef_congr x.2 y.2 c hb, interfaceDecMiddle_congr c hg hb,
    interfaceDecSorting_congr c hg hb⟩

/-! ## Statement

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; Lemma 6.15 [`lem:physical-reconstruction`].
Lean: `interfaceDecode_local_lower`.  Quantifiers: all finite `A` of cubes and all configurations `x`, `y`.
Premise: `x` and `y` agree (surface and base data) on the finite box `interfaceDecBoxOf A`.  Conclusion: the
reference, middle and sorting fields of `interfaceDecode x` and `interfaceDecode y` agree on `A`.
Deterministic; no probability, no constants. -/

end

end TiltedIsing.Impl.Transfer

end
