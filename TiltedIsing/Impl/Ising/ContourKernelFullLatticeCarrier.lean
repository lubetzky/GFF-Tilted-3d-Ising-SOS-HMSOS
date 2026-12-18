-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.FillingGeometryPlanar
public import TiltedIsing.Impl.Ising.ContourCollectionDeletion

import Mathlib.Tactic

/-! # Finite full-lattice contour carriers

This module constructs the finite three-coordinate box carriers for the full-lattice contour
gas (Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

/-- The cube box `[-m,m]^3` in the full lattice. -/
@[expose] def fullLatticeCubeBox (m : ℕ) : Finset Cube := by
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  exact I.product (I.product I)

/-- The coordinate maximum radius of one full-lattice cube. -/
def fullLatticeCubeRadius (x : Cube) : ℕ :=
  max x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)

/-- Every cube lies in the box determined by its three coordinate magnitudes. -/
theorem fullLatticeCube_mem_box_radius (x : Cube) :
    x ∈ fullLatticeCubeBox (fullLatticeCubeRadius x) := by
  let m := fullLatticeCubeRadius x
  have h₁ : |x.1| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast le_max_left x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)
  have h₂ : |x.2.1| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_trans (le_max_left x.2.1.natAbs x.2.2.natAbs)
      (le_max_right x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)))
  have h₃ : |x.2.2| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_trans (le_max_right x.2.1.natAbs x.2.2.natAbs)
      (le_max_right x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)))
  have h₁' : x.1 ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.mem_Icc.mpr (abs_le.mp h₁)
  have h₂' : x.2.1 ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.mem_Icc.mpr (abs_le.mp h₂)
  have h₃' : x.2.2 ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := Finset.mem_Icc.mpr (abs_le.mp h₃)
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  change x ∈ I.product (I.product I)
  exact Finset.mem_product.mpr ⟨h₁', Finset.mem_product.mpr ⟨h₂', h₃'⟩⟩

/-- The coordinate boxes are nested. -/
theorem fullLatticeCubeBox_mono {m k : ℕ} (hmk : m ≤ k) :
    fullLatticeCubeBox m ⊆ fullLatticeCubeBox k := by
  unfold fullLatticeCubeBox
  apply Finset.product_subset_product
  · apply Finset.Icc_subset_Icc
    · exact neg_le_neg (by exact_mod_cast hmk)
    · exact_mod_cast hmk
  · apply Finset.product_subset_product
    · apply Finset.Icc_subset_Icc
      · exact neg_le_neg (by exact_mod_cast hmk)
      · exact_mod_cast hmk
    · apply Finset.Icc_subset_Icc
      · exact neg_le_neg (by exact_mod_cast hmk)
      · exact_mod_cast hmk

/-- Every finite cube window is contained in a three-coordinate box. -/
theorem fullLatticeCubeBox_eventually_contains (A : Finset Cube) :
    ∃ m, A ⊆ fullLatticeCubeBox m := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert x A hx ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨max m (fullLatticeCubeRadius x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact fullLatticeCubeBox_mono (Nat.le_max_right m _) (fullLatticeCube_mem_box_radius y)
      · exact fullLatticeCubeBox_mono (Nat.le_max_left m _) (hm hy)

/-- Planar contours whose filled cubes lie in a finite cube set. -/
def planarContoursSupportedIn (W : Finset Cube) : Set PlanarContour :=
  {γ | ∀ x, γ.filling x = true → x ∈ W}

private theorem planarContour_ext_of_filling_eq {γ δ : PlanarContour}
    (h : γ.filling = δ.filling) : γ = δ := by
  cases γ with
  | mk f hf hn hb hc =>
    cases δ with
    | mk g hg hn' hb' hc' =>
      dsimp at h
      subst g
      congr 1

theorem planarContoursSupportedIn_finite (W : Finset Cube) :
    Finite {γ : PlanarContour // γ ∈ planarContoursSupportedIn W} := by
  classical
  let encode : {γ : PlanarContour // γ ∈ planarContoursSupportedIn W} → W → Bool :=
    fun γ x => γ.1.filling x.1
  have hencode : Function.Injective encode := by
    intro γ δ h
    apply Subtype.ext
    apply planarContour_ext_of_filling_eq
    funext x
    by_cases hx : x ∈ W
    · have h' := congrFun h ⟨x, hx⟩
      simpa [encode] using h'
    · have hγ : γ.1.filling x = false := by
        cases hval : γ.1.filling x with
        | false => rfl
        | true => exact False.elim (hx (γ.2 x hval))
      have hδ : δ.1.filling x = false := by
        cases hval : δ.1.filling x with
        | false => rfl
        | true => exact False.elim (hx (δ.2 x hval))
      rw [hγ, hδ]
  exact Finite.of_injective encode hencode

/-- The subtype of planar contours supported in `[-m,m]^3`. -/
noncomputable def fullLatticeContourBoxSubtype (m : ℕ) :
    Finset {γ : PlanarContour // γ ∈ planarContoursSupportedIn (fullLatticeCubeBox m)} := by
  let W := fullLatticeCubeBox m
  letI : Finite {γ : PlanarContour // γ ∈ planarContoursSupportedIn W} :=
    planarContoursSupportedIn_finite W
  letI : Fintype {γ : PlanarContour // γ ∈ planarContoursSupportedIn W} := Fintype.ofFinite _
  exact Finset.univ

/-- All planar contours whose filled cubes lie in `[-m,m]^3`.
This is a finite carrier because a contour is determined by its finite zero-end filling. -/
@[expose] noncomputable def fullLatticeContourBox (m : ℕ) : Finset PlanarContour :=
  (fullLatticeContourBoxSubtype m).image Subtype.val

theorem mem_fullLatticeContourBoxSubtype {m : ℕ}
    (γ : {γ : PlanarContour // γ ∈ planarContoursSupportedIn (fullLatticeCubeBox m)}) :
    γ ∈ fullLatticeContourBoxSubtype m := by
  simp [fullLatticeContourBoxSubtype]

theorem mem_fullLatticeContourBox {m : ℕ} {γ : PlanarContour} :
    γ ∈ fullLatticeContourBox m ↔ γ ∈ planarContoursSupportedIn (fullLatticeCubeBox m) := by
  classical
  change γ ∈ (fullLatticeContourBoxSubtype m).image Subtype.val ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨γ', hmem, hval⟩
    cases hval
    exact γ'.property
  · intro h
    exact ⟨⟨γ, h⟩, mem_fullLatticeContourBoxSubtype ⟨γ, h⟩, rfl⟩

/-- The full-lattice contour gas uses overlap or plaquette adjacency of contour faces as its
hard-core incompatibility relation. -/
@[expose] def fullLatticeContourGas : ContourGasCarrier where
  Carrier := PlanarContour
  compatible γ δ :=
    ¬ ∃ p ∈ planarFillingBoundary γ.filling,
      ∃ q ∈ planarFillingBoundary δ.filling,
        p = q ∨ TiltedIsing.PlaquetteAdj p q
  compatible_symm := by
    intro γ δ h
    by_contra hbad
    apply h
    rcases hbad with ⟨q, hq, p, hp, hrel⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl heq.symm
    · right
      rcases hadj with ⟨hne, c, i, j, hij, hp', hq'⟩
      exact ⟨hne.symm, c, i, j, hij, hq', hp'⟩

/-- The finite full-lattice gas law in a three-coordinate box. -/
theorem fullLatticeContourBoxGasLaw (β : ℝ) (m : ℕ) :
    ContourGas.Law
      (G := fullLatticeContourGas)
      (fun γ => ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩)
      (fullLatticeContourBox m : Set PlanarContour) := by
  let z : PlanarContour → NNReal :=
    fun γ => ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩
  change ContourGas.Law (G := fullLatticeContourGas) z
    ((fullLatticeContourBox m : Finset PlanarContour) : Set PlanarContour)
  exact ContourGas.finiteLaw (G := fullLatticeContourGas) z (fullLatticeContourBox m)

/-- Plaquettes where the fixed reference spin changes across the bond. -/
@[expose] def fullLatticeReferenceDisagreement
    (reference : Cube → Bool) : Set Bond :=
  {p | reference p.1 ≠ reference (p.1 + TiltedIsing.unitVec p.2)}

/-- A contour is compatible with the reference if its boundary does not overlap or touch an
interface disagreement plaquette. -/
@[expose] def fullLatticeContourCompatibleWithReference
    (reference : Cube → Bool) (γ : PlanarContour) : Prop :=
  ¬ ∃ p ∈ planarFillingBoundary γ.filling,
    ∃ q ∈ fullLatticeReferenceDisagreement reference,
      p = q ∨ TiltedIsing.PlaquetteAdj p q

/-- The reference-compatible contour cutoff in the full-lattice box. -/
@[expose] noncomputable def fullLatticeCompatibleContourBox
    (m : ℕ) (reference : Cube → Bool) : Finset PlanarContour :=
  (fullLatticeContourBox m).filter (fullLatticeContourCompatibleWithReference reference)

/-- The finite reference-compatible gas law in the full-lattice box. -/
theorem fullLatticeCompatibleContourBoxGasLaw
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) :
    ContourGas.Law (G := fullLatticeContourGas)
      (fun γ => ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩)
      (fullLatticeCompatibleContourBox m reference : Set PlanarContour) := by
  let z : PlanarContour → NNReal :=
    fun γ => ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩
  exact ContourGas.finiteLaw (G := fullLatticeContourGas) z
    (fullLatticeCompatibleContourBox m reference)

/-- Add the parity of all present contour fillings to the fixed reference configuration. -/
@[expose] def fullLatticeContourFamilySpin
    (m : ℕ) (reference : Cube → Bool)
    (F : ContourGas.GasAllowedFamily (G := fullLatticeContourGas)
      (fullLatticeCompatibleContourBox m reference : Set PlanarContour))
    (x : Cube) : Bool :=
  Bool.xor (reference x)
    (decide ((F.val.val.filter fun γ => γ.filling x = true).card % 2 = 1))

/-- The finite-box spin law obtained by reconstructing every spin from contour parity. -/
@[expose] noncomputable def fullLatticeContourBoxSpinPMF
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) : PMF (Cube → Bool) := by
  let z : PlanarContour → NNReal :=
    fun γ => ⟨Real.exp (-β * (planarContourSize γ : ℝ)), by positivity⟩
  let S := fullLatticeCompatibleContourBox m reference
  exact (ContourGas.lawPMF (ContourGas.finiteLaw (G := fullLatticeContourGas) z S)).map
    (fullLatticeContourFamilySpin (m := m) reference)

/-- Restriction of the reconstructed spin law to a finite set of cubes. -/
@[expose] def fullLatticeContourBoxWindowPMF
    (β : ℝ) (m : ℕ) (reference : Cube → Bool) (A : Finset Cube) : PMF (A → Bool) :=
  (fullLatticeContourBoxSpinPMF β m reference).map (fun σ => A.restrict σ)

/-- The box carriers increase with the exhaustion parameter. -/
theorem fullLatticeContourBox_mono {m k : ℕ} (hmk : m ≤ k) :
    fullLatticeContourBox m ⊆ fullLatticeContourBox k := by
  classical
  intro γ hγ
  rw [mem_fullLatticeContourBox] at hγ ⊢
  intro x hx
  exact fullLatticeCubeBox_mono hmk (hγ x hx)

/-- Every planar contour occurs in some box of the full-lattice exhaustion. -/
theorem fullLatticeContourBox_eventually_contains (γ : PlanarContour) :
    ∃ m, γ ∈ fullLatticeContourBox m := by
  let S := γ.filling_finite.toFinset
  obtain ⟨m, hm⟩ := fullLatticeCubeBox_eventually_contains S
  refine ⟨m, (mem_fullLatticeContourBox).2 ?_⟩
  intro x hx
  exact hm (by simpa [S] using hx)

/-- Every finite contour-coordinate window is eventually included in the full-lattice
exhaustion. -/
theorem fullLatticeContourFinset_eventually_in_box (A : Finset PlanarContour) :
    ∃ m, A ⊆ fullLatticeContourBox m := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert γ A hγ ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨k, hk⟩ := fullLatticeContourBox_eventually_contains γ
      refine ⟨max m k, ?_⟩
      intro δ hδ
      rcases Finset.mem_insert.mp hδ with rfl | hδ
      · exact fullLatticeContourBox_mono (Nat.le_max_right m k) hk
      · exact fullLatticeContourBox_mono (Nat.le_max_left m k) (hm hδ)

/-! This finite carrier is an implementation helper for `prop:ising-contour-kernel`; it is not
the source-facing locality-versions node. The node still requires the infinite-volume limit and
its local comparison estimates. -/

end TiltedIsing.Impl.Ising
end

