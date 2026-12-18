-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationClusterCopy

import Mathlib.Tactic

/-!
# Planar contours as contours on the trivial quotient

The case `H_P = {0}` of the lifting clause (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]: "Copying back gives a bijection preserving the ordered list, its incompatibility graph, `m_X` and `b_X`. For `H_P={0}` this is the plane correspondence") copies
cylinder clusters to the plane. The copying machinery works on quotients `ℤ³/L`; this module
identifies a finite planar contour (`PlanarContour`, the proof of Proposition 6.25 [`prop:ising-contour-kernel`]) with a zero-end contour of the
trivial quotient `ℤ³/{0}`, whose height is the planar diagonal height `(x₁+x₂+x₃)/3`. It also
shows that the lifted pattern component is finite when its stabilizer is trivial, so that copied
fillings have finite support.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

noncomputable section

/-- The trivial period lattice of the plane. -/
abbrev botLat : AddSubgroup Cube := ⊥

theorem botMk_injective :
    Function.Injective (fun x : Cube => (QuotientAddGroup.mk x : CubeClass botLat)) := by
  intro x y h
  have := (cubeClass_eq_iff_translate (L := botLat)).mp h
  obtain ⟨z, hz, hxz⟩ := this
  rw [AddSubgroup.mem_bot] at hz
  rw [hxz, hz, add_zero]

/-- The representative of a class of the trivial quotient. -/
def botOut (q : CubeClass botLat) : Cube := (QuotientAddGroup.mk_surjective q).choose

theorem mk_botOut (q : CubeClass botLat) : (QuotientAddGroup.mk (botOut q) : CubeClass botLat) = q :=
  (QuotientAddGroup.mk_surjective q).choose_spec

theorem botOut_mk (x : Cube) : botOut (QuotientAddGroup.mk x) = x :=
  botMk_injective (mk_botOut _)

theorem project_bot_injective : Function.Injective (project botLat) := by
  intro b b' h
  have h1 := congrArg (fun z => z.1) h
  have h2 := congrArg (fun z => z.2) h
  exact Prod.ext (botMk_injective h1) h2

/-- The representative face of a plaquette of the trivial quotient. -/
def botBond (q : Plaquette botLat) : Bond := (botOut q.1, q.2)

theorem project_botBond (q : Plaquette botLat) : project botLat (botBond q) = q :=
  Prod.ext (mk_botOut q.1) rfl

theorem botBond_project (b : Bond) : botBond (project botLat b) = b :=
  Prod.ext (botOut_mk b.1) rfl

/-- The planar diagonal height `(x₁+x₂+x₃)/3` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def planarHeightHom : Cube →+ ℝ where
  toFun x := ((x.1 + x.2.1 + x.2.2 : ℤ) : ℝ) / 3
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

theorem planarHeightHom_unitVec_nonneg (j : Fin 3) :
    0 ≤ planarHeightHom (TiltedIsing.unitVec j) := by
  fin_cases j <;> simp [planarHeightHom, TiltedIsing.unitVec]

theorem planarHeightHom_diag : planarHeightHom ((1, 1, 1) : Cube) = 1 := by
  simp [planarHeightHom]
  norm_num

theorem planarHeightHom_bot (x : Cube) (hx : x ∈ botLat) : planarHeightHom x = 0 := by
  rw [AddSubgroup.mem_bot] at hx
  rw [hx, map_zero]

/-- The height on the trivial quotient. -/
def botHeight (q : CubeClass botLat) : ℝ := planarHeightHom (botOut q)

theorem botHeight_mk (x : Cube) : botHeight (QuotientAddGroup.mk x) = planarHeightHom x := by
  rw [botHeight, botOut_mk]

/-- Plaquette adjacency on the trivial quotient is planar plaquette adjacency. -/
theorem graph_bot_adj_iff (b b' : Bond) :
    (graph botLat).Adj (project botLat b) (project botLat b') ↔ planarPlaquetteGraph.Adj b b' := by
  have hAdj : ∀ c c' : Bond, Adjacent botLat (project botLat c) (project botLat c') ↔
      TiltedIsing.PlaquetteAdj c c' := by
    intro c c'
    constructor
    · rintro ⟨d, d', hd, hd', h⟩
      rw [project_bot_injective hd, project_bot_injective hd'] at h
      exact h
    · intro h
      exact ⟨c, c', rfl, rfl, h⟩
  change (project botLat b ≠ project botLat b' ∧
      (Adjacent botLat (project botLat b) (project botLat b') ∨
        Adjacent botLat (project botLat b') (project botLat b))) ↔
    (b ≠ b' ∧ (TiltedIsing.PlaquetteAdj b b' ∨ TiltedIsing.PlaquetteAdj b' b))
  rw [hAdj, hAdj]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨fun heq => hne (by rw [heq]), h⟩
  · rintro ⟨hne, h⟩
    exact ⟨fun heq => hne (project_bot_injective heq), h⟩

theorem mem_closedNeighbors_bot_iff (b c : Bond) :
    project botLat c ∈ closedNeighbors (project botLat b) ↔ c ∈ planarClosedPlaquetteNeighbors b := by
  rw [mem_closedNeighbors, mem_planarClosedPlaquetteNeighbors, graph_bot_adj_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (project_bot_injective h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr h

/-! ### From planar contours to the trivial quotient -/

/-- The support of a planar contour on the trivial quotient. -/
def planarToBotSupport (γ : PlanarContour) : Finset (Plaquette botLat) := by
  classical
  exact (planarContourBoundarySupport γ).image (project botLat)

theorem mem_planarToBotSupport (γ : PlanarContour) (b : Bond) :
    project botLat b ∈ planarToBotSupport γ ↔ b ∈ planarFillingBoundary γ.filling := by
  classical
  unfold planarToBotSupport
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, hcb⟩
    rw [project_bot_injective hcb] at hc
    exact (mem_planarContourBoundarySupport γ b).mp hc
  · intro hb
    exact ⟨b, (mem_planarContourBoundarySupport γ b).mpr hb, rfl⟩

/-- The filling of a planar contour on the trivial quotient. -/
def planarToBotFilling (γ : PlanarContour) : CubeClass botLat → Bool :=
  fun q => γ.filling (botOut q)

theorem planarToBot_isZeroEndFilling (γ : PlanarContour) :
    IsZeroEndFilling botHeight (planarToBotSupport γ) (planarToBotFilling γ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, hH⟩ := (γ.filling_finite.image planarHeightHom).bddAbove
    obtain ⟨H', hH'⟩ := (γ.filling_finite.image planarHeightHom).bddBelow
    refine ⟨max |H| |H'|, ?_⟩
    intro v hv
    by_contra hfill
    have hfill' : γ.filling (botOut v) = true := by simpa [planarToBotFilling] using hfill
    have h1 := hH ⟨botOut v, hfill', rfl⟩
    have h2 := hH' ⟨botOut v, hfill', rfl⟩
    have : |botHeight v| ≤ max |H| |H'| := by
      unfold botHeight
      rw [abs_le]
      constructor
      · have := neg_abs_le H'
        have := le_max_right |H| |H'|
        linarith
      · have := le_abs_self H
        have := le_max_left |H| |H'|
        linarith
    linarith
  · intro b
    simp only [planarToBotFilling, botOut_mk]
    rw [mem_planarToBotSupport]
    rfl

theorem planarToBot_isContour (γ : PlanarContour) :
    IsContour botHeight (planarToBotSupport γ) := by
  refine ⟨?_, ?_, ⟨planarToBotFilling γ, planarToBot_isZeroEndFilling γ⟩⟩
  · obtain ⟨b, hb⟩ := γ.boundary_nonempty
    exact ⟨_, (mem_planarToBotSupport γ b).mpr hb⟩
  · let f : {b // b ∈ planarFillingBoundary γ.filling} →
        {q // q ∈ (planarToBotSupport γ : Set (Plaquette botLat))} :=
      fun b => ⟨project botLat b.1, (mem_planarToBotSupport γ b.1).mpr b.2⟩
    let hom : planarPlaquetteGraph.induce (planarFillingBoundary γ.filling) →g
        (graph botLat).induce (planarToBotSupport γ : Set (Plaquette botLat)) :=
      { toFun := f
        map_rel' := by
          intro b b' h
          exact (graph_bot_adj_iff b.1 b'.1).mpr h }
    have hsurj : Function.Surjective hom := by
      intro q
      refine ⟨⟨botBond q.1, ?_⟩, ?_⟩
      · rw [← mem_planarToBotSupport, project_botBond]
        exact q.2
      · exact Subtype.ext (project_botBond q.1)
    exact γ.boundary_connected.map hom hsurj

/-! ### From the trivial quotient to planar contours -/

/-- A zero-end contour on the trivial quotient with finitely many filled cubes is a planar
contour. -/
def botToPlanar (S : Finset (Plaquette botLat)) (τ : CubeClass botLat → Bool)
    (hS : IsContour botHeight S) (hτ : IsZeroEndFilling botHeight S τ)
    (hfin : {c : Cube | τ (QuotientAddGroup.mk c) = true}.Finite) : PlanarContour where
  filling := fun c => τ (QuotientAddGroup.mk c)
  filling_finite := hfin
  boundary_nonempty := by
    obtain ⟨q, hq⟩ := hS.1
    refine ⟨botBond q, ?_⟩
    change τ (QuotientAddGroup.mk (botBond q).1) ≠
      τ (QuotientAddGroup.mk ((botBond q).1 + TiltedIsing.unitVec (botBond q).2))
    rw [hτ.2, project_botBond]
    exact hq
  boundary_finite := by
    have hset : planarFillingBoundary (fun c => τ (QuotientAddGroup.mk c)) =
        project botLat ⁻¹' (S : Set (Plaquette botLat)) := by
      ext b
      exact hτ.2 b
    rw [hset]
    exact S.finite_toSet.preimage project_bot_injective.injOn
  boundary_connected := by
    let f : {q // q ∈ (S : Set (Plaquette botLat))} →
        {b // b ∈ planarFillingBoundary (fun c => τ (QuotientAddGroup.mk c))} :=
      fun q => ⟨botBond q.1, by
        change τ (QuotientAddGroup.mk (botBond q.1).1) ≠
          τ (QuotientAddGroup.mk ((botBond q.1).1 + TiltedIsing.unitVec (botBond q.1).2))
        rw [hτ.2, project_botBond]
        exact q.2⟩
    let hom : (graph botLat).induce (S : Set (Plaquette botLat)) →g
        planarPlaquetteGraph.induce
          (planarFillingBoundary (fun c => τ (QuotientAddGroup.mk c))) :=
      { toFun := f
        map_rel' := by
          intro q q' h
          change planarPlaquetteGraph.Adj (botBond q.1) (botBond q'.1)
          rw [← graph_bot_adj_iff, project_botBond, project_botBond]
          exact h }
    have hsurj : Function.Surjective hom := by
      intro b
      refine ⟨⟨project botLat b.1, ?_⟩, ?_⟩
      · exact (hτ.2 b.1).mp b.2
      · exact Subtype.ext (botBond_project b.1)
    exact hS.2.1.map hom hsurj

theorem botToPlanar_boundary (S : Finset (Plaquette botLat)) (τ : CubeClass botLat → Bool)
    (hS : IsContour botHeight S) (hτ : IsZeroEndFilling botHeight S τ)
    (hfin : {c : Cube | τ (QuotientAddGroup.mk c) = true}.Finite) (b : Bond) :
    b ∈ planarFillingBoundary (botToPlanar S τ hS hτ hfin).filling ↔ project botLat b ∈ S :=
  hτ.2 b

theorem planarToBotSupport_botToPlanar (S : Finset (Plaquette botLat)) (τ : CubeClass botLat → Bool)
    (hS : IsContour botHeight S) (hτ : IsZeroEndFilling botHeight S τ)
    (hfin : {c : Cube | τ (QuotientAddGroup.mk c) = true}.Finite) :
    planarToBotSupport (botToPlanar S τ hS hτ hfin) = S := by
  ext q
  rw [← project_botBond q, mem_planarToBotSupport, botToPlanar_boundary]

/-! ### Finiteness when the stabilizer is trivial -/

theorem torusPartialMatching_support_finite {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) : P.support.Finite := by
  classical
  apply (P.labels.image Prod.fst).finite_toSet.subset
  rintro v ⟨i, hi⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, i), hi, rfl⟩)

/-- With trivial stabilizer, the lifted component injects into the finite quotient support. -/
theorem liftComponent_finite_of_trivial {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport)
    (htrivial : P.componentStabilizer root = ⊥) : (P.liftComponent root).Finite := by
  apply Set.Finite.of_finite_image (f := quotientHex L)
  · apply (torusPartialMatching_support_finite P).subset
    rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
    exact hv
  · intro v hv w hw hvw
    have h1 : (QuotientAddGroup.mk v.1 : HexCoord ⧸ L) = QuotientAddGroup.mk w.1 :=
      congrArg (fun z => z.1) hvw
    have h2 : v.2 = w.2 := congrArg (fun z => z.2) hvw
    rw [QuotientAddGroup.eq] at h1
    have hw' : translateHex (-v.1 + w.1) v = w := by
      rcases v with ⟨p, c⟩
      rcases w with ⟨p', c'⟩
      simp only at h2
      subst h2
      simp [translateHex]
    have hH := mem_componentStabilizer_of_meet P root h1 hv (by rw [hw']; exact hw)
    rw [htrivial, AddSubgroup.mem_bot] at hH
    have he : -v.1 + w.1 = 0 := congrArg Subtype.val hH
    rw [he, translateHex_zero'] at hw'
    exact hw'

/-- Filled `W`-cubes of a zero-end filling form a finite set when `W` is finite. -/
theorem filledWCubes_finite {L : AddSubgroup Cube} {h : CubeClass L → ℝ} (ℓ : Cube →+ ℝ)
    (hh : ∀ x : Cube, h (QuotientAddGroup.mk x) = ℓ x) (hdiag : ℓ ((1, 1, 1) : Cube) = 1)
    {S : Finset (Plaquette L)} {τ : CubeClass L → Bool} (hτ : IsZeroEndFilling h S τ)
    {W : Set HexVertex} (hW : W.Finite) :
    {c : Cube | τ (QuotientAddGroup.mk c) = true ∧ IsWCube W c}.Finite := by
  classical
  obtain ⟨H, hH⟩ := hτ.1
  let D : Set HexCoord := Prod.fst '' W
  have hD : D.Finite := hW.image _
  let base : HexCoord → Cube := fun p => (p.1, p.2, 0)
  let piece : HexCoord → Set Cube := fun p =>
    (fun k : ℤ => base p + k • ((1, 1, 1) : Cube)) ''
      Set.Icc (-(⌈H + |ℓ (base p)|⌉)) ⌈H + |ℓ (base p)|⌉
  have hpiece : ∀ p ∈ D, (piece p).Finite := fun p _ => (Set.finite_Icc _ _).image _
  apply (hD.biUnion hpiece).subset
  rintro c ⟨hc, hcW⟩
  have hdiagc : diagProj c ∈ D := ⟨hexTri c 0, hcW 0, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨diagProj c, hdiagc, ?_⟩
  have hdec : c = base (diagProj c) + c.2.2 • ((1, 1, 1) : Cube) := by
    rcases c with ⟨x, y, z⟩
    simp [base, diagProj]
  refine ⟨c.2.2, ?_, hdec.symm⟩
  have hℓ : ℓ c = ℓ (base (diagProj c)) + c.2.2 := by
    conv_lhs => rw [hdec]
    rw [map_add, map_zsmul, hdiag, zsmul_eq_mul, mul_one]
  have hbound : |ℓ c| ≤ H := by
    by_contra hlt
    rw [not_le] at hlt
    have := hH _ (by rw [hh]; exact hlt)
    rw [hc] at this
    exact Bool.noConfusion this
  have hk : |(c.2.2 : ℝ)| ≤ H + |ℓ (base (diagProj c))| := by
    have : (c.2.2 : ℝ) = ℓ c - ℓ (base (diagProj c)) := by rw [hℓ]; ring
    rw [this]
    calc |ℓ c - ℓ (base (diagProj c))| ≤ |ℓ c| + |ℓ (base (diagProj c))| := abs_sub _ _
      _ ≤ H + |ℓ (base (diagProj c))| := by linarith
  have hceil := Int.le_ceil (H + |ℓ (base (diagProj c))|)
  rw [abs_le] at hk
  constructor
  · have : (-(⌈H + |ℓ (base (diagProj c))|⌉ : ℤ) : ℝ) ≤ (c.2.2 : ℝ) := by
      push_cast
      linarith [hk.1]
    exact_mod_cast this
  · have : (c.2.2 : ℝ) ≤ (⌈H + |ℓ (base (diagProj c))|⌉ : ℝ) := by linarith [hk.2]
    exact_mod_cast this

end
end TiltedIsing.Impl.Ising

end
