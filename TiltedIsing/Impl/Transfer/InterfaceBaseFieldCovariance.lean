-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceReferenceCubeTranslate

/-! # Translation covariance of the base field of the joint carrier

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the base datum at a site is the orientation of the reference
lozenge anchored there) and the proof of Proposition 6.19 [`prop:physical-interface-law`] (translation of interfaces).  The orientation of a periodic
matching at a black vertex is read off the height cochain: it is `0` iff the east step is `-1`, it is
`1` iff the north step at the east neighbour is `-1`, and `2` otherwise.  A cubic translation of the
matching surface translates the matching height, hence the orientation field.  Combined with the
covariance of the reference surface (`interfaceReferenceSurface_translate`), this proves that the
base-field component of the encoder is translation covariant:
`interfaceJointBaseField_translate`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- A cubic translate of the matching surface translates the matching height. -/
theorem matchingHeight_of_surface_translate {L : AddSubgroup HexCoord}
    (P Q : PeriodicHoneycombMatching L) (u : Cube)
    (h : matchingSurface Q = physicalInterfaceCubeTranslate u (matchingSurface P)) (p : HexCoord) :
    matchingHeight Q p = matchingHeight P (p - diagProj u) + u.2.2 := by
  have key : ∀ k : ℤ, k ≤ matchingHeight Q p ↔ k - u.2.2 ≤ matchingHeight P (p - diagProj u) := by
    intro k
    have h1 := matchingSurface_diagonal_ends Q p k
    rw [h] at h1
    have h2 : matchingCube p k - u = matchingCube (p - diagProj u) (k - u.2.2) := by
      obtain ⟨a, b, c⟩ := u
      simp only [matchingCube, diagProj, Prod.mk_sub_mk, Prod.sub_def]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
    have h3 := matchingSurface_diagonal_ends P (p - diagProj u) (k - u.2.2)
    change matchingSurface P (matchingCube p k - u) = _ at h1
    rw [h2, h3] at h1
    have := h1.symm
    simpa using this
  apply le_antisymm
  · have := (key (matchingHeight Q p)).1 le_rfl
    omega
  · have := (key (matchingHeight P (p - diagProj u) + u.2.2)).2 (by omega)
    omega

/-- The orientation of a periodic matching at a black vertex is a function of the height cochain. -/
theorem matching_val_blackVertex_eq_of_steps {L : AddSubgroup HexCoord}
    (P Q : PeriodicHoneycombMatching L) (p q : HexCoord)
    (he : matchingEastStep P p = matchingEastStep Q q)
    (hn : matchingNorthStep P (p + (1, 0)) = matchingNorthStep Q (q + (1, 0))) :
    P.val (blackVertex p) = Q.val (blackVertex q) := by
  have hNP : P.val (whiteVertex (p + (1, 0))) = 1 ↔ P.val (blackVertex p) = 1 := by
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
      P.choice_neighbor_iff (blackVertex p) 1
  have hNQ : Q.val (whiteVertex (q + (1, 0))) = 1 ↔ Q.val (blackVertex q) = 1 := by
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
      Q.choice_neighbor_iff (blackVertex q) 1
  simp only [matchingEastStep, matchingNorthStep, hNP, hNQ] at he hn
  generalize P.val (blackVertex p) = a at he hn
  generalize Q.val (blackVertex q) = b at he hn
  fin_cases a <;> fin_cases b <;> simp_all

/-- **Covariance of the base field**: the orientation field of the matching of the translated
diagonal history, over the shifted site, is the orientation field of `D`:
`base(tau_w D)(x + diagProj w) = base(D)(x)`. -/
theorem interfaceJointBaseField_translate (w : Cube) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂)
    (x : ℤ × ℤ) :
    interfaceJointBaseField (interfaceDiagonalTranslate n Θ₁ Θ₂ w D).1 (x + diagProj w) =
      interfaceJointBaseField D.1 x := by
  obtain ⟨j, hj⟩ := interfaceReferenceSurface_translate w D
  set M' := (interfaceDiagonalTranslate n Θ₁ Θ₂ w D).1 with hM'
  set M := D.1 with hM
  have refeq : ∀ N : RootingVolumeTorusTiling n Θ₁ Θ₂,
      (interfaceReferenceSurface N).1 = physicalInterfaceCubeTranslate
        (diagonalTilingRootShift n Θ₁ Θ₂ N.1 N.2, diagonalTilingRootShift n Θ₁ Θ₂ N.1 N.2,
          diagonalTilingRootShift n Θ₁ Θ₂ N.1 N.2)
        (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ N.1)) := fun N =>
    (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ N.1 N.2).2
  have h1 := refeq M'
  rw [hj, refeq M, physicalInterfaceCubeTranslate_add] at h1
  set k' := diagonalTilingRootShift n Θ₁ Θ₂ M'.1 M'.2
  set k := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2
  set P' := physicalMatchingEquiv n Θ₁ Θ₂ M'.1
  set P := physicalMatchingEquiv n Θ₁ Θ₂ M.1
  -- the matching surface of `M'` is a cubic translate of that of `M`
  let u : Cube := w + (j, j, j) + (k, k, k) - (k', k', k')
  have hsurf : matchingSurface P' = physicalInterfaceCubeTranslate u (matchingSurface P) := by
    funext c
    have := congrFun h1 (c + (k', k', k'))
    simp only [physicalInterfaceCubeTranslate] at this
    simp only [physicalInterfaceCubeTranslate, u]
    have e : c - (w + (j, j, j) + (k, k, k) - (k', k', k')) =
        c + (k', k', k') - (w + (j, j, j) + (k, k, k)) := by abel
    rw [e, this]
    congr 1
    abel
  have hdu : diagProj u = diagProj w := by
    ext <;> simp [u, diagProj, Prod.add_def, Prod.sub_def] <;> ring
  have hH := matchingHeight_of_surface_translate P P' u hsurf
  have heast : ∀ p q : HexCoord, p - diagProj u = q →
      matchingEastStep P' p = matchingEastStep P q := by
    intro p q hpq
    have e1 := matchingHeight_east P' p
    have e2 := matchingHeight_east P q
    have h1 := hH (p + (1, 0))
    have h2 := hH p
    have h3 : p + (1, 0) - diagProj u = q + (1, 0) := by rw [← hpq]; abel
    rw [h3] at h1
    rw [hpq] at h2
    omega
  have hnorth : ∀ p q : HexCoord, p - diagProj u = q →
      matchingNorthStep P' p = matchingNorthStep P q := by
    intro p q hpq
    have e1 := matchingHeight_north P' p
    have e2 := matchingHeight_north P q
    have h1 := hH (p + (0, 1))
    have h2 := hH p
    have h3 : p + (0, 1) - diagProj u = q + (0, 1) := by rw [← hpq]; abel
    rw [h3] at h1
    rw [hpq] at h2
    omega
  unfold interfaceJointBaseField
  have hq : x + diagProj w - diagProj u = x := by rw [hdu]; abel
  have hq' : x + diagProj w + (1, 0) - diagProj u = x + (1, 0) := by rw [hdu]; abel
  exact matching_val_blackVertex_eq_of_steps P' P _ _ (heast _ _ hq) (hnorth _ _ hq')

/-- **The remaining covariance obligation**: the SURFACE component (the finite sets of complete
geometric groups, recorded relative to the site) of the encoder is translation covariant.  This is
`InterfaceEncoderTranslationCovariant` minus the base field, which is proved above. -/
def InterfaceEncoderSurfaceTranslationCovariant (n Θ₁ Θ₂ : ℕ+) {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) : Prop :=
  ∀ (v : ℤ × ℤ) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂),
    (interfaceDiagonalEncode U β (interfaceHorizontalTranslate n Θ₁ Θ₂ v D)).1 =
      (interfaceJointLimitShift v (interfaceDiagonalEncode U β D)).1

/-- The covariance of the encoder follows from that of its surface component, the base component
being covariant by `interfaceJointBaseField_translate`. -/
theorem interfaceEncoderTranslationCovariant_of_surface {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (h : InterfaceEncoderSurfaceTranslationCovariant n Θ₁ Θ₂ U β) :
    InterfaceEncoderTranslationCovariant n Θ₁ Θ₂ U β := by
  intro v D
  refine Prod.ext (h v D) (funext fun x => ?_)
  have hb := interfaceJointBaseField_translate (-v.1, -v.2, 0) D (x + v)
  have hx : x + v + diagProj ((-v.1, -v.2, 0) : Cube) = x := by
    ext <;> simp [diagProj]
  rw [hx] at hb
  exact hb

/-- **Stationarity of the diagonal history law (PROVEN UNDER FURTHER ASSUMPTIONS)**: if the surface
component of the encoder is translation covariant, the diagonal history law on the joint carrier is
invariant under every reindexing of sites.  The base field, the weights and the bijection of the
carrier are handled (`interfaceJointBaseField_translate`, `interfaceDiagonalTranslate_weight`). -/
theorem interfaceJointMeasure_shift_invariant_of_surfaceCovariance {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞)
    (h : InterfaceEncoderSurfaceTranslationCovariant n Θ₁ Θ₂ U β) (v : ℤ × ℤ) :
    MeasureTheory.MeasurePreserving (interfaceJointLimitShift v)
      (interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)
      (interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn) :=
  interfaceJointMeasure_shift_invariant_of_covariance U β hn hZ
    (interfaceEncoderTranslationCovariant_of_surface U β h) v

/-- **Stationarity of the actual joint law `P_n` under covariance of the surface component of the
encoder (PROVEN UNDER FURTHER ASSUMPTIONS)**; same quantifier order as
`interfaceJointLaw_shift_invariant_of_covariance`. -/
theorem interfaceJointLaw_shift_invariant_of_surfaceCovariance {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) (hn : 3 ≤ (n : ℕ)),
      InterfaceEncoderSurfaceTranslationCovariant n (Θ n).1 (Θ n).2 U β → ∀ v : ℤ × ℤ,
      MeasureTheory.MeasurePreserving (interfaceJointLimitShift v)
        (interfaceJointLaw U β θ₁ θ₂ Θ n : MeasureTheory.Measure InterfaceJointLimitConfiguration)
        (interfaceJointLaw U β θ₁ θ₂ Θ n : MeasureTheory.Measure InterfaceJointLimitConfiguration) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceJointLaw_shift_invariant_of_covariance U
  exact ⟨β₀, fun β hβ θ₁ θ₂ Θ n hn h v =>
    hβ₀ β hβ θ₁ θ₂ Θ n hn (interfaceEncoderTranslationCovariant_of_surface U β h) v⟩

/-! ## Statement

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the base datum at a site of the joint carrier is the orientation of the
reference lozenge anchored there), the proof of Proposition 6.19 [`prop:physical-interface-law`].
Lean: `interfaceJointBaseField_translate`: for every cube vector `w`, every diagonal history `D` and
every site `x`, `base(tau_w D)(x + diagProj w) = base(D)(x)` (PROVEN, unconditional; no `U`, no `beta`).
Through `matchingHeight_of_surface_translate` (translated matching surface, translated height) and
`matching_val_blackVertex_eq_of_steps` (the orientation is read off the east step at `p` and the north
step at `p + (1,0)`), combined with `interfaceReferenceSurface_translate` and the relation of the
reference with the matching surface (`diagonalTilingVolumeLift_rootingT1`). -/

end

end TiltedIsing.Impl.Transfer

end
