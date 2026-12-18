-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallKeep
public import TiltedIsing.Impl.Interface.InterfaceWindowHistoryLocalization
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetStatement
public import TiltedIsing.Impl.Lozenge.TorusLift

/-! # The window of a ball lies in a box of width `O(r)`

`hWbox` of `lem:interface-perturbed-anchored-lifting` for the window `W = B(o, r)` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): every face of the window `interfacePerturbedWindowFaces φ (sosTriangleBall o r)` is
the quotient of an oriented reference face of the monotone reference `φ` whose base cube lies in a coordinate box
of width `O(r)`.  The proof: a face of the window has a lift near the planar ball (`interfaceBallTriangle_lift`),
two reference plaquettes of a monotone surface whose diagonal projections are at coordinate distance `Δ` have base
cubes at coordinate distance `≤ 2 Δ` (`monotone3_plaquette_cubes_close`; the Lipschitz estimate of a monotone
boundary, the proof of Lemma 4.10 [`lem:periodic-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-! ### The Lipschitz estimate for the base cubes of a monotone surface -/

theorem monotone3_exists_le {σ : Cube → Bool} (hσ : Monotone3 σ) {c c' : Cube} {i : Fin 3}
    (hc : σ (c + TiltedIsing.unitVec i) = false) (hc' : σ c' = true) :
    ∃ k : Fin 3, cubeCoord c' k ≤ cubeCoord c k := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rcases c with ⟨a, b, d⟩
  rcases c' with ⟨a', b', d'⟩
  simp only [cubeCoord] at h0 h1 h2
  have hle : (a, b, d) + TiltedIsing.unitVec i ≤ (a', b', d') := by
    fin_cases i <;> simp [TiltedIsing.unitVec, Prod.le_def] <;> omega
  have := hσ.downward _ _ hle hc'
  rw [hc] at this
  exact absurd this (by simp)

/-- **Base cubes of two plaquettes of a monotone surface** (occupied cube with vacant `e_i`-neighbour) are at
coordinate distance at most twice the `ℓ¹`-distance of their diagonal projections. -/
theorem monotone3_plaquette_cubes_close {σ : Cube → Bool} (hσ : Monotone3 σ) {c c' : Cube}
    {i i' : Fin 3} (h2 : σ (c + TiltedIsing.unitVec i) = false) (h1 : σ c = true)
    (h2' : σ (c' + TiltedIsing.unitVec i') = false) (h1' : σ c' = true) (k : Fin 3) :
    |cubeCoord c k - cubeCoord c' k| ≤ 2 * hexL1 (diagProj c) (diagProj c') := by
  obtain ⟨k1, hk1⟩ := monotone3_exists_le hσ h2 h1'
  obtain ⟨k2, hk2⟩ := monotone3_exists_le hσ h2' h1
  rcases c with ⟨a, b, d⟩
  rcases c' with ⟨a', b', d'⟩
  simp only [hexL1, diagProj]
  rw [abs_le]
  rcases abs_cases (a - d - (a' - d')) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases abs_cases (b - d - (b' - d')) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
  fin_cases k <;> fin_cases k1 <;> fin_cases k2 <;>
    simp [cubeCoord] at hk1 hk2 ⊢ <;> constructor <;> omega

/-- A face of a monotone reference has its base cube occupied and the next cube vacant. -/
theorem orientedReferenceFace_occupied {σ : Cube → Bool} (hσ : Monotone3 σ)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces σ) :
    σ q.1.1 = true ∧ σ (q.1.1 + TiltedIsing.unitVec q.1.2) = false := by
  have h := hq.1
  unfold IsReferencePlaquette at h
  by_cases h1 : σ q.1.1 = true
  · refine ⟨h1, ?_⟩
    cases h2 : σ (q.1.1 + TiltedIsing.unitVec q.1.2)
    · rfl
    · exact absurd (h1.trans h2.symm) h
  · exfalso
    have h1' : σ q.1.1 = false := by simpa using h1
    have h2 : σ (q.1.1 + TiltedIsing.unitVec q.1.2) = true := by
      cases h3 : σ (q.1.1 + TiltedIsing.unitVec q.1.2)
      · exact absurd (h1'.trans h3.symm) h
      · rfl
    have := hσ _ q.1.2 h2
    rw [add_sub_cancel_right] at this
    exact h1 this

theorem plaquetteEdge_black_near (c : Cube) (i : Fin 3) :
    hexL1 (diagProj c) (plaquetteEdge c i).1.1 ≤ 2 := by
  fin_cases i <;> simp [hexL1, plaquetteEdge, blackVertex]

/-! ### Representatives of the faces of the window near the planar ball -/

/-- **Every face of the window has a reference representative over the planar ball**: with
`p0 = (⌊ô₁⌋, ⌊ô₂⌋)`, a face `q` of `interfacePerturbedWindowFaces φ (sosTriangleBall o r)`, `o` the projection of
`ô`, is the quotient of an oriented reference face `r'` of `φ` with `hexL1 (diagProj r'.1.1) p0 ≤ ⌈3 r⌉ + 6`. -/
theorem interfaceWindowFace_rep {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (ô : DiagonalPoint) (r : ℝ) (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
    (hq : q ∈ interfacePerturbedWindowFaces φ
      (sosTriangleBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ ô) r)) :
    ∃ r' ∈ orientedReferenceFaces φ.1,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r' = q ∧
        hexL1 (diagProj r'.1.1) (⌊ô.1⌋, ⌊ô.2⌋) ≤ ⌈3 * r⌉ + 6 := by
  obtain ⟨hqp, hqT⟩ := Finset.mem_filter.mp hq
  have hqF : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    have := interfacePositiveBudgetReferencePatch_coe n Θ₁ Θ₂ φ
    rw [← Finset.mem_coe, this] at hqp
    exact hqp
  obtain ⟨r0, hr0, rfl⟩ := hqF
  have hb0 : quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r0.1.1 r0.1.2).1 ∈
      interfaceQuotientPlaquetteTriangles (quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r0).1 :=
    quotientHex_mem_interfaceQuotientPlaquetteTriangles r0.1 _ (by simp [projectedPlaquetteTriangles])
  obtain ⟨v, hv, hv1⟩ := interfaceBallTriangle_lift n Θ₁ Θ₂ ô r _ (hqT hb0)
  obtain ⟨hd, hvc⟩ := (quotientHex_eq_iff _ v (plaquetteEdge r0.1.1 r0.1.2).1).mp hv
  rw [diagonalLattice_eq_map] at hd
  obtain ⟨t, ht, hdt⟩ := AddSubgroup.mem_map.mp hd
  have hdt' : diagProj t = v.1 - (plaquetteEdge r0.1.1 r0.1.2).1.1 := hdt
  let r' : OrientedReferenceFace := ((r0.1.1 + t, r0.1.2), r0.2)
  have he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r0 =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r' := by
    have hm : (QuotientAddGroup.mk r0.1.1 :
        PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) = QuotientAddGroup.mk (r0.1.1 + t) := by
      apply QuotientAddGroup.eq.mpr
      rw [interface_quotientPhysicalPeriods]
      simpa using ht
    simp only [quotientOrientedFace, r']
    rw [hm]
  have hr' : r' ∈ orientedReferenceFaces φ.1 :=
    (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ _ φ.1 φ.2.choose_spec r0 r' he).mp hr0
  refine ⟨r', hr', he.symm, ?_⟩
  have hadd := (plaquetteEdge_add r0.1.1 t r0.1.2).1
  have hvv : (plaquetteEdge r'.1.1 r'.1.2).1 = v := by
    show (plaquetteEdge (r0.1.1 + t) r0.1.2).1 = v
    rw [hadd]
    apply Prod.ext
    · show (plaquetteEdge r0.1.1 r0.1.2).1.1 + diagProj t = v.1
      rw [hdt']; abel
    · exact hvc.symm
  have hn := plaquetteEdge_black_near r'.1.1 r'.1.2
  rw [hvv] at hn
  have := hexL1_triangle (diagProj r'.1.1) v.1 (⌊ô.1⌋, ⌊ô.2⌋)
  omega

/-- **A common center cube and the box of the window**: there is a cube `cs` with diagonal projection within
`⌈3 r⌉ + 6` of `p0` such that every face of the window has a reference representative whose base cube lies
within `4 (⌈3 r⌉ + 6)` of `cs` in every coordinate. -/
theorem interfaceWindow_center {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (ô : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r) :
    ∃ cs : Cube, hexL1 (diagProj cs) (⌊ô.1⌋, ⌊ô.2⌋) ≤ ⌈3 * r⌉ + 6 ∧
      ∀ q ∈ interfacePerturbedWindowFaces φ
          (sosTriangleBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ ô) r),
        ∃ r' ∈ orientedReferenceFaces φ.1,
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r' = q ∧
            ∀ j, |cubeCoord r'.1.1 j - cubeCoord cs j| ≤ 4 * (⌈3 * r⌉ + 6) := by
  have hm := periodicReference_monotone3 φ hφ
  by_cases hW : (interfacePerturbedWindowFaces φ
      (sosTriangleBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ ô) r)).Nonempty
  · obtain ⟨q0, hq0⟩ := hW
    obtain ⟨r0, hr0, -, hr0n⟩ := interfaceWindowFace_rep φ ô r q0 hq0
    refine ⟨r0.1.1, hr0n, fun q hq => ?_⟩
    obtain ⟨r', hr', hrq, hrn⟩ := interfaceWindowFace_rep φ ô r q hq
    refine ⟨r', hr', hrq, fun j => ?_⟩
    obtain ⟨a1, a2⟩ := orientedReferenceFace_occupied hm hr'
    obtain ⟨b1, b2⟩ := orientedReferenceFace_occupied hm hr0
    have h := monotone3_plaquette_cubes_close hm a2 a1 b2 b1 j
    have h2 := hexL1_triangle (diagProj r'.1.1) (⌊ô.1⌋, ⌊ô.2⌋) (diagProj r0.1.1)
    have h3 := hexL1_comm (⌊ô.1⌋, ⌊ô.2⌋) (diagProj r0.1.1)
    omega
  · refine ⟨((⌊ô.1⌋, ⌊ô.2⌋, 0) : Cube), ?_, fun q hq => absurd ⟨q, hq⟩ hW⟩
    have hz : 0 ≤ ⌈3 * r⌉ := Int.ceil_nonneg (by positivity)
    simp [hexL1, diagProj]
    omega

end
end TiltedIsing.Impl.Interface

/-!
## Statement -- `InterfaceBallBox`

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (localization on a chart), the proof of Lemma 4.10 [`lem:periodic-locality`] (the monotone boundary is Lipschitz), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
`hWbox` with box width `ω = 8 (⌈3 r⌉ + 6)`.
-/
