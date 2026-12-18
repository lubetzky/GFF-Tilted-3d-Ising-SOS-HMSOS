-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarMarkedChart
import TiltedIsing.Impl.Lozenge.GeometryFootprintConnectivity
import TiltedIsing.Impl.Lozenge.GeometryPeriodicCycles

/-! # Localization of footprint dots and lifting of reference tiles

§6.3.1 [`sec:hmsos-reconstruction`] (`#planar-kernel-identification`), read. The planar
footprint dot of a sorting column lies in a graph ball only if the column lies in a coordinate
ball of linear size around a fixed center (monotone heights), and a quotient dot lying in a
quotient graph ball lifts, by a physical period, to a planar dot in the planar graph ball.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Hmsos
open scoped Classical
attribute [local instance] Classical.propDecidable
noncomputable section

noncomputable local instance planarKernelLocalizationSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Coordinates of a vertex in a graph ball differ from those of the center by at most the
radius (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem hmsos_honeycomb_ball_coord_le {v o : HexVertex} {R : ℕ}
    (hv : v ∈ honeycomb.ball o (R : ℕ∞)) :
    |v.1.1 - o.1.1| + |v.1.2 - o.1.2| ≤ (R : ℤ) := by
  change honeycomb.edist v o < (R : ℕ∞) at hv
  obtain ⟨p, hp⟩ := honeycomb.exists_walk_of_edist_ne_top (ne_top_of_lt hv)
  have hlt : (p.length : ℕ∞) < (R : ℕ∞) := by simpa [hp] using hv
  have hltNat : p.length < R := by exact_mod_cast hlt
  have h := honeycomb_walk_anchor_length p
  omega

/-- Column heights of a planar reference are antitone in both sorting coordinates. -/
theorem hmsosPlanar_columnHeight_antitone (φ : PlanarFootprintReference) {x y : Square}
    (h₁ : x.1 ≤ y.1) (h₂ : x.2 ≤ y.2) :
    TiltedIsing.columnHeight φ.spin y ≤ TiltedIsing.columnHeight φ.spin x := by
  have hgraph := footprintStack_graph φ.spin φ.monotone (φ.ends 2)
  have hstep0 (z : Square) :
      TiltedIsing.columnHeight φ.spin (z.1 + 1, z.2) ≤ TiltedIsing.columnHeight φ.spin z := by
    have h := footprintStack_height_le φ.spin hgraph φ.monotone z 0
    have e : footprintStackNeighbor z 0 = (z.1 + 1, z.2) := by
      simp [footprintStackNeighbor, Prod.ext_iff]
    rwa [e] at h
  have hstep1 (z : Square) :
      TiltedIsing.columnHeight φ.spin (z.1, z.2 + 1) ≤ TiltedIsing.columnHeight φ.spin z := by
    have h := footprintStack_height_le φ.spin hgraph φ.monotone z 1
    have e : footprintStackNeighbor z 1 = (z.1, z.2 + 1) := by
      simp [footprintStackNeighbor, Prod.ext_iff]
    rwa [e] at h
  have hk : ∀ k : ℕ, ∀ z : Square,
      TiltedIsing.columnHeight φ.spin (z.1 + k, z.2) ≤ TiltedIsing.columnHeight φ.spin z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      have := hstep0 (z.1 + k, z.2)
      have h2 := ih z
      simp only [Nat.cast_succ, ← add_assoc]
      exact this.trans h2
  have hl : ∀ l : ℕ, ∀ z : Square,
      TiltedIsing.columnHeight φ.spin (z.1, z.2 + l) ≤ TiltedIsing.columnHeight φ.spin z := by
    intro l
    induction l with
    | zero => intro z; simp
    | succ l ih =>
      intro z
      have := hstep1 (z.1, z.2 + l)
      have h2 := ih z
      simp only [Nat.cast_succ, ← add_assoc]
      exact this.trans h2
  obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h₁)
  obtain ⟨l, hl'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h₂)
  have hy : y = (x.1 + k, x.2 + l) := by
    apply Prod.ext <;> simp <;> omega
  subst hy
  exact (hl l (x.1 + k, x.2)).trans (hk k x)

/-- The black triangle of the planar reference dot over a column. -/
theorem hmsosPlanarFootprintDot_fst (φ : PlanarFootprintReference) (x : Square) :
    (planarFootprintDot φ.spin x).1 =
      ((x.1 - TiltedIsing.columnHeight φ.spin x, x.2 - TiltedIsing.columnHeight φ.spin x),
        true) := by
  simp [planarFootprintDot, footprintStackDot, plaquetteEdge, blackVertex, diagProj]
  constructor <;> ring

/-- Planar localization: every column whose reference dot lies in a graph ball of radius `r`
lies in the `ℓ¹` coordinate ball of radius `6r` around one fixed column. Antitone heights make the
dot coordinate map `x ↦ x - h(x)(1,1)` expand the diagonal direction
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanar_dotLocalization (φ : PlanarFootprintReference) (o : HexVertex) (r : ℕ) :
    ∃ c : Square, ∀ x : Square,
      (planarFootprintDot φ.spin x).1 ∈ honeycomb.ball o (r : ℕ∞) →
        |x.1 - c.1| + |x.2 - c.2| ≤ 6 * (r : ℤ) := by
  by_cases hex : ∃ x₀ : Square, (planarFootprintDot φ.spin x₀).1 ∈ honeycomb.ball o (r : ℕ∞)
  · obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨x₀, fun x hx => ?_⟩
    have c₁ := hmsos_honeycomb_ball_coord_le hx
    have c₀ := hmsos_honeycomb_ball_coord_le hx₀
    rw [hmsosPlanarFootprintDot_fst] at c₁ c₀
    simp only at c₁ c₀
    have u₁ := le_abs_self (x.1 - TiltedIsing.columnHeight φ.spin x - o.1.1)
    have u₂ := neg_le_abs (x.1 - TiltedIsing.columnHeight φ.spin x - o.1.1)
    have v₁ := le_abs_self (x.2 - TiltedIsing.columnHeight φ.spin x - o.1.2)
    have v₂ := neg_le_abs (x.2 - TiltedIsing.columnHeight φ.spin x - o.1.2)
    have w₁ := le_abs_self (x₀.1 - TiltedIsing.columnHeight φ.spin x₀ - o.1.1)
    have w₂ := neg_le_abs (x₀.1 - TiltedIsing.columnHeight φ.spin x₀ - o.1.1)
    have z₁ := le_abs_self (x₀.2 - TiltedIsing.columnHeight φ.spin x₀ - o.1.2)
    have z₂ := neg_le_abs (x₀.2 - TiltedIsing.columnHeight φ.spin x₀ - o.1.2)
    have hge : x₀.1 ≤ x.1 → x₀.2 ≤ x.2 →
        TiltedIsing.columnHeight φ.spin x ≤ TiltedIsing.columnHeight φ.spin x₀ :=
      fun h₁ h₂ => hmsosPlanar_columnHeight_antitone φ h₁ h₂
    have hle : x.1 ≤ x₀.1 → x.2 ≤ x₀.2 →
        TiltedIsing.columnHeight φ.spin x₀ ≤ TiltedIsing.columnHeight φ.spin x :=
      fun h₁ h₂ => hmsosPlanar_columnHeight_antitone φ h₁ h₂
    have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have ha₁ : x.1 - x₀.1 ≤ 2 * (r : ℤ) := by
      by_contra ha
      have h1 : x₀.1 ≤ x.1 := by omega
      have h2 : x₀.2 ≤ x.2 := by omega
      have := hge h1 h2
      omega
    have ha₂ : -(2 * (r : ℤ)) ≤ x.1 - x₀.1 := by
      by_contra ha
      have h1 : x.1 ≤ x₀.1 := by omega
      have h2 : x.2 ≤ x₀.2 := by omega
      have := hle h1 h2
      omega
    have e1 : |x.1 - x₀.1| ≤ 2 * (r : ℤ) := abs_le.mpr ⟨ha₂, ha₁⟩
    have e2 : |x.2 - x₀.2| ≤ 4 * (r : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    show |x.1 - x₀.1| + |x.2 - x₀.2| ≤ 6 * (r : ℤ)
    omega
  · refine ⟨0, fun x hx => ?_⟩
    exact absurd ⟨x, hx⟩ hex

/-- The planar projection is the diagonal quotient of the sorting rotation. -/
theorem hmsosPlanarTriangleProjection_eq (n Θ₁ Θ₂ : ℕ+) (v : HexVertex) :
    hmsosPlanarTriangleProjection n Θ₁ Θ₂ v =
      quotientHex (diagonalLattice n Θ₁ Θ₂) (sortingRotateHex v) := rfl

/-- Black triangle of the rotated planar dot, in the physical frame. -/
theorem hmsosSortingRotate_planarDot_fst {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    sortingRotateHex (planarFootprintDot ψ.sortSpin x).1 =
      (surfacePlaquetteEdge ψ.spin (ψ.dot x)).1 := by
  have h := plaquetteEdge_sortingRotate ((x.1, x.2, TiltedIsing.columnHeight ψ.sortSpin x - 1)) 2
  have hc : footprintSortCube ((x.1, x.2, TiltedIsing.columnHeight ψ.sortSpin x - 1)) =
      (ψ.height x - 1, x.1, x.2) := by
    simp [footprintSortCube, columnHeight_sortSpin_eq_height]
  have h2 : footprintSortAxis 2 = 0 := rfl
  rw [hc, h2] at h
  have h3 : planarFootprintDot ψ.sortSpin x =
      plaquetteEdge ((x.1, x.2, TiltedIsing.columnHeight ψ.sortSpin x - 1)) 2 := rfl
  rw [h3]
  have := congrArg Prod.fst h
  simpa [sortingRotateEdge, surfacePlaquetteEdge, PeriodicFootprintReference.dot] using this.symm

/-- A planar dot vertex whose projection agrees with that of the dot over `x` is the dot over
another lift of the same transverse square: translate by the physical period realising the
difference of the diagonal projections (§3.1.3 [`sec:periodic-hmsos`]). -/
theorem hmsosPlanarDot_lift {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : Square) (v : HexVertex)
    (hv : hmsosPlanarTriangleProjection n Θ₁ Θ₂ v =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂ (planarFootprintDot ψ.sortSpin x).1) :
    ∃ x' : Square,
      (QuotientAddGroup.mk x' : TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk x ∧
        (planarFootprintDot ψ.sortSpin x').1 = v := by
  rw [hmsosPlanarTriangleProjection_eq, hmsosPlanarTriangleProjection_eq,
    quotientHex_eq_iff] at hv
  obtain ⟨hmem, hcol⟩ := hv
  obtain ⟨a, ha⟩ := hmem
  let γ := physicalPeriods n Θ₁ Θ₂ a
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨a, rfl⟩
  refine ⟨x + transverseProjection γ, ?_, ?_⟩
  · apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨a, ?_⟩
    change transversePeriods n Θ₁ Θ₂ a = _
    simp [γ, transversePeriods, transverseProjection, physicalPeriods]
  · apply sortingRotateHex_injective
    have hh := ψ.height_period x γ hγ
    rw [hmsosSortingRotate_planarDot_fst] at ha hcol
    have hdot := hmsosSortingRotate_planarDot_fst ψ (x + transverseProjection γ)
    have hdotx : ∀ y : Square, (surfacePlaquetteEdge ψ.spin (ψ.dot y)).1 =
        ((ψ.height y - 1 - y.2, y.1 - y.2), true) := by
      intro y
      simp [surfacePlaquetteEdge, PeriodicFootprintReference.dot, plaquetteEdge,
        blackVertex, diagProj]
    rw [hdot, hdotx]
    rw [hdotx] at ha hcol
    have hv2 : (sortingRotateHex v).2 = true := hcol
    have hx' : x + transverseProjection γ = (x.1 + γ.2.1, x.2 + γ.2.2) := rfl
    rw [hx'] at hh ⊢
    change diagProj γ = _ at ha
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    simp only [diagProj, Prod.fst_sub, Prod.snd_sub] at h1 h2
    apply Prod.ext
    · apply Prod.ext
      · simp only
        omega
      · simp only
        omega
    · exact hv2.symm

/-- Every vertex of a quotient graph ball is the projection of a vertex of the planar graph ball
of the same radius: a shortest quotient walk lifts from the center
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarTriangleProjection_exists_ball_lift {n Θ₁ Θ₂ : ℕ+} (o v : HexVertex)
    (r : ℕ)
    (hv : hmsosPlanarTriangleProjection n Θ₁ Θ₂ v ∈
      hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :
    ∃ w ∈ honeycomb.ball o (r : ℕ∞),
      hmsosPlanarTriangleProjection n Θ₁ Θ₂ w = hmsosPlanarTriangleProjection n Θ₁ Θ₂ v := by
  change (honeycombTorus n Θ₁ Θ₂).edist
    (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
    (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) < (r : ℕ∞) at hv
  have hquotRev : (honeycombTorus n Θ₁ Θ₂).edist
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o)
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v) < (r : ℕ∞) := by
    calc
      _ = (honeycombTorus n Θ₁ Θ₂).edist
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) := by
            rw [SimpleGraph.edist_comm]
      _ < _ := hv
  obtain ⟨p, hp⟩ := (honeycombTorus n Θ₁ Θ₂).exists_walk_of_edist_ne_top
    (ne_top_of_lt hquotRev)
  have hstart : quotientHex (diagonalLattice n Θ₁ Θ₂)
      (sortingRotateHex o) = hmsosPlanarTriangleProjection n Θ₁ Θ₂ o := rfl
  obtain ⟨w, q, hw, hlen⟩ := hmsosPlanarMarkedChart_quotientWalk_lift p
    (sortingRotateHex o) hstart
  let g : honeycomb →g honeycomb :=
    ⟨hmsosPlanarMarkedChartUnsortHex, fun h => by
      rw [hmsosPlanarMarkedChart_unsort_eq_twoRotations,
        hmsosPlanarMarkedChart_unsort_eq_twoRotations]
      exact sortingRotateHex_adj (sortingRotateHex_adj h)⟩
  let q' := q.map g
  have hmap : hmsosPlanarTriangleProjection n Θ₁ Θ₂
      (hmsosPlanarMarkedChartUnsortHex w) =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂ v := by
    change quotientHex (diagonalLattice n Θ₁ Θ₂)
        (hmsosSortHex (hmsosPlanarMarkedChartUnsortHex w)) =
      quotientHex (diagonalLattice n Θ₁ Θ₂) (hmsosSortHex v)
    rw [hmsosPlanarMarkedChart_sortUnsort]
    exact hw
  have hlen' : q'.length = p.length := by simp [q', hlen]
  refine ⟨hmsosPlanarMarkedChartUnsortHex w, ?_, hmap⟩
  change honeycomb.edist (hmsosPlanarMarkedChartUnsortHex w) o < (r : ℕ∞)
  have hp' : (p.length : ℕ∞) = (honeycombTorus n Θ₁ Θ₂).edist
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) := by
    calc
      _ = (honeycombTorus n Θ₁ Θ₂).edist
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o)
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v) := hp
      _ = _ := by rw [SimpleGraph.edist_comm]
  have hshort : (q'.length : ℕ∞) < (r : ℕ∞) := by
    rw [hlen', hp']
    exact hv
  have hle := q'.edist_le
  have hsortUnsort :
      hmsosPlanarMarkedChartUnsortHex (sortingRotateHex o) = o := by
    change hmsosPlanarMarkedChartUnsortHex (hmsosSortHex o) = o
    exact hmsosPlanarMarkedChart_unsortSort o
  change honeycomb.edist
      (hmsosPlanarMarkedChartUnsortHex (sortingRotateHex o))
      (hmsosPlanarMarkedChartUnsortHex w) ≤ q'.length at hle
  rw [hsortUnsort] at hle
  have hle' : honeycomb.edist (hmsosPlanarMarkedChartUnsortHex w) o ≤ q'.length := by
    rw [SimpleGraph.edist_comm]
    exact hle
  exact hle'.trans_lt hshort

/-- The planar projection embeds a sorting-coordinate graph ball once `n` exceeds twice its
radius (§3.1.3 [`sec:periodic-hmsos`]). The rotation preserves walks and is injective. -/
theorem hmsosPlanarTriangleProjection_injOn_ball' (n Θ₁ Θ₂ : ℕ+) (o : HexVertex)
    (r : ℕ) (hn : 2 * (r : ℤ) < (n : ℕ)) :
    Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) (honeycomb.ball o (r : ℕ∞)) := by
  let f : honeycomb →g honeycomb := ⟨sortingRotateHex, sortingRotateHex_adj⟩
  have hball {x : HexVertex} (hx : x ∈ honeycomb.ball o (r : ℕ∞)) :
      f x ∈ honeycomb.ball (f o) ((r + 1 : ℕ) : ℕ∞) := by
    change honeycomb.edist x o < (r : ℕ∞) at hx
    obtain ⟨w, hw⟩ := honeycomb.exists_walk_of_edist_ne_top (ne_top_of_lt hx)
    change honeycomb.edist (f x) (f o) < ((r + 1 : ℕ) : ℕ∞)
    have h := (w.map f).edist_le
    rw [SimpleGraph.Walk.length_map, hw] at h
    exact h.trans_lt (hx.trans_le (by exact_mod_cast Nat.le_succ r))
  intro x hx y hy he
  apply sortingRotateHex_injective
  exact diagonalQuotient_injectiveOn_honeycombBall n Θ₁ Θ₂ (f o) r hn
    (hball hx) (hball hy) he

/-- A neighbour of a vertex of a graph ball of radius `r` lies in the ball of radius `r + 1`. -/
theorem hmsos_honeycomb_ball_succ_of_adj {a b o : HexVertex} {r : ℕ}
    (ha : a ∈ honeycomb.ball o (r : ℕ∞)) (hab : honeycomb.Adj b a) :
    b ∈ honeycomb.ball o ((r + 1 : ℕ) : ℕ∞) := by
  change honeycomb.edist a o < (r : ℕ∞) at ha
  obtain ⟨p, hp⟩ := honeycomb.exists_walk_of_edist_ne_top (ne_top_of_lt ha)
  change honeycomb.edist b o < ((r + 1 : ℕ) : ℕ∞)
  have h := (SimpleGraph.Walk.cons hab p).edist_le
  rw [SimpleGraph.Walk.length_cons] at h
  have hlt : (p.length : ℕ∞) < (r : ℕ∞) := by simpa [hp] using ha
  have hltNat : p.length < r := by exact_mod_cast hlt
  refine h.trans_lt ?_
  exact_mod_cast Nat.succ_lt_succ hltNat

/-- Path lifting along a connected vertex set: if every vertex of a connected set projects into
the quotient ball of radius `r`, the projection is injective on the planar ball of radius
`r + 1`, and one vertex of the set lies in the planar ball of radius `r`, then the whole set lies
in the planar ball (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanar_connected_subset_ball {n Θ₁ Θ₂ : ℕ+} (o : HexVertex) (r : ℕ)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
      (honeycomb.ball o ((r + 1 : ℕ) : ℕ∞)))
    (W : Set HexVertex) (hW : (honeycomb.induce W).Preconnected)
    (v₀ : HexVertex) (hv₀W : v₀ ∈ W) (hv₀ : v₀ ∈ honeycomb.ball o (r : ℕ∞))
    (hπ : ∀ w ∈ W, hmsosPlanarTriangleProjection n Θ₁ Θ₂ w ∈
      hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :
    ∀ w ∈ W, w ∈ honeycomb.ball o (r : ℕ∞) := by
  intro w hw
  have key : ∀ (u u' : W) (p : (honeycomb.induce W).Walk u u'),
      u.1 ∈ honeycomb.ball o (r : ℕ∞) → u'.1 ∈ honeycomb.ball o (r : ℕ∞) := by
    intro u u' p
    induction p with
    | nil => exact id
    | cons h p ih =>
      rename_i a b c
      intro ha
      apply ih
      have hadj : honeycomb.Adj b.1 a.1 := (by simpa using h : honeycomb.Adj a.1 b.1).symm
      have hb1 := hmsos_honeycomb_ball_succ_of_adj ha hadj
      exact (hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn o b.1 r
        (honeycomb.ball o ((r + 1 : ℕ) : ℕ∞))
        (honeycomb.ball_mono (by exact_mod_cast Nat.le_succ r)) hV hb1).mp (hπ b.1 b.2)
  obtain ⟨p⟩ := hW ⟨v₀, hv₀W⟩ ⟨w, hw⟩
  exact key _ _ p hv₀

/-- A quotient dot lying in the quotient ball lifts to a column in the coordinate ball, once the
planar dot localization holds (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanar_quotientDot_lift_mem {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (o : HexVertex) (r : ℕ) (c : Square) (ρ : ℤ)
    (hloc : ∀ x : Square, (planarFootprintDot ψ.sortSpin x).1 ∈ honeycomb.ball o (r : ℕ∞) →
      |x.1 - c.1| + |x.2 - c.2| ≤ ρ)
    (x₁ : Square)
    (hx₁ : hmsosPlanarTriangleProjection n Θ₁ Θ₂ (planarFootprintDot ψ.sortSpin x₁).1 ∈
      hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :
    ∃ x : Square, (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk x₁ ∧
      (planarFootprintDot ψ.sortSpin x).1 ∈ honeycomb.ball o (r : ℕ∞) ∧
      |x.1 - c.1| + |x.2 - c.2| ≤ ρ := by
  obtain ⟨w, hw, hwπ⟩ := hmsosPlanarTriangleProjection_exists_ball_lift o _ r hx₁
  obtain ⟨x, hmk, hdot⟩ := hmsosPlanarDot_lift ψ x₁ w hwπ
  exact ⟨x, hmk, hdot ▸ hw, hloc x (hdot ▸ hw)⟩

/-- Every quotient site of a support whose footprint lies in the quotient ball has a lift in the
coordinate ball (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanar_support_lift_mem {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (o : HexVertex) (r : ℕ) (c : Square) (ρ : ℤ)
    (hloc : ∀ x : Square, (planarFootprintDot ψ.sortSpin x).1 ∈ honeycomb.ball o (r : ℕ∞) →
      |x.1 - c.1| + |x.2 - c.2| ≤ ρ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : hmsosFootprintContainedInBall ψ D (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    {v : TransverseTorus n Θ₁ Θ₂} (hv : v ∈ D) :
    ∃ x : Square, (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) = v ∧
      |x.1 - c.1| + |x.2 - c.2| ≤ ρ := by
  classical
  let x₁ := footprintSquareLift v
  have hxN : QuotientAddGroup.mk x₁ ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
    rw [show QuotientAddGroup.mk x₁ = v by simp [x₁]]
    apply Finset.mem_biUnion.mpr
    refine ⟨v, hv, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(0, 0), ?_, ?_⟩
    · norm_num [footprintOffsets]
    · change v + (0 : TransverseTorus n Θ₁ Θ₂) = v
      exact add_zero v
  have hdotFoot : ψ.dot x₁ ∈ periodicFootprintFaces ψ D := footprintDot_mem ψ D x₁ hxN
  have htile : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin (ψ.dot x₁)) ∈
      periodicFootprintPattern ψ D := by
    rw [← Finset.mem_coe, periodicFootprintPattern_coe]
    exact ⟨ψ.dot x₁, hdotFoot, rfl⟩
  have hball := (hD _ htile).1
  have hblack : (surfacePlaquetteEdge ψ.spin (ψ.dot x₁)).1.2 = true := rfl
  have hfst : (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin (ψ.dot x₁))).1 =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂ (planarFootprintDot ψ.sortSpin x₁).1 := by
    rw [hmsosPlanarTriangleProjection_eq, hmsosSortingRotate_planarDot_fst]
    simp [projectPeriodicTile, hblack]
  rw [hfst] at hball
  obtain ⟨x, hmk, -, hx⟩ := hmsosPlanar_quotientDot_lift_mem ψ o r c ρ hloc x₁ hball
  exact ⟨x, hmk.trans (by simp [x₁]), hx⟩

/-- The `ℓ¹` coordinate ball of radius `ρ` around `c`, as a finite set of squares. -/
def hmsosL1Ball (c : Square) (ρ : ℕ) : Finset Square :=
  ((Finset.Icc (c.1 - ρ) (c.1 + ρ)) ×ˢ (Finset.Icc (c.2 - ρ) (c.2 + ρ))).filter
    fun x => |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ)

theorem mem_hmsosL1Ball {c x : Square} {ρ : ℕ} :
    x ∈ hmsosL1Ball c ρ ↔ |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ) := by
  simp only [hmsosL1Ball, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 := le_abs_self (x.1 - c.1)
    have h2 := neg_le_abs (x.1 - c.1)
    have h3 := le_abs_self (x.2 - c.2)
    have h4 := neg_le_abs (x.2 - c.2)
    have h5 := abs_nonneg (x.1 - c.1)
    have h6 := abs_nonneg (x.2 - c.2)
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩ <;> omega

/-- A square within sup-distance `k` of a finite set lies near one of its points. -/
theorem hmsos_exists_near_of_sqStarDistToSet_le (T : Finset Square) {k : ℕ} {x : Square}
    (hx : sqStarDistToSet x (T : Set Square) ≤ (k : WithTop ℕ)) :
    ∃ y ∈ T, |x.1 - y.1| ≤ (k : ℤ) ∧ |x.2 - y.2| ≤ (k : ℤ) := by
  by_cases hT : T.Nonempty
  · have hnonempty : ((fun y => (sqStarDist x y : WithTop ℕ)) '' (T : Set Square)).Nonempty :=
      hT.to_set.image _
    obtain ⟨y, hy, heq⟩ := csInf_mem hnonempty
    refine ⟨y, hy, ?_⟩
    have hx' : sqStarDistToSet x (T : Set Square) = (sqStarDist x y : WithTop ℕ) := by
      unfold sqStarDistToSet
      rw [← heq]
    rw [hx'] at hx
    have hle : sqStarDist x y ≤ k := WithTop.coe_le_coe.mp hx
    rw [sqStarDist_eq_supDist, max_le_iff] at hle
    obtain ⟨h1, h2⟩ := hle
    constructor
    · rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    · rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst hempty
    simp [sqStarDistToSet] at hx

/-- Neighbourhoods of a finite set inside an `ℓ¹` coordinate ball stay in the ball of larger
radius. -/
theorem hmsos_nbhd_L1_le (T : Finset Square) (c : Square) (R : ℤ)
    (hT : ∀ y ∈ T, |y.1 - c.1| + |y.2 - c.2| ≤ R) {k : ℕ} {x : Square}
    (hx : sqStarDistToSet x (T : Set Square) ≤ (k : WithTop ℕ)) :
    |x.1 - c.1| + |x.2 - c.2| ≤ R + 2 * (k : ℤ) := by
  obtain ⟨y, hy, h1, h2⟩ := hmsos_exists_near_of_sqStarDistToSet_le T hx
  have := hT y hy
  have a1 := abs_sub (x.1 - y.1) (y.1 - c.1)
  have a2 := abs_sub (x.2 - y.2) (y.2 - c.2)
  have e1 : x.1 - c.1 = (x.1 - y.1) + (y.1 - c.1) := by ring
  have e2 : x.2 - c.2 = (x.2 - y.2) + (y.2 - c.2) := by ring
  have b1 := abs_add_le (x.1 - y.1) (y.1 - c.1)
  have b2 := abs_add_le (x.2 - y.2) (y.2 - c.2)
  rw [← e1] at b1
  rw [← e2] at b2
  omega

/-- A chart: injectivity on the coordinate ball of radius `ρ + 6` gives injectivity on the
two-neighbourhood of the ball of radius `ρ`. -/
theorem hmsos_chart_nbhd2_injOn {n Θ₁ Θ₂ : ℕ+} (c : Square) (ρ : ℕ)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      {x | |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ) + 6}) :
    Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      (nbhd2 ((hmsosL1Ball c ρ : Finset Square) : Set Square)) := by
  apply hinj.mono
  intro x hx
  have h := hmsos_nbhd_L1_le (hmsosL1Ball c ρ) c ρ
    (fun y hy => mem_hmsosL1Ball.mp hy) (k := 2) (x := x) (by exact_mod_cast hx)
  change |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ) + 6
  omega

/-- Injectivity on the coordinate ball of radius `ρ + 6` is an embedded chart for the ball of
radius `ρ`. -/
theorem hmsos_chart_embedded {n Θ₁ Θ₂ : ℕ+} (c : Square) (ρ : ℕ)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      {x | |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ) + 6}) :
    EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) (hmsosL1Ball c ρ) := by
  apply hinj.mono
  intro x hx
  have h := hmsos_nbhd_L1_le (hmsosL1Ball c ρ) c ρ
    (fun y hy => mem_hmsosL1Ball.mp hy) (k := 1) (x := x) (by exact_mod_cast hx)
  change |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ) + 6
  omega

/-- The stack neighbourhood of any subset of the coordinate ball is an embedded chart for the
collar used by the footprint identity. -/
theorem hmsos_chart_stackNeighborhood_embedded {n Θ₁ Θ₂ : ℕ+} (c : Square) (ρ : ℕ)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      {x | |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ) + 6})
    (E : Finset Square) (hE : E ⊆ hmsosL1Ball c ρ) :
    EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) (footprintStackNeighborhood E) := by
  apply hinj.mono
  intro x hx
  have hT : ∀ y ∈ footprintStackNeighborhood E, |y.1 - c.1| + |y.2 - c.2| ≤ (ρ : ℤ) + 4 := by
    intro y hy
    have hy' : y ∈ nbhd2 (E : Set Square) := by
      rw [← footprintStackNeighborhood_coe]; exact hy
    have h := hmsos_nbhd_L1_le E c ρ (fun z hz => mem_hmsosL1Ball.mp (hE hz))
      (k := 2) (x := y) (by exact_mod_cast hy')
    omega
  have h := hmsos_nbhd_L1_le (footprintStackNeighborhood E) c ((ρ : ℤ) + 4) hT
    (k := 1) (x := x) (by exact_mod_cast hx)
  change |x.1 - c.1| + |x.2 - c.2| ≤ (ρ : ℤ) + 6
  omega

end
end TiltedIsing.Impl.Transfer
end
