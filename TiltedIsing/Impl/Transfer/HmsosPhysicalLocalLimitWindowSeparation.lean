-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCutoffIdentification
import TiltedIsing.Impl.RG.PeriodicLocalityOutputGeometry
import TiltedIsing.Impl.RG.PeriodicLocalityOutputConnected
import TiltedIsing.Impl.Lozenge.GeometryPeriodicCycles
import TiltedIsing.Impl.Lozenge.TorusLattice

/-! # Separation of translated finite windows before the winding limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter SimpleGraph
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

private def projectHoneycomb (L : AddSubgroup HexCoord) : honeycomb →g quotientHoneycomb L :=
  ⟨quotientHex L, fun h => (quotientHoneycomb_adj_iff L _ _).mpr ⟨_, _, rfl, rfl, h⟩⟩

private theorem quotientWalk_lift (L : AddSubgroup HexCoord)
    {a b : QuotientHexVertex L} (p : (quotientHoneycomb L).Walk a b)
    (v : HexVertex) (hv : quotientHex L v = a) :
    ∃ (w : HexVertex) (q : honeycomb.Walk v w), quotientHex L w = b ∧ q.length = p.length := by
  induction p generalizing v with
  | nil => exact ⟨v, .nil, hv, rfl⟩
  | @cons a b c hab p ih =>
    obtain ⟨i, hi⟩ := hab
    have hnext : quotientHex L (lozengeNeighbor v i) = b := by
      rw [← quotientNeighbor_mk, hv, hi]
    obtain ⟨w, q, hw, hlen⟩ := ih (lozengeNeighbor v i) hnext
    exact ⟨w, .cons (honeycomb_adj_lozengeNeighbor v i) q, hw,
      by change q.length + 1 = p.length + 1; rw [hlen]⟩

/-- The sorting rotation followed by projection sends every graph ball
into the torus graph ball with the same radius (eq. (6.20) [`eq:conditional-locality-witness`]). -/
theorem hmsosPlanarTriangleProjection_maps_ball (n Θ₁ Θ₂ : ℕ+) {o v : HexVertex} (r : ℕ)
    (hv : v ∈ honeycomb.ball o (r : ℕ∞)) :
    hmsosPlanarTriangleProjection n Θ₁ Θ₂ v ∈
      hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := by
  let f : honeycomb →g honeycomb := ⟨sortingRotateHex, sortingRotateHex_adj⟩
  let g := projectHoneycomb (diagonalLattice n Θ₁ Θ₂)
  change honeycomb.edist v o < (r : ℕ∞) at hv
  obtain ⟨w, hw⟩ := honeycomb.exists_walk_of_edist_ne_top (ne_top_of_lt hv)
  change (honeycombTorus n Θ₁ Θ₂).edist (g (f v)) (g (f o)) < (r : ℕ∞)
  have h := ((w.map f).map g).edist_le
  rw [Walk.length_map, Walk.length_map, hw] at h
  exact h.trans_lt hv

/-- Two fixed windows whose physical diagonal anchors are separated
remain separated for all sufficiently large periods. A short torus walk
would give a short plane walk whose terminal lift differs by a period
shorter than the systole. -/
theorem hmsosProjectedWindows_eventually_separated
    (A B : Finset HexVertex) (r : ℕ) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      (r : ℤ) ≤ |(hmsosSortHex a).1.1 - (hmsosSortHex b).1.1| +
        |(hmsosSortHex a).1.2 - (hmsosSortHex b).1.2|) :
    ∀ᶠ k in atTop, ∀ a ∈ A.image (hmsosPlanarTriangleProjection (n k) (Θ₁ k) (Θ₂ k)),
      ∀ b ∈ B.image (hmsosPlanarTriangleProjection (n k) (Θ₁ k) (Θ₂ k)),
        (r : ℕ∞) ≤ (honeycombTorus (n k) (Θ₁ k) (Θ₂ k)).edist a b := by
  let D (a b : HexVertex) : ℕ :=
    (|(hmsosSortHex a).1.1 - (hmsosSortHex b).1.1| +
      |(hmsosSortHex a).1.2 - (hmsosSortHex b).1.2|).toNat
  let m : ℕ := (A.product B).sup (fun ab => D ab.1 ab.2)
  filter_upwards [hn.eventually_gt_atTop (m + r)] with k hk
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  let L := diagonalLattice (n k) (Θ₁ k) (Θ₂ k)
  let x := hmsosSortHex a
  let y := hmsosSortHex b
  change (r : ℕ∞) ≤ (quotientHoneycomb L).edist (quotientHex L x) (quotientHex L y)
  by_contra! hdist
  obtain ⟨p, hp⟩ := (quotientHoneycomb L).exists_walk_of_edist_ne_top (ne_top_of_lt hdist)
  obtain ⟨z, q, hz, hq⟩ := quotientWalk_lift L p x rfl
  have hshort : (q.length : ℤ) < r := by
    rw [hq]
    have h : (p.length : ℕ∞) < r := hp ▸ hdist
    exact_mod_cast h
  have hxz := honeycomb_walk_anchor_length q
  have hxy : |x.1.1 - y.1.1| + |x.1.2 - y.1.2| ≤ (m : ℤ) := by
    have hab : (a,b) ∈ A.product B := Finset.mem_product.mpr ⟨ha, hb⟩
    have h := Finset.le_sup (s := A.product B) (f := fun ab => D ab.1 ab.2) hab
    change D a b ≤ m at h
    simpa only [D, Int.toNat_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] using
      (show (D a b : ℤ) ≤ _ by exact_mod_cast h)
  have hzy : z = y := by
    by_contra hne
    obtain ⟨hmem, hcolor⟩ := (quotientHex_eq_iff L z y).mp hz
    have hcoord : z.1 ≠ y.1 := fun h => hne (Prod.ext h hcolor)
    have hlarge := diagonalLattice_shortest (n k) (Θ₁ k) (Θ₂ k)
      (z.1 - y.1) hmem (sub_ne_zero.mpr hcoord)
    change ((n k : ℕ) : ℤ) ≤ |z.1.1 - y.1.1| + |z.1.2 - y.1.2| at hlarge
    have h₁ := abs_sub_le z.1.1 x.1.1 y.1.1
    have h₂ := abs_sub_le z.1.2 x.1.2 y.1.2
    rw [abs_sub_comm z.1.1 x.1.1] at h₁
    rw [abs_sub_comm z.1.2 x.1.2] at h₂
    change m + r < (n k : ℕ) at hk
    omega
  subst z
  have h := hsep a ha b hb
  change (r : ℤ) ≤ |x.1.1 - y.1.1| + |x.1.2 - y.1.2| at h
  omega

/-- For a prescribed distance, only finitely many translations put two
finite windows within that distance in the sorting coordinates. -/
theorem hmsosWindows_eventually_separated (A B : Finset HexVertex) (r : ℕ) :
    ∀ᶠ z : HexCoord in cofinite, ∀ a ∈ A, ∀ b ∈ B.image (translateHex z),
      (r : ℤ) ≤ |(hmsosSortHex a).1.1 - (hmsosSortHex b).1.1| +
        |(hmsosSortHex a).1.2 - (hmsosSortHex b).1.2| := by
  have h (a b : HexVertex) : ∀ᶠ z : HexCoord in cofinite,
      (r : ℤ) ≤ |(hmsosSortHex a).1.1 - (hmsosSortHex (translateHex z b)).1.1| +
        |(hmsosSortHex a).1.2 - (hmsosSortHex (translateHex z b)).1.2| := by
    rw [eventually_cofinite]
    let d (z : HexCoord) : ℤ × ℤ :=
      ((hmsosSortHex a).1.1 - (hmsosSortHex (translateHex z b)).1.1,
        (hmsosSortHex a).1.2 - (hmsosSortHex (translateHex z b)).1.2)
    have hd : Function.Injective d := by
      intro u v huv
      have h₁ := congrArg Prod.fst huv
      have h₂ := congrArg Prod.snd huv
      change -a.1.2 - 1 - (-(b.1.2 + u.2) - 1) =
        -a.1.2 - 1 - (-(b.1.2 + v.2) - 1) at h₁
      change a.1.1 - a.1.2 - (if a.2 then 0 else 1) -
        (b.1.1 + u.1 - (b.1.2 + u.2) - (if b.2 then 0 else 1)) =
        a.1.1 - a.1.2 - (if a.2 then 0 else 1) -
        (b.1.1 + v.1 - (b.1.2 + v.2) - (if b.2 then 0 else 1)) at h₂
      exact Prod.ext (by omega) (by omega)
    have hbox : (Set.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Set.Icc (-(r : ℤ)) (r : ℤ)).Finite :=
      (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    apply (hbox.preimage hd.injOn).subset
    intro z hz
    change ¬ (r : ℤ) ≤ |(d z).1| + |(d z).2| at hz
    have h₁ := abs_nonneg (d z).1
    have h₂ := abs_nonneg (d z).2
    have h₃ : |(d z).1| ≤ (r : ℤ) := by omega
    have h₄ : |(d z).2| ≤ (r : ℤ) := by omega
    exact ⟨abs_le.mp h₃, abs_le.mp h₄⟩
  have hab := (A.eventually_all).2 fun a _ => (B.eventually_all).2 fun b _ => h a b
  filter_upwards [hab] with z hz a ha b hb
  obtain ⟨b', hb', he⟩ := Finset.mem_image.mp hb
  rw [← he]
  exact hz a ha b' hb'

end
end TiltedIsing.Impl.Transfer
end
