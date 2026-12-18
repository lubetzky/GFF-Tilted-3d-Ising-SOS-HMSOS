-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitIndex
import all TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # Period translation for two regular reference lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical

/-- A pair of supported sites has distance at most twice the number
of dimers minus one, using the shortest path in the induced support. -/
private theorem planarSupport_sub_le (P : RGPlanarPattern)
    (x y : (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    ‖jetShellSite x.val.1 - jetShellSite y.val.1‖ + 1 ≤ 2*(rgPlanarPatternSize P : ℝ) := by
  let S := rgPlanarPatternSupportFinset P
  have hG : (honeycomb.induce (S : Set HexVertex)).Connected := by
    change (honeycomb.induce (rgPlanarPatternSupportFinset P : Set HexVertex)).Connected
    rw [rgPlanarPatternSupportFinset_coe]
    exact P.2.2.2
  obtain ⟨p⟩ := hG.preconnected x y
  have hc : Fintype.card ↥(S : Set HexVertex) = S.card :=
    (Fintype.card_congr (Equiv.refl ↥S)).trans (Fintype.card_coe S)
  have hp : p.bypass.length < S.card := hc ▸ p.bypass_isPath.length_lt
  have hlen : (p.bypass.length : ℝ) + 1 ≤ 2*(rgPlanarPatternSize P : ℝ) := by
    rw [show S.card = 2 * rgPlanarPatternSize P from rgPlanarPatternSupportFinset_card P] at hp
    exact_mod_cast Nat.succ_le_of_lt hp
  exact (add_le_add (honeycomb_walk_norm_le_length p.bypass) (show (1 : ℝ) ≤ 1 from le_rfl)).trans hlen

/-- Two regular lifts of the same quotient support differ by a single
period. The step uses the diameter of the support of one endpoint and
one adjacent site of the other lift. This supplies the transport for
the planar pressure certificate on a chosen regular reference. -/
theorem vacuumRegularSupport_eq_translate_of_projectedSupport
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (P Q : RGPlanarPattern)
    (small : (rgPlanarPatternSize Q : ℝ) < (18*D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hQ : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset Q : Set HexVertex))
    (hproj : (rgPlanarPatternSupportFinset P).image (quotientHex (rgPeriodLattice T.basis)) =
      (rgPlanarPatternSupportFinset Q).image (quotientHex (rgPeriodLattice T.basis))) :
    ∃ d : rgPeriodLattice T.basis,
      (rgPlanarPatternSupportFinset P).image (translateHex d.val) = rgPlanarPatternSupportFinset Q := by
  classical
  let Γ := rgPeriodLattice T.basis
  let X := (rgPlanarPatternSupportFinset P : Set HexVertex)
  let Y := (rgPlanarPatternSupportFinset Q : Set HexVertex)
  have h (x : X) : ∃ y : Y, quotientHex Γ x.val = quotientHex Γ y.val := by
    have hx : quotientHex Γ x.val ∈ (rgPlanarPatternSupportFinset P).image (quotientHex Γ) :=
      Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩
    rw [hproj] at hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    exact ⟨⟨y,hy⟩,he.symm⟩
  choose f hf using h
  have hf' : Function.Surjective f := by
    intro y
    have hy : quotientHex Γ y.val ∈ (rgPlanarPatternSupportFinset Q).image (quotientHex Γ) :=
      Finset.mem_image.mpr ⟨y.val,y.property,rfl⟩
    rw [← hproj] at hy
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hy
    refine ⟨⟨x,hx⟩,Subtype.ext (hQ (f ⟨x,hx⟩).property y.property ?_)⟩
    exact (hf ⟨x,hx⟩).symm.trans he
  let δ (x : X) : Γ := ⟨(f x).val.1 - x.val.1, ((quotientHex_eq_iff Γ _ _).mp (hf x).symm).1⟩
  have hdist (x y : X) (hxy : (honeycomb.induce X).Adj x y) : δ x = δ y := by
    by_contra hn
    have hne : (δ x - δ y).val ≠ 0 := fun hv => hn (sub_eq_zero.mp (Subtype.ext hv))
    have hp := torusFirstStep_period_jetShellSite_lower D hT _ (δ x - δ y).property hne
    have he : jetShellSite (δ x - δ y).val =
        (jetShellSite (f x).val.1 - jetShellSite (f y).val.1) +
          (jetShellSite y.val.1 - jetShellSite x.val.1) := by
      apply Complex.ext <;> simp [δ, jetShellSite, Int.cast_sub] <;> ring
    have hstep : ‖jetShellSite y.val.1 - jetShellSite x.val.1‖ ≤ 1 :=
      honeycomb_step_norm_le_one (show honeycomb.Adj y.val x.val from hxy.symm)
    have hdiam := planarSupport_sub_le Q (f x) (f y)
    have hlt : 2*(rgPlanarPatternSize Q : ℝ) < (T.scale : ℝ)/(6*D.shapeConstant) := by
      have h := small
      rw [← div_eq_inv_mul, lt_div_iff₀ (mul_pos (by norm_num) D.shapeConstant_pos)] at h
      rw [lt_div_iff₀ (mul_pos (by norm_num) D.shapeConstant_pos)]
      nlinarith only [h, mul_nonneg (Nat.cast_nonneg (rgPlanarPatternSize Q)) D.shapeConstant_pos.le]
    rw [he] at hp
    exact (not_le_of_gt hlt) (hp.trans ((norm_add_le _ _).trans (by linarith only [hstep,hdiam])))
  have hG : (honeycomb.induce X).Connected := by
    change (honeycomb.induce (rgPlanarPatternSupportFinset P : Set HexVertex)).Connected
    rw [rgPlanarPatternSupportFinset_coe]
    exact P.2.2.2
  obtain ⟨root⟩ := hG.nonempty
  have hsame (x : X) : δ root = δ x := by
    obtain ⟨walk⟩ := hG.preconnected root x
    have aux {u v : X} (w : (honeycomb.induce X).Walk u v) : δ u = δ v := by
      induction w with
      | nil => rfl
      | cons edge _ ih => exact (hdist _ _ edge).trans ih
    exact aux walk
  refine ⟨δ root,?_⟩
  have hvalue (x : X) : translateHex (δ root).val x.val = (f x).val := by
    have hd := congrArg Subtype.val (hsame x)
    have hc := ((quotientHex_eq_iff Γ _ _).mp (hf x)).2
    apply Prod.ext
    · change x.val.1 + (δ root).val = (f x).val.1
      rw [hd]
      change x.val.1 + ((f x).val.1 - x.val.1) = _
      abel
    · exact hc
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hvalue ⟨x,hx⟩ ▸ (f ⟨x,hx⟩).property
  · intro hy
    obtain ⟨x,hx⟩ := hf' ⟨y,hy⟩
    exact Finset.mem_image.mpr ⟨x.val,x.property,(hvalue x).trans (congrArg Subtype.val hx)⟩

end TiltedIsing.Impl.RG.Packet3

