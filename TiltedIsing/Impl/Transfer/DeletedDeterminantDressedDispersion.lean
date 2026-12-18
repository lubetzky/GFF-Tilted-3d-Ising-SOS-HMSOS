-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantSimpleZero
public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeGlobalZeros
import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGeometry
import TiltedIsing.Impl.RG.DressedDispersionSourceGlobalGevrey
import Mathlib.Tactic

/-! # The actual dressed dispersion on the Fourier quotient -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Set Topology

/-- Every Fourier point has a real lift. -/
theorem rgFourierProjection_surjective : Function.Surjective rgFourierProjection := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(a,b), Prod.ext ha hb⟩

private theorem rgFourierProjection_isQuotientMap : IsQuotientMap rgFourierProjection := by
  let Q := AddCircle (2 * Real.pi)
  have hop : IsOpenMap (fun x : ℝ => (x : Q)) := QuotientAddGroup.isOpenMap_coe
  have hcont : Continuous (fun x : ℝ => (x : Q)) := continuous_quotient_mk'
  exact (hop.prodMap hop).isQuotientMap (hcont.prodMap hcont) rgFourierProjection_surjective

private theorem rgFourierProjection_add (x y : ℝ × ℝ) :
    rgFourierProjection (x + y) = rgFourierProjection x + rgFourierProjection y := by
  apply Prod.ext <;> simp [rgFourierProjection]

private theorem rgFourierProjection_add_period (x : ℝ × ℝ) (m n : ℤ) :
    rgFourierProjection (x + (2*Real.pi*(m : ℝ), 2*Real.pi*(n : ℝ))) =
      rgFourierProjection x := by
  have h (j : ℤ) : ((2*Real.pi*(j : ℝ) : ℝ) : AddCircle (2*Real.pi)) = 0 := by
    rw [show (2*Real.pi*(j : ℝ)) = j • (2*Real.pi) by rw [zsmul_eq_mul, mul_comm],
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [rgFourierProjection_add]
  change rgFourierProjection x + (_, _) = _
  rw [h m, h n]
  exact add_zero _

private theorem rgDressedDispersion_eq_of_projection_eq (P : PhysicalDispersionSetup)
    {x y : ℝ × ℝ} (h : rgFourierProjection x = rgFourierProjection y) :
    physicalDressedDispersion P x = physicalDressedDispersion P y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (x.1 : AddCircle (2*Real.pi)) = y.1 at h₁
  change (x.2 : AddCircle (2*Real.pi)) = y.2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  have hxy : x = y + (2*Real.pi*(m : ℝ), 2*Real.pi*(n : ℝ)) := by
    rw [zsmul_eq_mul] at hm hn
    apply Prod.ext
    · change x.1 = y.1 + 2*Real.pi*(m : ℝ)
      linarith
    · change x.2 = y.2 + 2*Real.pi*(n : ℝ)
      linarith
  rw [hxy, physicalDressedDispersion_periodic]

/-- The matched dispersion descended through the reciprocal periods. -/
noncomputable def rgDressedFourierDispersion (P : PhysicalDispersionSetup) (q : FourierTorus) : ℂ :=
  physicalDressedDispersion P (Classical.choose (rgFourierProjection_surjective q))

/-- The quotient symbol equals the physical dressed symbol on every real lift. -/
@[simp] theorem rgDressedFourierDispersion_projection (P : PhysicalDispersionSetup) (k : ℝ × ℝ) :
    rgDressedFourierDispersion P (rgFourierProjection k) = physicalDressedDispersion P k :=
  rgDressedDispersion_eq_of_projection_eq P
    (Classical.choose_spec (rgFourierProjection_surjective (rgFourierProjection k)))

/-- Continuity of the actual periodic quotient symbol. -/
theorem rgDressedFourierDispersion_continuous (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    Continuous (rgDressedFourierDispersion (F.physicalSetup y)) := by
  apply rgFourierProjection_isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def, rgDressedFourierDispersion_projection]
  have hsetup : F.physicalSetup y = dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
      (F.toSmall.sourceParameter y) := by rfl
  rw [hsetup]
  exact (F.toSmall.physicalDressedDispersion_isGevreyTwo y).1.continuous

/-- The two zeros of the matched symbol on the Fourier torus
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_zero_iff (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : FourierTorus) :
    rgDressedFourierDispersion (F.physicalSetup y) q = 0 ↔
      q = rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup y)) ∨
      q = rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup y)) := by
  let P := F.physicalSetup y
  obtain ⟨k, rfl⟩ := rgFourierProjection_surjective q
  rw [rgDressedFourierDispersion_projection, F.zeroSet_on_torus]
  constructor
  · rintro (⟨m,n,rfl⟩ | ⟨m,n,rfl⟩)
    · exact Or.inl (rgFourierProjection_add_period _ m n)
    · exact Or.inr (rgFourierProjection_add_period _ m n)
  · intro h
    have hz : rgDressedFourierDispersion P (rgFourierProjection k) = 0 := by
      rcases h with h | h
      · rw [h, rgDressedFourierDispersion_projection]
        exact (F.zeroSet_on_torus y _).2 (Or.inl ⟨0,0,by simp⟩)
      · rw [h, rgDressedFourierDispersion_projection]
        exact (F.zeroSet_on_torus y _).2 (Or.inr ⟨0,0,by simp⟩)
    exact (F.zeroSet_on_torus y k).mp ((rgDressedFourierDispersion_projection P k).symm.trans hz)

/-- A common lower comparison in the neighborhood of either moving zero
on the Fourier torus (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_localLower (F : DressedDispersionSourceExactZeroFamily) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ (y : DressedSourceParameter F.s₀.1 F.bStar) (q p : FourierTorus),
        let P := F.physicalSetup y
        (p = rgFourierProjection (physicalDispersionPlusCenter P) ∨
          p = rgFourierProjection (physicalDispersionMinusCenter P)) →
        dist q p < r → c * dist q p ≤ ‖rgDressedFourierDispersion P q‖ := by
  obtain ⟨r,c,hr,hc,hcmp⟩ := F.toSmall.uniformBothZeroLowerBounds
  refine ⟨r,c,hr,hc,?_⟩
  intro y q p P hp hq
  obtain ⟨v, hv, hvnorm⟩ := exists_rgFourierProjection_norm_eq_dist q p
  have hball : v ∈ Metric.ball (0 : ℝ × ℝ) r := by
    simpa only [Metric.mem_ball, dist_zero_right, hvnorm] using hq
  have hdist : dist q p ≤ momentumNorm v := by rw [← hvnorm]; exact momentumProductNorm_le v
  have hproj (a : ℝ × ℝ) (ha : rgFourierProjection a = p) :
      rgFourierProjection (a + v) = q := by
    rw [rgFourierProjection_add, ha, hv]
    abel
  refine (mul_le_mul_of_nonneg_left hdist hc.le).trans ?_
  rcases hp with hp | hp
  · rw [← hproj _ hp.symm, rgDressedFourierDispersion_projection]
    exact (hcmp y v hball).1.1
  · rw [← hproj _ hp.symm, rgDressedFourierDispersion_projection]
    exact (hcmp y v hball).2.1

/-- The actual matched dispersion has the global lower comparison used
by the far-grid smoothing estimate. The constant is for one fixed member. -/
theorem rgDressedFourierDispersion_globalLower (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    let P := F.physicalSetup y
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
    ∃ c : ℝ, 0 < c ∧ ∀ q, c * min (dist q p₁) (dist q p₂) ≤ ‖rgDressedFourierDispersion P q‖ := by
  intro P p₁ p₂
  obtain ⟨r,c,hr,hc,hloc⟩ := rgDressedFourierDispersion_localLower F
  exact rgDispersion_globalLowerBound_of_localSimpleZeros _
    (rgDressedFourierDispersion_continuous F y) p₁ p₂
    (fun q => (rgDressedFourierDispersion_zero_iff F y q).mp)
    hr hc (fun p hp q hq => hloc y q p hp hq)

/-- The logarithm of the actual matched symbol differs from the logarithm
of distance to either zero by a bounded amount in its neighborhood
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_logLocalComparison (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    let P := F.physicalSetup y
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ p, p = p₁ ∨ p = p₂ → ∀ q, q ≠ p →
      dist q p < r → |Real.log ‖rgDressedFourierDispersion P q‖ - Real.log (dist q p)| ≤ A := by
  intro P p₁ p₂
  let μ := physicalDressedDispersion P
  have hgev : IsGevreyTwo μ := by
    change IsGevreyTwo (physicalDressedDispersion (F.physicalSetup y))
    rw [show F.physicalSetup y = dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
      (F.toSmall.sourceParameter y) by rfl]
    exact F.toSmall.physicalDressedDispersion_isGevreyTwo y
  obtain ⟨C,R,hC,hR,hjet⟩ := hgev.2
  have hderiv (k : ℝ × ℝ) : ‖fderiv ℝ μ k‖ ≤ C * R := by
    simpa using hjet 1 k
  obtain ⟨r,c,hr,hc,hlower⟩ := rgDressedFourierDispersion_localLower F
  refine ⟨r, max |Real.log c| |Real.log (C*R)|, hr, (abs_nonneg _).trans (le_max_left _ _),
    fun p hp q hqp hdist => ?_⟩
  have hDzero : rgDressedFourierDispersion P p = 0 :=
    (rgDressedFourierDispersion_zero_iff F y p).2 hp
  obtain ⟨x, hx⟩ := rgFourierProjection_surjective p
  obtain ⟨v, hv, hvnorm⟩ := exists_rgFourierProjection_norm_eq_dist q p
  have hxv : rgFourierProjection (x + v) = q := by
    rw [rgFourierProjection_add, hx, hv]
    abel
  have hμzero : μ x = 0 := by
    change physicalDressedDispersion P x = 0
    rw [← rgDressedFourierDispersion_projection P x, hx]
    exact hDzero
  have huv : ‖μ (x + v) - μ x‖ ≤ C * R * ‖(x + v) - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun k _ => hgev.1.differentiable (by simp) k) (fun k _ => hderiv k)
      (mem_univ _) (mem_univ _)
  have hupper : ‖rgDressedFourierDispersion P q‖ ≤ C * R * dist q p := by
    rw [hμzero, sub_zero, add_sub_cancel_left, hvnorm] at huv
    rw [← hxv, rgDressedFourierDispersion_projection]
    simpa only [hxv] using huv
  exact rgLogDispersion_localComparison_of_normBounds (dist_pos.mpr hqp) hc (mul_pos hC hR)
    (hlower y q p hp hdist) hupper

end TiltedIsing.Impl.Transfer

end
