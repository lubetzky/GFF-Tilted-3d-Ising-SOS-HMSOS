-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffWindowLaw
public import TiltedIsing.Impl.Ising.ContourKernelLocalityCovariance
public import TiltedIsing.Impl.Ising.IsingContourKernelLocalityVersionsStatement
import Mathlib.Tactic

/-! # Per-translate total-variation estimate for the rooted window

For the `k`-th translate of the rooted interface, the finite-cylinder conditional window law is
within `C |A| e^{-c β r}` of the kernel `𝒦_Γ(I)|_A` of `prop:ising-contour-kernel`, whenever the
radius-`r` local contours around the window `A + k` lie in the physical finite-height carrier
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Ising.MatchingCylinder
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

theorem jointLimitTV_le_card_mul_of_singleton {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ ν : Measure X) (ε : ℝ)
    (h : ∀ x, |μ.real {x} - ν.real {x}| ≤ ε) :
    jointLimitTV μ ν ≤ (Fintype.card X : ℝ) * ε := by
  unfold jointLimitTV
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _x : X, ε := Finset.sum_le_sum fun x _ => h x
    _ = _ := by simp

/-- The window placement map `a ↦ φ a` pulls back a quotient-window spin configuration. -/
def jointWindowPullbackOf {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (A : Finset Cube) (A' : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (φ : A → CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (hφ : ∀ a, φ a ∈ A') :
    (A' → Bool) → (A → Bool) :=
  fun s a => s ⟨φ a, hφ a⟩

/-- **Per-translate estimate, matching-cylinder form.** The finite-height gas window law of a
reference, pulled back to a planar window along a placement `φ`, is within
`2 · 2^{|A'|} C |A'| e^{-c β r}` of the local-limit kernel window, as soon as the radius-`r` local
contours lie in the finite-height carrier. -/
theorem isingJointWindow_gasWindow_tv_le_kernel :
    ∃ β₀ C c : ℝ, ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β) (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
        (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
        (A : Finset Cube)
        (A' : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
        (φ : A → CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (hφ : ∀ a, φ a ∈ A')
        (r : ℕ),
        matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A' r ⊆
          matchingSectorFiniteHeightReferenceCutoff M hM H reference →
        jointLimitTV
          (((matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference A').toMeasure).map
            (jointWindowPullbackOf A A' φ hφ))
          ((matchingSectorFixedReferenceLocalLimitJointMeasure β (le_trans hβ₀ hβ)
              n Θ₁ Θ₂ M reference).map (fun p => fun a : A => p.1 (φ a))) ≤
          2 * ((Fintype.card (A' → Bool) : ℝ) *
            (C * (A'.card : ℝ) * Real.exp (-c * β * r))) := by
  obtain ⟨β₁, C₁, c₁, hβ₁, hC₁, hc₁, hlocalTV⟩ :=
    matchingSectorFiniteHeightReferenceWindowTV_local
  obtain ⟨β₂, hβ₂L, C₂, c₂, hβ₂, hC₂, hc₂, hevent⟩ :=
    matchingSectorLocalLimitWindow_eventDifference_le_local
  let β₀ := max β₁ β₂
  let C := max C₁ C₂
  let c := min c₁ c₂
  have hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    hβ₂L.trans (le_max_right _ _)
  refine ⟨β₀, C, c, hβ₀L, lt_of_lt_of_le hβ₁ (le_max_left _ _),
    lt_of_lt_of_le hC₁ (le_max_left _ _), lt_min hc₁ hc₂, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM H reference A A' φ hφ r hlocal
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans hβ
  have hβpos : 0 ≤ β := le_trans hβ₁.le hβ1
  let Lim := matchingSectorFixedReferenceLocalLimitJointMeasure β (le_trans hβ₀L hβ)
    n Θ₁ Θ₂ M reference
  haveI : IsProbabilityMeasure Lim :=
    matchingSectorFixedReferenceLocalLimitJointMeasure_probability β (le_trans hβ₀L hβ)
      n Θ₁ Θ₂ M reference
  have hrestrict : Measurable (fun p : (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) ×
      (Empty → Bool) => A'.restrict p.1) :=
    (Finset.measurable_restrict (X := fun _ => Bool) A').comp measurable_fst
  have hplace : Measurable (fun p : (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) ×
      (Empty → Bool) => fun a : A => p.1 (φ a)) :=
    Measurable.of_eval fun a => (measurable_pi_apply (φ a)).comp measurable_fst
  have hpb : Measurable (jointWindowPullbackOf A A' φ hφ) := measurable_of_countable _
  let ν : Measure (A' → Bool) := Lim.map (fun p => A'.restrict p.1)
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let μ : Measure (A' → Bool) :=
    (matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference A').toMeasure
  let lloc := matchingSectorFixedReferenceLocalWindowMeasure β n Θ₁ Θ₂ M reference A' r
  have hKeq : Lim.map (fun p => fun a : A => p.1 (φ a)) =
      ν.map (jointWindowPullbackOf A A' φ hφ) := by
    unfold ν
    rw [Measure.map_map hpb hrestrict]
    rfl
  rw [hKeq]
  have hcontract := matchingSectorJointLimitTV_map_le μ ν (jointWindowPullbackOf A A' φ hφ) hpb
  have htri := matchingSectorJointLimitTV_triangle μ lloc ν
  have h1 := hlocalTV β hβ1 n Θ₁ Θ₂ M hM H reference A' r hlocal
  have h2 : jointLimitTV lloc ν ≤ (Fintype.card (A' → Bool) : ℝ) *
      (C₂ * (A'.card : ℝ) * Real.exp (-c₂ * β * r)) := by
    apply jointLimitTV_le_card_mul_of_singleton
    intro x
    rw [abs_sub_comm]
    exact hevent β hβ2 n Θ₁ Θ₂ M reference A' r {x}
  have hcc₁ : c ≤ c₁ := min_le_left _ _
  have hcc₂ : c ≤ c₂ := min_le_right _ _
  have hexp1 : Real.exp (-c₁ * β * r) ≤ Real.exp (-c * β * r) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hcc₁) hβpos) (Nat.cast_nonneg r)]
  have hexp2 : Real.exp (-c₂ * β * r) ≤ Real.exp (-c * β * r) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hcc₂) hβpos) (Nat.cast_nonneg r)]
  have hcard : (0 : ℝ) ≤ (Fintype.card (A' → Bool) : ℝ) := Nat.cast_nonneg _
  have hA'0 : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
  have hC1 : C₁ ≤ C := le_max_left _ _
  have hC2 : C₂ ≤ C := le_max_right _ _
  have h1' : jointLimitTV μ lloc ≤ (Fintype.card (A' → Bool) : ℝ) *
      (C * (A'.card : ℝ) * Real.exp (-c * β * r)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hcard)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC1 hA'0) hexp1 (Real.exp_nonneg _)
      (mul_nonneg (le_trans hC₁.le hC1) hA'0)
  have h2' : jointLimitTV lloc ν ≤ (Fintype.card (A' → Bool) : ℝ) *
      (C * (A'.card : ℝ) * Real.exp (-c * β * r)) := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hcard)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC2 hA'0) hexp2 (Real.exp_nonneg _)
      (mul_nonneg (le_trans hC₁.le hC1) hA'0)
  linarith [hcontract, htri, h1', h2']

/-- The reference configuration of a physically rooted interface on the matching cylinder. -/
def isingRootedInterfaceReference {n Θ₁ Θ₂ : ℕ+} (J : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool :=
  finiteCylinderConfigDescend
    (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) J.1.1

theorem isingRootedInterfaceReference_mk {n Θ₁ Θ₂ : ℕ+} (J : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (c : Cube) :
    isingRootedInterfaceReference J M (QuotientAddGroup.mk c) = J.1.1 c := by
  obtain ⟨K, hK, _⟩ := J.1.2
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let τ : Cube → Bool := J.1.1
  have hperiod : ∀ v ∈ matchingPeriodLattice P, Function.Periodic τ v := by
    intro v hv c₀
    have hper : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v := by
      apply (Lozenge.mem_physicalLattice n Θ₁ Θ₂ v).mp
      rw [← contourSectorLattice_eq_physicalLattice n Θ₁ Θ₂ M hM]
      exact hv
    exact (TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ K τ hK
      (show TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((c₀ + v) - c₀) by simpa using hper)).symm
  change finiteCylinderConfigDescend P τ (QuotientAddGroup.mk c) = τ c
  exact finiteCylinderConfigDescend_mk P τ hperiod c

/-- The reference of the `k`-th vertical translate is the vertical translate of the reference of
the rooted interface. -/
theorem isingErasureInterfaceReference_bandOfShift {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : PhysicalInterfaceBandShifts J N)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    isingErasureInterfaceReference
        (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) M hM =
      contourKernelPeriodicReferenceTranslate
        (QuotientAddGroup.mk ((0, 0, k.1) : Cube)) (isingRootedInterfaceReference J M) := by
  funext x
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [isingErasureInterfaceReference_mk, contourKernelPeriodicReferenceTranslate,
    ← QuotientAddGroup.mk_sub, isingRootedInterfaceReference_mk J M hM]
  change J.1.1 (c + (0, 0, -k.1)) = J.1.1 (c - (0, 0, k.1))
  congr 1

/-- **Translation covariance of the kernel window, planar form.** The kernel of the translated
reference, read at the window `A + k`, is the kernel of the original reference read at `A`
(the periodic covariance clause, Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem isingJointWindow_kernelShift_eq
    (hcov : ContourKernelPeriodicTranslationCovarianceStatement) :
    ∃ β₀ : ℝ, ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
      ∀ (β : ℝ) (hβ : β₀ ≤ β) (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
        (A : Finset Cube) (k : ℤ),
        (matchingSectorFixedReferenceLocalLimitJointMeasure β (le_trans hβ₀ hβ)
            n Θ₁ Θ₂ M (contourKernelPeriodicReferenceTranslate
              (QuotientAddGroup.mk ((0, 0, k) : Cube)) reference)).map
          (fun p => fun a : A => p.1 (QuotientAddGroup.mk (a.1 + (0, 0, k)))) =
        matchingSectorLocalLimitPlanarPullbackWindowMeasure β (le_trans hβ₀ hβ)
          n Θ₁ Θ₂ M reference A := by
  obtain ⟨β₀, hβ₀, hcovβ⟩ := hcov
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A k
  classical
  let g : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := QuotientAddGroup.mk ((0, 0, k) : Cube)
  let Ā : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    A.image (fun a => (QuotientAddGroup.mk a : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
  have h := hcovβ β hβ n Θ₁ Θ₂ M reference Ā g
  simp only at h
  let A' := Ā.map (contourKernelPeriodicCubeTranslationEquiv g).toEmbedding
  have hmem : ∀ a : A, (QuotientAddGroup.mk (a.1 + (0, 0, k)) :
      CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) ∈ A' := by
    intro a
    refine Finset.mem_map.mpr ⟨QuotientAddGroup.mk a.1, Finset.mem_image_of_mem _ a.2, ?_⟩
    change QuotientAddGroup.mk a.1 + g = _
    simp only [g, ← QuotientAddGroup.mk_add]
  let pb' : (A' → Bool) → (A → Bool) := fun s a => s ⟨QuotientAddGroup.mk (a.1 + (0, 0, k)), hmem a⟩
  have hpb' : Measurable pb' := measurable_of_countable _
  let Lim := fun ref' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool =>
    matchingSectorFixedReferenceLocalLimitJointMeasure β (le_trans hβ₀ hβ) n Θ₁ Θ₂ M ref'
  have hrA : Measurable (fun p : (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) ×
      (Empty → Bool) => Ā.restrict p.1) :=
    (Finset.measurable_restrict (X := fun _ => Bool) Ā).comp measurable_fst
  have hrA' : Measurable (fun p : (CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) ×
      (Empty → Bool) => A'.restrict p.1) :=
    (Finset.measurable_restrict (X := fun _ => Bool) A').comp measurable_fst
  have he : Measurable (contourKernelPeriodicWindowEquiv g Ā) := measurable_of_countable _
  have h1 : (Lim (contourKernelPeriodicReferenceTranslate g reference)).map
      (fun p => fun a : A => p.1 (QuotientAddGroup.mk (a.1 + (0, 0, k)))) =
      ((Lim (contourKernelPeriodicReferenceTranslate g reference)).map
        (fun p => A'.restrict p.1)).map pb' := by
    rw [Measure.map_map hpb' hrA']
    rfl
  have h2 : ((Lim (contourKernelPeriodicReferenceTranslate g reference)).map
      (fun p => A'.restrict p.1)).map pb' =
      (Lim reference).map (fun p => fun a : A => p.1 (QuotientAddGroup.mk a.1)) := by
    rw [← h, Measure.map_map he hrA, Measure.map_map hpb' (he.comp hrA)]
    congr 1
    funext p a
    change p.1 (QuotientAddGroup.mk (a.1 + (0, 0, k)) - g) = p.1 (QuotientAddGroup.mk a.1)
    simp [g]
  rw [h1, h2]
  rfl

/-- **Per-translate estimate** (`prop:ising-joint-cutoff#joint-window`, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). For the
`k`-th admissible translate of the rooted interface `J`, if the index of `k` is at least
`1 + K (ρ + r + 2)` on both sides, the finite-cylinder conditional window law at the rooted
window is within `2 · 2^{|A|} C |A| e^{-c β r}` of the kernel `𝒦_Γ(J)|_A` of
`prop:ising-contour-kernel`. -/
theorem isingJointWindow_translate_tv_le
    (hcov : ContourKernelPeriodicTranslationCovarianceStatement) :
    ∃ β₀ C c : ℝ, ∃ hβ₀ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β) (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
        (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (N : ℕ) (lo hi : ℤ)
        (hfitLo : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N lo)
        (hfitHi : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N hi)
        (k : PhysicalInterfaceBandShifts J N)
        (A : Finset Cube) (ρ r : ℕ)
        (hA : ∀ a ∈ A, |a.1| ≤ ρ ∧ |a.2.1| ≤ ρ ∧ |a.2.2| ≤ ρ)
        (hjLo : 1 + jointWindowSlopeConstant n Θ₁ Θ₂ * ((ρ : ℝ) + r + 2) ≤
          ((k.1 - lo : ℤ) : ℝ))
        (hjHi : 1 + jointWindowSlopeConstant n Θ₁ Θ₂ * ((ρ : ℝ) + r + 2) ≤
          ((hi - k.1 : ℤ) : ℝ)),
        jointLimitTV
          (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N
            (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1)
          (matchingSectorLocalLimitPlanarPullbackWindowMeasure β (le_trans hβ₀ hβ)
            n Θ₁ Θ₂ M (isingRootedInterfaceReference J M) A) ≤
          2 * ((2 : ℝ) ^ A.card * (C * (A.card : ℝ) * Real.exp (-c * β * r))) := by
  obtain ⟨β₁, C, c, hβ₁L, hβ₁, hC, hc, hT1⟩ := isingJointWindow_gasWindow_tv_le_kernel
  obtain ⟨β₂, hβ₂L, hT2⟩ := isingJointWindow_kernelShift_eq hcov
  refine ⟨max β₁ β₂, C, c, hβ₁L.trans (le_max_left _ _),
    lt_of_lt_of_le hβ₁ (le_max_left _ _), hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM J N lo hi hfitLo hfitHi k A ρ r hA hjLo hjHi
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans hβ
  let I := physicalBandErasureInterface (physicalInterfaceBandOfShift J k)
  let A' := jointWindowQuotientImage M A k.1
  let φ : A → CubeClass (contourSectorLattice n Θ₁ Θ₂ M) :=
    fun a => QuotientAddGroup.mk (a.1 + (0, 0, k.1))
  have hφ : ∀ a, φ a ∈ A' := fun a => Finset.mem_image_of_mem _ a.2
  have hlocal := jointWindow_localContours_subset_cutoff_of_margin M hM J N lo hi k.1
    hfitLo hfitHi A ρ r hA hjLo hjHi (isingErasureInterfaceReference I M hM)
  have hLI := isingErasureInterfaceWindowLaw_eq_gas β I M hM A k.1
  have h1 := hT1 β hβ1 n Θ₁ Θ₂ M hM N (isingErasureInterfaceReference I M hM) A A' φ hφ r
    hlocal
  have h2 := hT2 β hβ2 n Θ₁ Θ₂ M (isingRootedInterfaceReference J M) A k.1
  have hbandref : isingErasureInterfaceReference I M hM =
      contourKernelPeriodicReferenceTranslate
        (QuotientAddGroup.mk ((0, 0, k.1) : Cube)) (isingRootedInterfaceReference J M) :=
    isingErasureInterfaceReference_bandOfShift J k M hM
  rw [← hbandref] at h2
  have hcardA' : (Fintype.card (A' → Bool) : ℝ) ≤ (2 : ℝ) ^ A.card := by
    have : Fintype.card (A' → Bool) = 2 ^ A'.card := by simp
    rw [this]
    have hle : A'.card ≤ A.card := Finset.card_image_le
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
  have hcardA'' : (A'.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast (Finset.card_image_le : A'.card ≤ A.card)
  rw [hLI, ← h2]
  refine h1.trans ?_
  have hCnn : 0 ≤ C := hC.le
  have hexp : 0 ≤ Real.exp (-c * β * r) := Real.exp_nonneg _
  have hcardnn : (0 : ℝ) ≤ (Fintype.card (A' → Bool) : ℝ) := Nat.cast_nonneg _
  have hA'nn : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
  have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hinner : C * (A'.card : ℝ) * Real.exp (-c * β * r) ≤
      C * (A.card : ℝ) * Real.exp (-c * β * r) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardA'' hCnn) hexp
  have hinnernn : 0 ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) := by positivity
  have : (Fintype.card (A' → Bool) : ℝ) * (C * (A'.card : ℝ) * Real.exp (-c * β * r)) ≤
      (2 : ℝ) ^ A.card * (C * (A.card : ℝ) * Real.exp (-c * β * r)) :=
    mul_le_mul hcardA' hinner (by positivity) (by positivity)
  linarith

/- Statement — `isingJointWindow_translate_tv_le`
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`], joint spin assertion of `prop:ising-joint-cutoff`).

Premise: `hcov : ContourKernelPeriodicTranslationCovarianceStatement`, the periodic window
covariance clause of `IsingContourKernelLocalityVersionsStatement`
(Proposition 6.25 [`prop:ising-contour-kernel`]). It is used only to pass from the kernel at the
vertically translated reference to the kernel `𝒦_Γ(J)` of the rooted interface.

Conclusion (see the declaration above): there are constants `β₀, C, c > 0`, independent of the
periods, matching, interface, window and cutoff, such that for `β ≥ β₀` and an admissible translate
`k` of the rooted interface `J` whose index satisfies the margin
`1 + K (ρ + r + 2) ≤ min (k - lo) (hi - k)` the finite-cylinder conditional window law at the
rooted window is within `2 · 2^{|A|} C |A| e^{-c β r}` (total variation, `jointLimitTV`) of
`matchingSectorLocalLimitPlanarPullbackWindowMeasure`, i.e. of `𝒦_Γ(J)|_A`.

Source correspondence: `eq:ising-one-sheet-gas` (law identification
`isingErasureInterfaceWindowLaw_eq_gas`), `prop:ising-contour-kernel` cutoff/locality
(`isingJointWindow_gasWindow_tv_le_kernel`, from
`matchingSectorFiniteHeightReferenceWindowTV_local` and
`matchingSectorLocalLimitWindow_eventDifference_le_local`), the margin
(`jointWindow_localContours_subset_cutoff_of_margin`). -/

end TiltedIsing.Impl.Ising

end
