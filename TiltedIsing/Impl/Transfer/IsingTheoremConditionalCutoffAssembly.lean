-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalConditionedWeights
public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalEventWeights

/-! # From the one-sheet normalization estimate to the rooted cylinder law -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open MeasureTheory Filter Topology
open scoped ENNReal

/-- The Ising cylinder conditioned on one sheet, observed after erasure and rooting. -/
def isingOneSheetCylinderRootLaw (β : ℝ) (n a b M : ℕ+) :
    Measure (IsingCutoffRoot n a b) :=
  isingLawOfWeights (fun σ : IsingOneSheetConfig n a b M =>
    Real.exp (-β * (isingEnergy n σ.1.1 : ℝ))) (fun σ => isingCutoffRootOf σ.1)

/-- The one-sheet cylinder measure has exactly the normalized translate weight
of the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. The common partition factor cancels for every event. -/
theorem isingOneSheetCylinderRootLaw_eq (β : ℝ) (n a b M : ℕ+) :
    isingOneSheetCylinderRootLaw β n a b M =
      isingLawOfWeights (fun I : IsingCutoffRoot n a b => isingRootedOneSheetCutoffWeight β n a b M I) id := by
  let c := ENNReal.ofReal (2 * ((M : ℕ) : ℝ) * closedContourPartitionFunction n a b M β *
        Real.exp (-β * torusArea n a b))
  have hcpos : 0 < c := by
    unfold c
    apply ENNReal.ofReal_pos.mpr
    have hZ := closedContourPartitionFunction_pos β n a b M
    positivity
  have hcfin : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hZ := isingOneSheetEventWeight_eq_rootedWeight β n a b M Set.univ
  simp only [Set.indicator_univ] at hZ
  ext E hE
  unfold isingOneSheetCylinderRootLaw
  rw [isingLawOfWeights_apply _ _ _ hE, isingLawOfWeights_apply _ _ _ hE]
  rw [hZ, isingOneSheetEventWeight_eq_rootedWeight]
  let Z : ℝ≥0∞ := ∑' I : IsingCutoffRoot n a b,
    ENNReal.ofReal (isingRootedOneSheetCutoffWeight β n a b M I)
  let R : ℝ≥0∞ := ∑' I : IsingCutoffRoot n a b,
    E.indicator (fun J => ENNReal.ofReal (isingRootedOneSheetCutoffWeight β n a b M J)) I
  change (c * Z)⁻¹ * (c * R) = Z⁻¹ * R
  rw [ENNReal.mul_inv (Or.inl hcpos.ne') (Or.inl hcfin)]
  calc
    _ = c⁻¹ * (c * (Z⁻¹ * R)) := by ac_rfl
    _ = _ := ENNReal.inv_mul_cancel_left hcpos.ne' hcfin

/-- On the infinite-height carrier the source Gibbs energy and the
infinite-height unnormalized mass give the same law. -/
theorem isingSingleSurfaceRootLaw_eq_weights (β : ℝ) (hβ : 0 < β) (n a b : ℕ+) :
    isingSingleSurfaceRootLaw β n a b =
      isingLawOfWeights (fun I : IsingCutoffRoot n a b => isingRootedInfiniteHeightWeight β I)
        id := by
  unfold isingSingleSurfaceRootLaw
  rw [isingLawOfWeights_exp_energy]
  congr 1
  funext I
  unfold isingRootedInfiniteHeightWeight
  congr 1
  field_simp [hβ.ne']
  <;> ring

private theorem finiteCylinderTV (β : ℝ) (n a b : ℕ+) :
    InterfaceEventTotalVariationBound
      (isingFullCylinderRootLaw β n a b)
      (isingOneSheetCylinderRootLaw β n a b (isingJointCutoffHeight n))
      (2 * multipleSurfacesTV n a b (multipleSurfacesCutoff n) β
        (multipleSurfacesKOneWeight_pos n a b (multipleSurfacesCutoff n) β)) := by
  classical
  let N := isingJointCutoffHeight n
  let M := multipleSurfacesCutoff n
  let C := PairRemovalConfig n a b M
  let S := IsingOneSheetConfig n a b M
  let E (σ : C) := Real.exp (-β * (isingEnergy n σ.1 : ℝ))
  haveI : Finite C := Set.finite_coe_iff.mp (tiltedConfigs_finite n a b M)
  haveI : Finite S := Finite.of_injective (fun s : S => (s.1 : C)) Subtype.val_injective
  letI : Fintype C := (tiltedConfigs_finite n a b M).fintype
  letI : Fintype S := Fintype.ofFinite _
  let hK := multipleSurfacesKOneWeight_pos n a b M β
  let p : C → ℝ := multipleSurfacesGibbsMass n a b M β
  let q : C → ℝ := multipleSurfacesConditionalMass n a b M β hK
  have hZ : (∑' σ : C, E σ) = pairRemovalPartitionFunction n a b M β := by
    rw [tsum_fintype]
    rfl
  have hKsum : (∑' σ : S, E σ.1) = multipleSurfacesKOneWeight n a b M β := by
    rw [tsum_subtype]
    unfold multipleSurfacesKOneWeight
    rw [Finset.sum_filter, tsum_fintype]
    apply Finset.sum_congr
    · ext σ
      simp only [Finset.mem_univ]
    · intro σ _
      by_cases h : TiltedIsing.Impl.Erasure.endSeparatingCount n a b M σ = 1
      · have hs : σ ∈ S := h
        simp [Set.indicator_of_mem hs, E, h]
      · have hs : σ ∉ S := h
        simp [Set.indicator_of_notMem hs, h]
  intro B hB
  unfold isingFullCylinderRootLaw isingOneSheetCylinderRootLaw
  rw [isingLawOfWeights_exp_energy]
  change |(isingLawOfWeights E isingCutoffRootOf).real B -
    (isingLawOfWeights (fun σ : S => E σ.1) (fun σ => isingCutoffRootOf σ.1)).real B| ≤ _
  rw [isingLawOfWeights_real_apply _ _ _ hB (fun _ => (Real.exp_pos _).le)
      Summable.of_finite,
    isingLawOfWeights_real_apply _ _ _ hB (fun _ => (Real.exp_pos _).le)
      Summable.of_finite, hZ, hKsum, ← tsum_div_const, ← tsum_div_const]
  let D : Set C := isingCutoffRootOf ⁻¹' B
  have hp (σ : C) : D.indicator E σ / pairRemovalPartitionFunction n a b M β =
      D.indicator p σ := by
    by_cases h : σ ∈ D <;> simp [p, multipleSurfacesGibbsMass, E, h]
  have hq : (∑' σ : S, (D.indicator E σ.1) / multipleSurfacesKOneWeight n a b M β) =
      ∑' σ : C, D.indicator q σ := by
    let F (σ : C) := D.indicator E σ / multipleSurfacesKOneWeight n a b M β
    change (∑' σ : S, F σ.1) = _
    rw [tsum_subtype S F]
    apply tsum_congr
    intro σ
    by_cases hk : TiltedIsing.Impl.Erasure.endSeparatingCount n a b M σ = 1
    · have hs : σ ∈ S := hk
      by_cases h : σ ∈ D <;> simp [F, hs, q, multipleSurfacesConditionalMass, E, h, hk]
    · have hs : σ ∉ S := hk
      by_cases h : σ ∈ D <;> simp [hs, q, multipleSurfacesConditionalMass, h, hk]
  change |(∑' σ : C, D.indicator E σ / _) - (∑' σ : S, D.indicator E σ.1 / _)| ≤ _
  simp_rw [hp, hq, tsum_fintype]
  rw [← Finset.sum_sub_distrib]
  change |∑ σ : C, (D.indicator p σ - D.indicator q σ)| ≤
    2 * ((1 / 2 : ℝ) * ∑ σ : C, |p σ - q σ|)
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun σ _ => by
    by_cases h : σ ∈ D <;> simp [h, abs_nonneg])

/-- An admissible winding sequence lies eventually in a compact rectangle
chosen only from the compact range of its limiting slopes. This supplies
the uniform one-sheet conditioning estimate of the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
theorem isingCylinderRemoval_of_admissibleWinding
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
          ∃ ε : ℕ+ → ℝ, Tendsto ε atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, InterfaceEventTotalVariationBound
              (isingFullCylinderRootLaw β n (Θ n).1 (Θ n).2)
              (isingOneSheetCylinderRootLaw β n (Θ n).1 (Θ n).2
                (isingJointCutoffHeight n)) (ε n) := by
  classical
  let K' := Prod.swap '' K
  have hK' : CompactPositiveSlopes K' :=
    ⟨hK.1.image continuous_swap, by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hK.2 p hp).2, (hK.2 p hp).1⟩⟩
  obtain ⟨a, A, ha, ha₁, hA, hb⟩ := compactPositiveSlopes_bounds K hK
  obtain ⟨b, _, hbpos, hb₁, _, hb'⟩ := compactPositiveSlopes_bounds K' hK'
  let l := min a b / 2
  let u := A + 1
  let J := Set.Icc l u ×ˢ Set.Icc l u
  have hl : 0 < l := div_pos (lt_min ha hbpos) (by norm_num)
  have hJ : IsCompactPositiveSlopeSet J :=
    ⟨isCompact_Icc.prod isCompact_Icc, fun p hp => ⟨hl.trans_le hp.1.1, hl.trans_le hp.2.1⟩⟩
  obtain ⟨_, _, β₀, _, _, hβ₀, hTV⟩ := isingMultipleSurfaces_cutoffTV J hJ
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ
  let s (n : ℕ+) := multipleSurfacesSlope n (Θ n).1 (Θ n).2
  have hs : Tendsto s atTop (𝓝 (θ₁, θ₂)) := hΘ.1.prodMk_nhds hΘ.2
  have hθJ : (θ₁, θ₂) ∈ Set.Ioo l u ×ˢ Set.Ioo l u := by
    obtain ⟨h₁, h₁', h₂'⟩ := hb (θ₁, θ₂) hθ
    have h₂ := (hb' (θ₂, θ₁) ⟨(θ₁, θ₂), hθ, rfl⟩).1
    have hl₁ : l < a := by dsimp [l]; linarith [min_le_left a b]
    have hl₂ : l < b := by dsimp [l]; linarith [min_le_right a b]
    exact ⟨⟨hl₁.trans_le h₁, by dsimp [u]; linarith⟩,
      ⟨hl₂.trans_le h₂, by dsimp [u]; linarith⟩⟩
  have hevent : ∀ᶠ n in atTop, s n ∈ J := by
    filter_upwards [hs.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hθJ)] with n hn
    exact ⟨⟨hn.1.1.le, hn.1.2.le⟩, ⟨hn.2.1.le, hn.2.2.le⟩⟩
  let W (n : ℕ+) := if s n ∈ J then Θ n else (n, n)
  have hJ₁ : (1 : ℝ) ∈ Set.Icc l u := by
    refine ⟨?_, by dsimp [u]; linarith⟩
    dsimp [l]
    linarith [min_le_left a b]
  have hW (n : ℕ+) : multipleSurfacesSlope n (W n).1 (W n).2 ∈ J := by
    by_cases hn : s n ∈ J
    · simpa only [W, ite_eq_left hn] using hn
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      simpa only [W, ite_eq_right hn, multipleSurfacesSlope, div_self hn0] using
        (show (1, 1) ∈ J from ⟨hJ₁, hJ₁⟩)
  let η (n : ℕ+) := multipleSurfacesTV n (W n).1 (W n).2 (multipleSurfacesCutoff n) β
    (multipleSurfacesKOneWeight_pos n (W n).1 (W n).2 (multipleSurfacesCutoff n) β)
  have hη : Tendsto η atTop (𝓝 0) :=
    (hTV (fun n => (W n).1) (fun n => (W n).2) β hβ hW).2.2.2
  refine ⟨fun n => 2 * η n, by simpa using (hη.const_mul 2), ?_⟩
  filter_upwards [hevent] with n hn
  simpa [η, W, hn] using finiteCylinderTV β n (Θ n).1 (Θ n).2

/-- The relative partition estimate controls the full rooted Ising cylinder
comparison after removal of the one-sheet conditioning, the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
theorem isingJointCutoffRootedInterface_of_normalization
    (hNormalization : IsingJointCutoffNormalizationStatement) :
    IsingJointCutoffRootedInterfaceStatement := by
  intro K hK
  obtain ⟨_, βZ, _, hβZ, _, _, hpart⟩ := hNormalization K hK
  obtain ⟨βR, _, hremove⟩ := isingCylinderRemoval_of_admissibleWinding K hK
  refine ⟨max βZ βR, hβZ.trans_le (le_max_left _ _), ?_⟩
  intro β hβ θ₁ θ₂ hθ Θ hΘ
  have hβZ' : βZ ≤ β := (le_max_left _ _).trans hβ
  have hβR' : βR ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hf, hg, hT, _, hη⟩ := hpart β hβZ' θ₁ θ₂ hθ Θ hΘ
  obtain ⟨ε, hε, hfull⟩ := hremove β hβR' θ₁ θ₂ hθ Θ hΘ
  refine ⟨fun n => ε n + 2 * isingJointCutoffRelativeError β Θ n,
    by simpa using hε.add (hη.const_mul 2), ?_⟩
  have hsmall := hη.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hfull, hsmall] with n hfull hn
  let f := isingJointCutoffWeights β (fun m => (Θ m).1) (fun m => (Θ m).2) n
  let g := isingJointInfiniteWeights β (fun m => (Θ m).1) (fun m => (Θ m).2) n
  have hf0 (I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2) : 0 ≤ f I := by
    classical
    change 0 ≤ isingRootedOneSheetCutoffWeight β n (Θ n).1 (Θ n).2
      (isingJointCutoffHeight n) I
    rw [prop_ising_joint_cutoff_rooted_weight]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  have hg0 (I : PhysicalInterfaceRoot n (Θ n).1 (Θ n).2) : 0 ≤ g I := (Real.exp_pos _).le
  have hS : 0 < ∑' I, f I := by
    let D := ∑' I, |f I - g I|
    have hsum : Summable (fun I => |f I - g I|) := by
      simpa only [Real.norm_eq_abs] using ((hf n).sub (hg n)).norm
    have hle : (∑' I, g I) - (∑' I, f I) ≤ D := by
      rw [← (hg n).tsum_sub (hf n)]
      exact ((hg n).sub (hf n)).tsum_le_tsum (fun I => by
        simpa only [neg_sub] using neg_le_abs (f I - g I)) hsum
    have hlt : D < ∑' I, g I := by
      simpa only [one_mul] using (div_lt_iff₀ (hT n)).mp hn
    linarith
  have hweight : InterfaceEventTotalVariationBound
      (isingOneSheetCylinderRootLaw β n (Θ n).1 (Θ n).2 (isingJointCutoffHeight n))
      (isingSingleSurfaceRootLaw β n (Θ n).1 (Θ n).2)
      (2 * isingJointCutoffRelativeError β Θ n) := by
    rw [isingOneSheetCylinderRootLaw_eq, isingSingleSurfaceRootLaw_eq_weights β (hβZ.trans_le hβZ')]
    exact isingEventTV_of_relativeWeightError f g (id : IsingCutoffRoot n _ _ → _)
      hf0 hg0 (hf n) (hg n) hS (hT n)
  refine ⟨?_, ?_⟩
  · rw [isingSingleSurfaceRootLaw_eq_weights β (hβZ.trans_le hβZ')]
    exact isingLawOfWeights_probability g (id : IsingCutoffRoot n _ _ → _)
      hg0 (hg n) (hT n)
  · intro E hE
    let q := (isingOneSheetCylinderRootLaw β n (Θ n).1 (Θ n).2
      (isingJointCutoffHeight n) E).toReal
    exact (abs_sub_le _ q _).trans (add_le_add (hfull E hE) (hweight E hE))

end TiltedIsing.Impl.Transfer
end
