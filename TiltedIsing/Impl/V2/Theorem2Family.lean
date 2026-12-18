-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem2Reduction
import all TiltedIsing.Impl.V2.Theorem2FamilyCoefficients
import TiltedIsing.Impl.V2.ContractibleLiftRootCount
import TiltedIsing.Impl.RG.TorusFatProjection
import TiltedIsing.Impl.RG.HmsosRgShapeCollection
import TiltedIsing.Impl.RG.TorusFirstStepImagePeriodLift
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import TiltedIsing.Impl.RG.HmsosRgInputThinCount
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods
import TiltedIsing.Impl.Transfer.InterfaceActualRgFamilyLiftFirst

public section

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Transfer Filter Topology
open scoped Classical

noncomputable section

private def typicalGas {c₀ : ℝ} {ε R : ℝ → ℝ} {c : ℝ → PlanePattern → ℝ}
    (hc : TypicalBounds c₀ ε R c) (β : ℝ) : GasCoeff :=
  if h : 0 < β then ⟨c β, (hc β h).1, (hc β h).2.1⟩
  else ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

private def thinEnvelope (c₀ β : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-c₀ * β ^ (2 / 5 : ℝ) * m)

private def fatEnvelope (c₀ β : ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  max (a - thinEnvelope c₀ β m) 0

private theorem fatEnvelope_le {c₀ β : ℝ} {m : ℕ} {a qt qf : ℝ}
    (ha : a ≤ qt + qf) (ht : qt ≤ thinEnvelope c₀ β m) (hf : 0 ≤ qf) :
    fatEnvelope c₀ β m a ≤ qf :=
  max_le (by linarith) hf

/-- The typical coefficients on a fixed compact collection of positive slopes. -/
private def typicalSlice (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (C : ℝ) (hC : 0 < C) (hshape : ∀ T ∈ hmsosRgTori K, rgTorusShapeNorm T ≤ C)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (ε R : ℝ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (c : ℝ → PlanePattern → ℝ) (hc : TypicalBounds c₀ ε R c) :
    RGAdmissible (ℝ × ℝ) := by
  let gas := typicalGas hc
  let eps (β : ℝ) := max (ε β) β⁻¹
  have eps_pos {β : ℝ} (h : 0 < β) : 0 < eps β := (inv_pos.mpr h).trans_le (le_max_right _ _)
  let pf (β : ℝ) (Q : RGPlanarPattern) :=
    fatEnvelope c₀ β (rgPlanarPatternSize Q) (planeCoefficient (gas β).1 Q)
  let tt (β : ℝ) {T : RGTorusShape} (P : RGTorusPattern T) :=
    if IsContractible T P then thinEnvelope c₀ β (rgTorusPatternSize P) else 0
  let tf (β : ℝ) {T : RGTorusShape} (P : RGTorusPattern T) :=
    max (torusCoefficient (gas β) T P - tt β P) 0
  let Fat (β : ℝ) (Q : RGPlanarPattern) := 0 < pf β Q
  have pf_translate {β : ℝ} (Q Q' : RGPlanarPattern)
      (h : rgPlanarTranslationRelated Q Q') : pf β Q = pf β Q' := by
    obtain ⟨t, ht⟩ := h
    have he : Q' = firstBulkTranslatePattern t Q :=
      hmsosRgPlanarEdges_injective (by
        rw [firstBulkTranslatePattern_edges]
        apply Finset.coe_injective
        rw [Finset.coe_image, hmsosRgPlanarEdges_coe, hmsosRgPlanarEdges_coe, ht])
    have hs : rgPlanarPatternSize Q' = rgPlanarPatternSize Q := by
      rw [he, torusFirstStep_translatePattern_size]
    dsimp only [pf]
    rw [hs, planeCoefficient_translation (gas β).2.2 Q Q' ⟨t, ht⟩]
  have pf_bounds {β : ℝ} (hb : 0 < β) := (hc β hb).2.2
  have pf_witness {β : ℝ} (hb : 0 < β) :=
    Classical.choose_spec (Classical.choose_spec (pf_bounds hb))
  have pf_inherits {β : ℝ} (hb : 0 < β) (Q : RGPlanarPattern) :
      (∃ he : HmsosRgPlanarExtendable Q, pf β Q ≤
        Classical.choose (Classical.choose_spec (pf_bounds hb)) ⟨Q, he⟩) ∨ pf β Q = 0 := by
    by_cases he : HmsosRgPlanarExtendable Q
    · left
      refine ⟨he, ?_⟩
      have h := (pf_witness hb).2.1 ⟨Q, he⟩
      dsimp only [pf, gas]
      rw [typicalGas, dite_eq_left hb, planeCoefficient, dite_eq_left he]
      exact fatEnvelope_le h.1 h.2.1 ((pf_witness hb).1 ⟨Q, he⟩).2
    · right
      simp [pf, planeCoefficient, he, fatEnvelope, thinEnvelope, (Real.exp_pos _).le]
  have fat_data {β Q} (hb : 0 < β) (hf : Fat β Q) :
      c₀ * Real.sqrt β ≤ rgPlanarPatternSize Q ∧
      ∃ (he : 0 < ε β) (hr : 0 < R β), IsFatSupportPattern ⟨ε β, he⟩ ⟨R β, hr⟩ Q.1 := by
    rcases pf_inherits hb Q with ⟨he, hle⟩ | hz
    · exact (pf_witness hb).2.2.1 ⟨Q, he⟩ (hf.trans_le hle)
    · exact ((ne_of_gt hf) hz).elim
  have pf_count {β : ℝ} (hb : 0 < β) (root : HexVertex) (m : ℕ) :
      (rgPlanarRootedPatterns root m (Fat β)).Finite ∧
      ((rgPlanarRootedPatterns root m (Fat β)).ncard : ℝ) ≤ Real.exp (eps β * m) := by
    have hcount := (pf_witness hb).2.2.2 root m
    have hsub : rgPlanarRootedPatterns root m (Fat β) ⊆
        rgPlanarRootedPatterns root m (fun Q ↦ ∃ he : HmsosRgPlanarExtendable Q,
          0 < Classical.choose (Classical.choose_spec (pf_bounds hb)) ⟨Q, he⟩) := by
      rintro Q ⟨hs, hf, hroot⟩
      rcases pf_inherits hb Q with ⟨he, hle⟩ | hz
      · exact ⟨hs, ⟨he, hf.trans_le hle⟩, hroot⟩
      · exact ((ne_of_gt hf) hz).elim
    refine ⟨hcount.1.subset hsub, ?_⟩
    exact ((Nat.cast_le.mpr (Set.ncard_le_ncard hsub hcount.1)).trans hcount.2).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have pf_exp {β : ℝ} (hb : 0 < β) (Q : RGPlanarPattern) :
      pf β Q ≤ Real.exp (eps β * rgPlanarPatternSize Q) := by
    rcases pf_inherits hb Q with ⟨he, hle⟩ | hz
    · exact (hle.trans ((pf_witness hb).2.1 ⟨Q, he⟩).2.2).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · rw [hz]
      positivity
  have fat_shape {β Q} (hb : 0 < β) (hr : 0 < R β) (hf : Fat β Q) :
      IsFatSupportPattern ⟨eps β, eps_pos hb⟩ ⟨2 * R β / 2, by linarith⟩ Q.1 := by
    obtain ⟨_, he, _, hfat⟩ := fat_data hb hf
    refine ⟨hfat.1, ?_⟩
    have heq : (⟨2 * R β / 2, by linarith⟩ : {x : ℝ // 0 < x}) = ⟨R β, hr⟩ :=
      Subtype.ext (by ring)
    rw [heq]
    exact IsFat.mono_error hfat.2 (le_max_left _ _)
  let TorusFat (β : ℝ) {T : RGTorusShape} (P : RGTorusPattern T) :=
    IsContractible T P ∧ ∃ Q, torusFirstStepPlanarPatternProjection T Q = some P ∧ Fat β Q
  have tf_eq {β : ℝ} {T : RGTorusShape} {P : RGTorusPattern T} {Q : RGPlanarPattern}
      (hP : IsContractible T P) (hQ : torusFirstStepPlanarPatternProjection T Q = some P) :
      tf β P = pf β Q := by
    simp only [tf, tt, ite_eq_left hP, pf, fatEnvelope, projection_size hQ, torusCoefficient_eq_of_contractible (gas β) hP hQ]
  have tf_zero {β : ℝ} {T : RGTorusShape} {P : RGTorusPattern T}
      (hP : ¬ IsContractible T P) : tf β P = 0 := by
    dsimp only [tf]
    rw [torusCoefficient, dite_eq_right (fun h ↦ hP h.1)]
    simp [tt, hP]
  let cstar := 1 / (6 * C)
  have cstar_pos : 0 < cstar := by dsimp [cstar]; positivity
  have small_lift (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
      (hs : (rgTorusPatternSize P : ℝ) < cstar * ((T.scale : ℕ) : ℝ)) :
      IsContractible T P := fun hw ↦ hs.not_ge (rgTorusPattern_systole C hC (hshape T hT) P hw)
  let lift (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
      (hs : (rgTorusPatternSize P : ℝ) < cstar * ((T.scale : ℕ) : ℝ)) :=
    Classical.choose (exists_projection_of_contractible P (small_lift T hT P hs))
  have hlift T hT P hs : torusFirstStepPlanarPatternProjection T (lift T hT P hs) = some P :=
    Classical.choose_spec (exists_projection_of_contractible P (small_lift T hT P hs))
  refine {
    parameterRange := K
    parameterRange_compact := hK.1
    betaRange := {β | 0 < β ∧ 0 < R β}
    beta_positive := fun β hβ ↦ hβ.1
    tori := hmsosRgTori K
    shapeConstant := C
    shapeConstant_pos := hC
    bounded_shape := hshape
    diagonalTori := hmsosRgDiagonalTori K
    contains_diagonal := hmsosRgTori_contains_diagonal K
    planarCoefficient := fun β _ ↦ planeCoefficient (gas β).1
    torusCoefficient := fun β _ T _ ↦ torusCoefficient (gas β) T
    planar_translation_invariant := fun β _ _ _ ↦ planeCoefficient_translation (gas β).2.2
    torus_translation_invariant := fun β _ _ _ T _ ↦ torusCoefficient_translation (gas β) T
    torusWeight_positive := fun β _ _ _ T _ M ↦ coefficientCompletion_pos (gas β) T M.1
    c₀ := c₀
    C₀ := 20736
    c₀_pos := hc₀
    C₀_pos := by norm_num
    epsilon := eps
    epsilon_pos := fun _ hβ ↦ eps_pos hβ.1
    epsilon_tendsto_zero := by simpa [eps] using hε.max tendsto_inv_atTop_zero
    fatRadius := fun β ↦ 2 * R β
    fatRadius_pos := fun _ hβ ↦ mul_pos (by norm_num) hβ.2
    fatRadius_tendsto_top := hR.const_mul_atTop (by norm_num)
    fatSize := fun β ↦ c₀ * Real.sqrt β
    fatSize_lower := fun _ _ ↦ le_rfl
    planarThin := fun _ _ _ ↦ True
    planarFat := fun β _ ↦ Fat β
    planar_classified := fun _ _ _ _ _ ↦ Or.inl trivial
    torusThin := fun _ _ _ _ _ ↦ True
    torusFat := fun β _ _ _ ↦ TorusFat β
    torus_classified := fun _ _ _ _ _ _ _ ↦ Or.inl trivial
    planarThinEnvelope := fun β _ Q ↦ thinEnvelope c₀ β (rgPlanarPatternSize Q)
    planarFatEnvelope := fun β _ ↦ pf β
    torusThinEnvelope := fun β _ _ _ ↦ tt β
    torusFatEnvelope := fun β _ _ _ ↦ tf β
    planar_fat_envelope_support := fun _ _ _ _ _ h ↦ lt_of_le_of_ne (le_max_right _ _) h.symm
    torus_fat_envelope_support := ?_
    planar_envelopes_nonneg := fun _ _ _ _ _ ↦ ⟨(Real.exp_pos _).le, le_max_right _ _⟩
    planar_coefficient_envelope := ?_
    planar_thin_envelope := fun _ _ _ _ _ ↦ le_rfl
    planar_fat_envelope := fun β hβ _ _ ↦ pf_exp hβ.1
    planar_thin_root_count := ?_
    planar_fat_size := fun β hβ _ _ Q hf ↦ (fat_data (Q := Q) hβ.1 hf).1
    planar_fat_shape := fun β hβ _ _ Q hf ↦ fat_shape (Q := Q) hβ.1 hβ.2 hf
    planar_fat_root_count := fun _ hβ _ _ root m ↦ (pf_count hβ.1 root m).2
    torus_envelopes_nonneg := ?_
    torus_coefficient_envelope := ?_
    torus_thin_envelope := ?_
    torus_fat_envelope := ?_
    torus_thin_root_count := ?_
    torus_fat_size := ?_
    torus_fat_shape := ?_
    torus_fat_root_count := ?_
    cstar := cstar
    cstar_pos := cstar_pos
    planarLift := lift
    planarLift_projects := fun T hT P hs ↦ projection_edges (hlift T hT P hs)
    planarLift_size := fun T hT P hs ↦ projection_size (hlift T hT P hs)
    common_bulk_coefficients := fun β _ _ _ T hT P hs ↦
      torusCoefficient_eq_of_contractible (gas β) (small_lift T hT P hs) (hlift T hT P hs) }
  · intro β _ _ _ T _ P hp
    have hP : IsContractible T P := by
      by_contra hn
      exact hp (tf_zero hn)
    obtain ⟨Q, hQ⟩ := exists_projection_of_contractible P hP
    exact ⟨hP, Q, hQ, lt_of_le_of_ne (le_max_right _ _) ((tf_eq hP hQ).symm ▸ hp).symm⟩
  · intro β _ _ _ Q
    rw [abs_of_nonneg (planeCoefficient_nonneg (gas β).2.1 Q)]
    dsimp only [pf, fatEnvelope]
    linarith [le_max_left (planeCoefficient (gas β).1 Q -
      thinEnvelope c₀ β (rgPlanarPatternSize Q)) 0]
  · intro β _ _ _ root m
    exact_mod_cast hmsosRgPlanar_all_count root m (fun _ ↦ True)
  · intro β _ _ _ T _ P
    exact ⟨by dsimp only [tt]; split_ifs <;> first | exact (Real.exp_pos _).le | exact le_rfl,
      le_max_right _ _⟩
  · intro β _ _ _ T _ P
    rw [abs_of_nonneg (torusCoefficient_nonneg (gas β) T P)]
    dsimp only [tf]
    linarith [le_max_left (torusCoefficient (gas β) T P - tt β P) 0]
  · intro β _ _ _ T _ P
    dsimp only [tt]
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · intro β hβ _ _ T _ P
    by_cases hP : IsContractible T P
    · obtain ⟨Q, hQ⟩ := exists_projection_of_contractible P hP
      rw [tf_eq hP hQ, projection_size hQ]
      exact pf_exp hβ.1 Q
    · rw [tf_zero hP]
      positivity
  · intro β _ _ _ T hT root m
    let p := hmsosRgShapePeriods T hT
    have hcount := hmsosRgRootedPatternCount T p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) root m (fun _ ↦ True)
    exact_mod_cast hcount.trans (Nat.pow_le_pow_left (by norm_num) _)
  · rintro β hβ _ _ T _ P ⟨_, Q, hQ, hf⟩
    rw [projection_size hQ]
    exact (fat_data (Q := Q) hβ.1 hf).1
  · rintro β hβ _ _ T _ P ⟨_, Q, hQ, hf⟩
    exact rgIsFatTorusPattern_of_planarProjection hQ (fat_shape (Q := Q) hβ.1 hβ.2 hf)
  · intro β hβ _ _ T _ root m
    obtain ⟨root', hroot⟩ := quotientHex_surjective _ root
    have hcount := pf_count hβ.1 root' m
    have hn := rgTorusRootedPatterns_ncard_le_planar root root' hroot m (Fat β)
      (fun Q Q' h hQ ↦ by
        change 0 < pf β Q'
        rwa [← pf_translate Q Q' h]) hcount.1
    refine ((Nat.cast_le.mpr hn).trans hcount.2).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Admit the typical pattern gas to the coefficient RG theorem (the proof of Theorem 2 [`thm:rg-typical`]). -/
theorem rgTypicalFamilyAdmission : RgTypicalFamilyAdmissionStatement := by
  intro a b d ha hb hd η S hη hS f hf
  let slopes : Set (ℝ × ℝ) := {(a, b)}
  have hslopes : CompactPositiveSlopes slopes := by
    refine ⟨isCompact_singleton, ?_⟩
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    exact ⟨ha, hb⟩
  obtain ⟨K, hK, hneighborhood⟩ := interfaceLiftFirst_positiveSlopeNeighborhood slopes hslopes
  obtain ⟨C, hC, hshape⟩ := hmsosRgTori_bounded K hK
  let D := typicalSlice K hK C hC hshape d hd η S hη hS f hf
  let F : Family :=
    ⟨TemperatureIndexedFamily.constant D, slopes, hneighborhood.trans interior_subset, none⟩
  have hβ : ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange :=
    (eventually_gt_atTop 0).and (hS.eventually_gt_atTop 0)
  refine ⟨F, ⟨hslopes, ?_, hβ, ?_⟩, rfl, ?_⟩
  · exact ⟨hmsosRgTori K, C, hshape, Eventually.of_forall (fun _ ↦ ⟨0, fun _ _ ↦ Iff.rfl⟩)⟩
  · refine ⟨interior K, mem_nhdsSet_iff_forall.mpr
      (fun p hp ↦ isOpen_interior.mem_nhds (hneighborhood hp)), ?_⟩
    exact Eventually.of_forall (fun _ ↦ ⟨1000, fun n A B hn h ↦ ⟨hn, interior_subset h⟩⟩)
  · intro β hβ
    have hpos : 0 < β := hβ.1
    refine ⟨fun Q ↦ ?_, fun T hT P ↦ ?_, ?_⟩
    · change planeCoefficient (typicalGas hf β).1 Q = _
      rw [typicalGas, dite_eq_left hpos]
    · change torusCoefficient (typicalGas hf β) T P = _
      rw [typicalGas, dite_eq_left hpos]
    · intro n A B hdiag
      change coefficientRgSelectedDiagonalTorus D n A B hdiag = _
      let T := coefficientRgSelectedDiagonalTorus D n A B hdiag
      have hT : T ∈ hmsosRgTori K := coefficientRgSelectedDiagonalTorus_mem D n A B hdiag
      have hn : T.scale = n := (Classical.choose_spec (D.contains_diagonal _ hdiag)).2.1
      have hL := coefficientRgSelectedDiagonalTorus_lattice D n A B hdiag
      have hp := hmsosRgShapePeriods_eq_of_scale_lattice K T hT n A B hn hL
      simpa only [hp] using (hmsosRgShapePeriods_spec T hT).2

end

end TiltedIsing.V2
