-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosCoefficientRgObligations
import TiltedIsing.Impl.RG.SosRgMarkedTemperatureFamily
import TiltedIsing.Impl.RG.SosRgMarkedGeometry
import TiltedIsing.Impl.RG.HmsosRgInputThinCount
import TiltedIsing.Impl.RG.HmsosRgMarkedEnvelopeInstance
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorSourceComparison

/-! # The native SOS marked record for the general coefficient-RG theorem -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge Sos Transfer Filter Topology
open scoped Classical
noncomputable section

private def emptyMarkedRecord (D : RGAdmissible (ℝ × ℝ))
    (ε R : ℝ → ℝ) (hε : ∀ β, 0 < ε β) (hR : ∀ β, 0 < R β)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop) :
    RGMarkedEnvelopeBounds D where
  marked := fun _ _ _ _ => ∅
  marked_translation_covariant := by simp
  marked_size := by simp
  epsilonMarked := ε
  epsilonMarked_pos := fun β _ => hε β
  epsilonMarked_tendsto_zero := hεlim
  markedRadius := R
  markedRadius_pos := fun β _ => hR β
  markedRadius_tendsto_top := hRlim
  thinEnvelope := fun _ _ _ _ _ _ _ => 0
  fatEnvelope := fun _ _ _ _ _ _ _ => 0
  envelope_nonneg := by simp
  envelope_bound := by
    intros
    rw [rgMarkedOverlapSum_eq_nested]
    simp [rgOuterWitnesses]
  thin_bound := by intros; exact Real.exp_nonneg _
  fat_bound := by intros; exact Real.exp_nonneg _
  envelopes_vanish := by simp
  thin_support_count := by
    intros
    simp [rgTorusRootedPatterns, pow_nonneg D.C₀_pos.le]
  fat_support_shape := by simp
  fat_support_count := by
    intros
    simp [rgTorusRootedPatterns, Real.exp_nonneg]

private structure MarkedPeriod {J : Set (ℝ × ℝ)} {β : ℝ} {cutoff : ℕ}
    {T : RGTorusShape} (_ : T ∈ sosRgTemperatureTori J β cutoff) where
  n : ℕ+
  a : ℕ+
  b : ℕ+
  shape : T = hmsosRgTorusShape n a b
  large : cutoff ≤ (n : ℕ)

private def markedPeriod {J : Set (ℝ × ℝ)} {β : ℝ} {cutoff : ℕ} {T : RGTorusShape}
    (ht : T ∈ sosRgTemperatureTori J β cutoff) : MarkedPeriod ht :=
  let p := Classical.choose ht
  let hp := Classical.choose_spec ht
  ⟨p.1, p.2.1, p.2.2, hp.2.symm, (le_max_right _ _).trans hp.1.1⟩

private theorem MarkedPeriod.lattice {J : Set (ℝ × ℝ)} {β : ℝ} {cutoff : ℕ}
    {T : RGTorusShape} {ht : T ∈ sosRgTemperatureTori J β cutoff} (P : MarkedPeriod ht) :
    rgPeriodLattice T.basis = diagonalLattice P.n P.a P.b :=
  (congrArg (rgPeriodLattice ∘ RGTorusShape.basis) P.shape).trans
    (hmsosRgPeriodBasis_lattice P.n P.a P.b)

private theorem marks_eq_of_periods {β : ℝ} {T : RGTorusShape} {n a b n' a' b' : ℕ+}
    (hn : n' = n) (hL' : rgPeriodLattice T.basis = diagonalLattice n' a' b')
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b) :
    sosRgMarkedPatterns β T hL' = sosRgMarkedPatterns β T hL := by
  subst n'
  obtain ⟨ha, hb⟩ := hmsosRgWindings_eq_of_lattice_eq n a' b' a b (hL'.symm.trans hL)
  subst a'
  subst b'
  rfl

private structure MarkedTorusEstimates (D : RGAdmissible (ℝ × ℝ)) (β ε R : ℝ)
    (he : 0 < ε) (hr : 0 < R) (T : RGTorusShape) (ht : T ∈ D.tori) where
  marks : Finset (RGTorusPattern T)
  covariant : ∀ P Q, rgTorusTranslationRelated T P Q → (P ∈ marks ↔ Q ∈ marks)
  size : ∀ P ∈ marks, D.fatSize β ≤ (rgTorusPatternSize P : ℝ)
  thin : (ℝ × ℝ) → QuotientHexVertex (rgPeriodLattice T.basis) → ℕ →
    Finset (RGTorusEdgeOrbit T) → ℝ
  fat : (ℝ × ℝ) → QuotientHexVertex (rgPeriodLattice T.basis) → ℕ →
    Finset (RGTorusEdgeOrbit T) → ℝ
  parts : ∀ ξ ∈ D.parameterRange, ∀ x s U,
    rgMarkedOverlapSum D β ξ T ht marks x s U = thin ξ x s U + fat ξ x s U ∧
    0 ≤ thin ξ x s U ∧ 0 ≤ fat ξ x s U ∧
    thin ξ x s U ≤ Real.exp (-D.c₀ * β ^ (3 / 10 : ℝ) * (U.card : ℝ)) ∧
    fat ξ x s U ≤ Real.exp (ε * (U.card : ℝ)) ∧
    ((x ∉ rgTorusEdgeFamilySupport U ∨ (U.card : ℝ) < max (s : ℝ) (D.fatSize β)) →
      thin ξ x s U = 0 ∧ fat ξ x s U = 0)
  thinCount : ∀ ξ ∈ D.parameterRange, ∀ x s m,
    ((rgTorusRootedPatterns T x m (fun P => thin ξ x s P.val ≠ 0)).ncard : ℝ) ≤ D.C₀ ^ m
  fatShape : ∀ ξ ∈ D.parameterRange, ∀ x s P,
    fat ξ x s P.val ≠ 0 → rgIsFatTorusPattern T P ⟨ε, he⟩ ⟨R, hr⟩
  fatCount : ∀ ξ ∈ D.parameterRange, ∀ x s m,
    ((rgTorusRootedPatterns T x m (fun P => fat ξ x s P.val ≠ 0)).ncard : ℝ) ≤
      Real.exp ((ε + D.shapeConstant / (T.scale : ℝ)) * (m : ℝ))

private def markedSingletonRecord (D : RGAdmissible (ℝ × ℝ)) (β : ℝ)
    (hB : D.betaRange = {β}) (ε R : ℝ → ℝ) (he : ∀ b, 0 < ε b)
    (hr : ∀ b, 0 < R b) (heL : Tendsto ε atTop (𝓝 0)) (hrL : Tendsto R atTop atTop)
    (E : ∀ T (ht : T ∈ D.tori), MarkedTorusEstimates D β (ε β) (R β) (he β) (hr β) T ht) :
    RGMarkedEnvelopeBounds D := by
  have atβ : ∀ {b}, b ∈ D.betaRange → b = β := by rw [hB]; exact fun h => h
  exact {
    marked := fun _ _ T ht => (E T ht).marks
    marked_translation_covariant := fun _ _ T ht => (E T ht).covariant
    marked_size := fun _ hb _ _ T ht P hP => (atβ hb).symm ▸ (E T ht).size P hP
    epsilonMarked := ε
    epsilonMarked_pos := fun b _ => he b
    epsilonMarked_tendsto_zero := heL
    markedRadius := R
    markedRadius_pos := fun b _ => hr b
    markedRadius_tendsto_top := hrL
    thinEnvelope := fun _ ξ T ht => (E T ht).thin ξ
    fatEnvelope := fun _ ξ T ht => (E T ht).fat ξ
    envelope_nonneg := fun _ _ ξ hξ T ht x s _ U _ =>
      ⟨((E T ht).parts ξ hξ x s U).2.1, ((E T ht).parts ξ hξ x s U).2.2.1⟩
    envelope_bound := fun _ hb ξ hξ T ht x s _ U _ =>
      (atβ hb).symm ▸ ((E T ht).parts ξ hξ x s U).1.le
    thin_bound := fun _ hb ξ hξ T ht x s _ U _ =>
      (atβ hb).symm ▸ ((E T ht).parts ξ hξ x s U).2.2.2.1
    fat_bound := fun _ hb ξ hξ T ht x s _ U _ =>
      (atβ hb).symm ▸ ((E T ht).parts ξ hξ x s U).2.2.2.2.1
    envelopes_vanish := fun _ hb ξ hξ T ht x s _ U _ =>
      (atβ hb).symm ▸ ((E T ht).parts ξ hξ x s U).2.2.2.2.2
    thin_support_count := fun _ _ ξ hξ T ht x s _ => (E T ht).thinCount ξ hξ x s
    fat_support_shape := fun _ hb ξ hξ T ht x s _ P h =>
      (atβ hb).symm ▸ (E T ht).fatShape ξ hξ x s P h
    fat_support_count := fun _ hb ξ hξ T ht x s _ =>
      (atβ hb).symm ▸ (E T ht).fatCount ξ hξ x s }

/-- The native SOS coefficients admit the marked envelope family with
the physical fixed-label marks and the physical history budget.

Statement (Definition 4.3 [`def:rg-admissible`]).
Lean: `sosMarked_nonempty (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
Nonempty (SosMarked K hK)`.
The compact slope set precedes every choice. The `native` field contains
the native coefficient identities and diagonal admission. The `marked`
field supplies all overlap bounds uniformly over roots, thresholds and
connected partial matchings. The `actual` field identifies its marks with
the fixed-label SOS family on the physical diagonal torus (§4 [`sec:model-grassmann`]).
The `budget` field uses equality at the physical history budget (§4 [`sec:model-grassmann`]). -/
theorem sosMarked_nonempty (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Nonempty (SosMarked K hK) := by
  let J := expandedSlopes K hK
  let hJ := expandedSlopes_positive K hK
  obtain ⟨c, hc, w, hwlim, hw⟩ := sosRgMarkedPatterns_count
  let floor := fun β : ℝ => max ⌈β⌉₊ ⌈3 * historyRadius β / c⌉₊
  obtain ⟨F, hF, cut, hdata⟩ := sosRgMarkedTemperatureFamily_exists J hJ floor
  let η := fun β : ℝ => (F.slice β).epsilon β
  let rate := fun β => |η β| + |w β| + F.shapeConstant / β
  have hrate : Tendsto rate atTop (𝓝 0) := by
    simpa only [rate, η, id_eq, add_zero, abs_zero] using
      (F.epsilon_tendsto_zero.abs.add hwlim.abs).add
        (tendsto_const_nhds.div_atTop tendsto_id)
  obtain ⟨e, helim, hnum⟩ := sosRgMarkedNumerical_of_rootedCounts rate hrate
  let ε := fun β => |e β| + (64 * (|η β| + |sosRgMarkedWitnessError β|) +
    32 * |hmsosRgMarkedDelta β|) + Real.exp (-β)
  let R := fun β => max 1 (historyRadius β / 2)
  have he (β : ℝ) : 0 < ε β := by dsimp [ε]; positivity
  have hr (β : ℝ) : 0 < R β := zero_lt_one.trans_le (le_max_left _ _)
  have heL : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero, abs_zero, mul_zero] using
      ((helim.abs.add (((F.epsilon_tendsto_zero.abs.add
        sosRgMarkedWitnessError_tendsto.abs).const_mul 64).add
          (hmsosRgMarkedDelta_tendsto.abs.const_mul 32))).add
          Real.tendsto_exp_neg_atTop_nhds_zero)
  have hrad : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hrL : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _)
      (hrad.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  let Estimates (β : ℝ) (ht : (F.slice β).tori = sosRgTemperatureTori J β (cut β)) :=
    { E : ∀ T (hT : T ∈ (F.slice β).tori),
      MarkedTorusEstimates (F.slice β) β (ε β) (R β) (he β) (hr β) T hT //
      ∀ T (hT : T ∈ (F.slice β).tori),
        (E T hT).marks = sosRgMarkedPatterns β T (markedPeriod (ht ▸ hT)).lattice }
  have hgood : ∀ᶠ β : ℝ in atTop,
      ∃ (hB : (F.slice β).betaRange = {β})
        (ht : (F.slice β).tori = sosRgTemperatureTori J β (cut β)), Nonempty (Estimates β ht) := by
    filter_upwards [hdata, hw, hnum, hrad.eventually_ge_atTop 2]
      with β hdata hw hnum hR
    obtain ⟨hB, ht, _, hcut, hc₀, hC₀, hsize, hradius, _, _⟩ := hdata
    refine ⟨hB, ht, ⟨⟨?_, ?_⟩⟩⟩
    · intro T hT
      let D := F.slice β
      let Q := markedPeriod (ht ▸ hT)
      let marks := sosRgMarkedPatterns β T Q.lattice
      let ct (ξ : ℝ × ℝ) := D.torusThinEnvelope β ξ T hT
      let cf (ξ : ℝ × ℝ) := D.torusFatEnvelope β ξ T hT
      let qt ξ x s U := rgMarkedThinPart (ct ξ) (cf ξ) marks x s (hmsosRgMarkedDelta β) U
      let qf ξ x s U := rgMarkedFatPart (ct ξ) (cf ξ) marks x s (hmsosRgMarkedDelta β) U
      have hβm : β ∈ D.betaRange := hB.symm ▸ Set.mem_singleton β
      have hβ := D.beta_positive β hβm
      have hn : floor β ≤ (Q.n : ℕ) := hcut.trans Q.large
      have hβn : β ≤ (Q.n : ℝ) :=
        (Nat.le_ceil β).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
      have hradn : 3 * historyRadius β / c ≤ (Q.n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      have hsys : historyRadius β ≤ c * flatTorusSystole Q.n Q.a Q.b := by
        have hh := (div_le_iff₀ hc).mp hradn
        have hs := mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third Q.n Q.a Q.b) hc.le
        linarith
      have hall (x : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
          (p : RGTorusPattern T → Prop) :
          ((rgTorusRootedPatterns T x m p).ncard : ℝ) ≤ 729 ^ m := by
        exact_mod_cast hmsosRgRootedPatternCount T Q.n Q.a Q.b Q.lattice x m p
      have hratio : D.shapeConstant / (T.scale : ℝ) ≤ F.shapeConstant / β := by
        have ht : T.scale = Q.n := congrArg RGTorusShape.scale Q.shape
        rw [ht]
        exact (div_le_div_of_nonneg_right (F.shapeConstant_bound β hβm) (by positivity)).trans
          (div_le_div_of_nonneg_left (D.shapeConstant_pos.le.trans (F.shapeConstant_bound β hβm))
            hβ hβn)
      have hcorr : 0 ≤ F.shapeConstant / β :=
        div_nonneg (D.shapeConstant_pos.le.trans (F.shapeConstant_bound β hβm)) hβ.le
      have he₀ : D.epsilon β ≤ rate β := by
        dsimp [rate, η, D] at *
        linarith [le_abs_self ((F.slice β).epsilon β), abs_nonneg (w β)]
      have he₁ : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤ rate β := by
        dsimp only [rate, η] at *
        linarith [le_abs_self (D.epsilon β), abs_nonneg (w β)]
      have hw₁ : w β ≤ rate β := by
        dsimp only [rate]
        linarith [le_abs_self (w β), abs_nonneg (η β)]
      have heε : e β ≤ ε β := by
        dsimp only [ε]
        linarith [le_abs_self (e β), abs_nonneg (η β), abs_nonneg (sosRgMarkedWitnessError β),
          abs_nonneg (hmsosRgMarkedDelta β), Real.exp_nonneg (-β)]
      have bounds (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) :=
        hnum T (ct ξ) (cf ξ) marks
          (fun P => by
            obtain ⟨ht, hf⟩ := D.torus_envelopes_nonneg β hβm ξ hξ T hT P
            refine ⟨ht, hf, ?_, ?_, ?_⟩
            · have h := D.torus_thin_envelope β hβm ξ hξ T hT P
              have hcD : D.c₀ = 1/16 := hc₀
              rw [hcD] at h
              simpa only [ct, neg_mul, Real.rpow_eq_pow] using h
            · exact (D.torus_fat_envelope β hβm ξ hξ T hT P).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he₀ (Nat.cast_nonneg _)))
            · intro hp
              rw [← hsize]
              exact D.torus_fat_size β hβm ξ hξ T hT P
                (D.torus_fat_envelope_support β hβm ξ hξ T hT P hp))
          (fun _ hP => sosRgMarkedPatterns_size hP)
          (fun x m => hall x m _)
          (fun x m => by
            have hsub : rgTorusRootedPatterns T x m (fun P => cf ξ P ≠ 0) ⊆
                rgTorusRootedPatterns T x m (D.torusFat β ξ T hT) :=
              fun P hP => ⟨hP.1, D.torus_fat_envelope_support β hβm ξ hξ T hT P hP.2.1, hP.2.2⟩
            apply (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))).trans
            exact (D.torus_fat_root_count β hβm ξ hξ T hT x m).trans
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he₁ (Nat.cast_nonneg _))))
          (fun x m => (hw hsys T Q.lattice x m).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw₁ (Nat.cast_nonneg _))))
      refine {
        marks := marks
        covariant := sosRgMarkedPatterns_translation Q.lattice
        size := fun _ hP => by
          rw [hsize]
          exact sosRgMarkedPatterns_size hP
        thin := qt
        fat := qf
        parts := ?_
        thinCount := ?_
        fatShape := ?_
        fatCount := ?_ }
      · intro ξ hξ x s U
        obtain ⟨hs, htn, hfn, htb, hfb, hv⟩ := (bounds ξ hξ).1 x s U
        rw [rgMarkedOverlapSum_eq_nested, hc₀, hsize]
        exact ⟨hs, htn, hfn, htb,
          hfb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right heε (Nat.cast_nonneg _))), hv⟩
      · intro ξ _ x s m
        rw [hC₀]
        exact (hall x m _).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      · intro ξ hξ x s P hP
        have heD := D.epsilon_pos β hβm
        have hwD := sosRgMarkedWitnessError_pos hβ hR
        have hd := hmsosRgMarkedDelta_pos hβ
        have hrEq : R β = historyRadius β / 2 := max_eq_right (by linarith)
        let ε₀ : {t : ℝ // 0 < t} := ⟨η β + sosRgMarkedWitnessError β, add_pos heD hwD⟩
        let r : {t : ℝ // 0 < t} := ⟨historyRadius β / 2, by linarith⟩
        have hG := sosRgMarkedFatPart_isFat_of_constituents (ct ξ) (cf ξ) marks x s
          (hmsosRgMarkedDelta β) hd.le ε₀ r
          (fun W hW => rgIsFatTorusPattern_mono_epsilon T W _ _ _
            (le_add_of_nonneg_left heD.le) (sosRgMarkedPatterns_fat hβ hR Q.shape Q.lattice W hW))
          (fun W hW => by
            have hf := D.torus_fat_shape β hβm ξ hξ T hT W
              (D.torus_fat_envelope_support β hβm ξ hξ T hT W hW)
            let rD : {t : ℝ // 0 < t} :=
              ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβm) (by norm_num)⟩
            have hrD : rD = r := Subtype.ext (congrArg (fun t : ℝ => t / 2) hradius)
            rw [show r = rD from hrD.symm]
            exact rgIsFatTorusPattern_mono_epsilon T W _ _ _ (le_add_of_nonneg_right hwD.le) hf)
          P hP
        have hrE : (⟨R β, hr β⟩ : {t : ℝ // 0 < t}) = r := Subtype.ext hrEq
        rw [hrE]
        refine rgIsFatTorusPattern_mono_epsilon T P _ _ _ ?_ hG
        dsimp only [ε₀, ε]
        linarith [le_abs_self (η β), le_abs_self (sosRgMarkedWitnessError β),
          le_abs_self (hmsosRgMarkedDelta β), abs_nonneg (e β), Real.exp_nonneg (-β)]
      · intro ξ hξ x s m
        apply ((bounds ξ hξ).2 x s m).trans
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right
          (heε.trans (le_add_of_nonneg_right (div_nonneg D.shapeConstant_pos.le (by positivity))))
          (Nat.cast_nonneg _)
    · intro T hT
      rfl
  let good (β : ℝ) := ∃ (hB : (F.slice β).betaRange = {β})
    (ht : (F.slice β).tori = sosRgTemperatureTori J β (cut β)), Nonempty (Estimates β ht)
  let slice (β : ℝ) : RGMarkedEnvelopeBounds (F.slice β) :=
    if h : good β then
      markedSingletonRecord (F.slice β) β h.choose ε R he hr heL hrL
        (Classical.choice h.choose_spec.choose_spec).val
    else emptyMarkedRecord (F.slice β) ε R he hr heL hrL
  let marked : CoefficientRgMarkedEnvelopeFamily F := {
    slice := slice
    epsilonMarked_tendsto_zero := heL.congr' (by
      filter_upwards [hgood] with β h
      have hg : good β := h
      rw [show slice β = _ from dite_eq_left hg]
      rfl)
    markedRadius_tendsto_top := hrL.congr' (by
      filter_upwards [hgood] with β h
      have hg : good β := h
      rw [show slice β = _ from dite_eq_left hg]
      rfl) }
  have hKJ : K ⊆ interior J := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2
  have hnative : SosNative K hK F := by
    refine ⟨hF.symm ▸ hKJ.trans interior_subset, ?_, ?_⟩
    · refine ⟨interior J, mem_nhdsSet_iff_forall.mpr (fun p hp => isOpen_interior.mem_nhds (hKJ hp)), ?_⟩
      filter_upwards [hdata, sosRgTemperatureDiagonalTori_eventually J cut] with β h hd
      rw [h.2.2.1]
      obtain ⟨N, hN⟩ := hd
      exact ⟨N, fun n a b hn hs => hN n a b hn (interior_subset hs)⟩
    · filter_upwards [hdata] with β h
      obtain ⟨hb, ht, _, _, _, _, _, _, hp, hq⟩ := h
      exact ⟨hb.symm ▸ Set.mem_singleton β, hp, cut β, ht, hq ht⟩
  refine ⟨⟨F, hnative, marked, ?_, ?_⟩⟩
  · filter_upwards [hgood] with β h
    refine ⟨0, ?_⟩
    intro n a b _ _ hd D T hT hL P
    change P ∈ (slice β).marked β _ T hT ↔ _
    have hgoodβ : good β := h
    rw [show slice β = _ from dite_eq_left hgoodβ]
    let Q := markedPeriod (hgoodβ.choose_spec.choose ▸ hT)
    have hn : T.scale = n := coefficientRgSelectedDiagonalTorus_scale D n a b hd
    have hQn : Q.n = n := (congrArg RGTorusShape.scale Q.shape).symm.trans hn
    change P ∈ ((Classical.choice hgoodβ.choose_spec.choose_spec).val T hT).marks ↔ _
    rw [(Classical.choice hgoodβ.choose_spec.choose_spec).property T hT,
      marks_eq_of_periods hQn Q.lattice hL]
    exact mem_sosRgMarkedPatterns hL P
  · filter_upwards [hdata] with β h
    obtain ⟨_, _, _, _, _, _, hB, _, _, _⟩ := h
    exact hB.ge

end
end TiltedIsing.Impl.RG.Weak51
