-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAdmissible
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstFullMarkedParts
public import TiltedIsing.Impl.RG.RGMarkedEnvelopeBounds
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleMarkedCovariance
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySmallTorus
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBounds
import TiltedIsing.Impl.RG.RGMarkedLabels

/-! # Condition (W) on the actual lift-first family -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- The actual six-class witness collection has vanishing rooted entropy
on all diagonal tori in the compact slope range. Small tori have no such witness. -/
theorem interfaceRgLiftFirstMarkedFamily_rootedAll {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+}, ((a : ℝ) / n, (b : ℝ) / n) ∈ K →
        ∀ (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
        (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
        ((rgTorusRootedPatterns T root m
          (fun P => P ∈ interfaceRgMarkedFamily U β T hΛ)).ncard : ℝ) ≤ Real.exp (rate β * m) := by
  obtain ⟨C, c, _, hc, hr, hb⟩ := interfaceRgMarkedFamily_rootedCount U
  refine ⟨markedWitnessUniformRate C c (interfaceWitnessConstantOf U), hr, ?_⟩
  filter_upwards [hb, auxiliaryLiftFirst_witnessScaleOrSmall K hK c hc,
    eventually_gt_atTop (0 : ℝ)] with β hb hs hβ
  intro n a b hsl T hΛ root m
  let A := rgTorusRootedPatterns T root m (fun P => P ∈ interfaceRgMarkedFamily U β T hΛ)
  change (A.ncard : ℝ) ≤ _
  by_cases he : A.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp he, Set.ncard_empty, Nat.cast_zero]
    exact Real.exp_nonneg _
  obtain ⟨P, hP⟩ := he
  have hB : interfaceHistoryBudget β ≤ (m : ℝ) := by
    have h := interfaceRgMarkedFamily_size U β T hΛ hP.2.1
    rwa [hP.1] at h
  have hm : 0 < m := by exact_mod_cast (interfaceHistoryBudget_pos hβ).trans_le hB
  rcases hs n a b hsl with hrad | hcap
  · exact hb n a b T hΛ root ⟨m, hm⟩ hrad hB
  · have hE := interfaceRgMarkedFamily_eq_empty_of_smallTorus U β T hΛ hcap
    have hp := hP.2.1
    rw [hE] at hp
    exact (Finset.notMem_empty P hp).elim

/-- Admissibility and both marked interfaces of the same revised coefficient
family, with exact coefficient and witness readouts in each diagonal torus. -/
structure InterfaceRgLiftFirstMarkedData {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) where
  admissible : RGAdmissible (ℝ × ℝ)
  parameterRange_eq : admissible.parameterRange = K
  diagonalTori_eq : admissible.diagonalTori = hmsosRgDiagonalTori K
  tori_eq : admissible.tori = hmsosRgTori K
  temperatures : ∃ β₀ : ℝ, Set.Ici β₀ ⊆ admissible.betaRange
  fatSize_eq : admissible.fatSize = interfaceHistoryBudget
  coefficients : ∀ β ∈ admissible.betaRange, ∃ (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
      (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β),
      ∀ θ T (hT : T ∈ admissible.tori) P, admissible.torusCoefficient β θ T hT P =
        interfaceRgLiftFirstFamilyTorusValue U K hK β hB hL hR T (tori_eq ▸ hT) P
  envelopes : RGMarkedEnvelopeBounds admissible
  envelopes_eq : ∀ β θ T (hT : T ∈ admissible.tori),
    envelopes.marked β θ T hT = interfaceRgMarkedFamily U β T (hmsosRgShapePeriods_lattice T (tori_eq ▸ hT))
  witnesses : RGMarkedWitnessBounds admissible
  witnesses_eq : ∀ β θ T (hT : T ∈ admissible.tori),
    witnesses.marked β θ T hT = interfaceRgMarkedFamily U β T (hmsosRgShapePeriods_lattice T (tori_eq ▸ hT))

-- Statement (Definition 4.3 [`def:rg-admissible`]).
-- For the actual signed coefficient with all absolute labels, there is one
-- family with both formulations of the marked witness bounds at large β.
theorem interfaceRgLiftFirstMarkedData_nonempty {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Nonempty (InterfaceRgLiftFirstMarkedData U K hK) := by
  obtain ⟨u, hu, huB⟩ := interfaceRgLiftFirstFullMarked_parts_bound U K hK
  obtain ⟨v, hv, hvB⟩ := interfaceRgLiftFirstFullMarked_rootedCount U K hK
  obtain ⟨g, hg, hgB⟩ := interfaceRgLiftFirstFullMarked_fatPart_isFat U K hK
  obtain ⟨w, hw, hwB⟩ := interfaceRgLiftFirstMarkedFamily_rootedAll U K hK
  have hE := interfaceRgMarkedGeometryError_tendsto U
  let ε (β : ℝ) := max (max (u β) (v β)) (max (g β) (max (w β) (interfaceRgMarkedGeometryError U β)))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, max_self] using (hu.max hv).max (hg.max (hw.max hE))
  obtain ⟨βmin, hmin⟩ := eventually_atTop.1 (huB.and (hvB.and (hgB.and hwB)))
  obtain ⟨A, hK', hd, ht, ⟨β₀, h₀, hβeq⟩, hsize, hc, hC, hcoef⟩ :=
    interfaceRgLiftFirstAdmissible_exists_above U K hK βmin
  have above (β : ℝ) (hb : β ∈ A.betaRange) : βmin ≤ β :=
    h₀.trans (show β₀ ≤ β by rwa [hβeq] at hb)
  let marked (β : ℝ) (T : RGTorusShape) (hT : T ∈ A.tori) :=
    interfaceRgMarkedFamily U β T (hmsosRgShapePeriods_lattice T (ht ▸ hT))
  let ct (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ A.tori) :=
    A.torusThinEnvelope β ξ T hT
  let cf (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ A.tori) :=
    A.torusFatEnvelope β ξ T hT
  let thin (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ A.tori) :=
    fun r m => rgMarkedThinPart (ct β ξ T hT) (cf β ξ T hT) (marked β T hT) r m (historyThinThreshold β)
  let fat (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ A.tori) :=
    fun r m => rgMarkedFatPart (ct β ξ T hT) (cf β ξ T hT) (marked β T hT) r m (historyThinThreshold β)
  have huε (β : ℝ) : u β ≤ ε β := (le_max_left _ _).trans (le_max_left _ _)
  have hvε (β : ℝ) : v β ≤ ε β := (le_max_right _ _).trans (le_max_left _ _)
  have hgε (β : ℝ) : g β ≤ ε β := (le_max_left _ _).trans (le_max_right _ _)
  have hwε (β : ℝ) : w β ≤ ε β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hwpos (β : ℝ) (hb : β ∈ A.betaRange) : 0 < interfaceRgWitnessGeometryError U β := by
    unfold interfaceRgWitnessGeometryError
    have hR : 0 < historyRadius β := by
      have hp := (hmin β (above β hb)).2.2.1.choose_spec.choose
      linarith
    refine add_pos_of_pos_of_nonneg (div_pos (by norm_num) hR) ?_
    have hδ : 0 ≤ historyThinThreshold β := Real.rpow_nonneg (A.beta_positive β hb).le _
    have hL : 0 ≤ historyLength β := by unfold historyLength; positivity
    exact mul_nonneg (by norm_num) (mul_nonneg (interfaceWitnessConstantOf_nonneg U)
        (add_nonneg hδ (div_nonneg hL (interfaceHistoryBudget_nonneg β))))
  have hwe (β : ℝ) (hb : β ∈ A.betaRange) : interfaceRgWitnessGeometryError U β ≤ ε β := by
    have hd : 0 ≤ historyThinThreshold β := Real.rpow_nonneg (A.beta_positive β hb).le _
    have hM : interfaceRgWitnessGeometryError U β ≤ interfaceRgMarkedGeometryError U β := by
      unfold interfaceRgMarkedGeometryError
      linarith [hwpos β hb]
    exact hM.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hεpos (β : ℝ) (hb : β ∈ A.betaRange) : 0 < ε β :=
    (hmin β (above β hb)).2.2.1.choose.trans_le (hgε β)
  have hrpos (β : ℝ) (hb : β ∈ A.betaRange) : 0 < historyRadius β / 2 :=
    (hmin β (above β hb)).2.2.1.choose_spec.choose
  have hrLim : Tendsto (fun β => historyRadius β / 2) atTop atTop :=
    (show Tendsto historyRadius atTop atTop from witnessPowerScale_atTop (by norm_num)).atTop_div_const (by norm_num)
  have hmarkSize (β : ℝ) (T : RGTorusShape) (hT : T ∈ A.tori) (P : RGTorusPattern T)
      (hP : P ∈ marked β T hT) : A.fatSize β ≤ (rgTorusPatternSize P : ℝ) := by
    rw [hsize]
    exact interfaceRgMarkedFamily_size U β T _ hP
  have hparts (β : ℝ) (hb : β ∈ A.betaRange) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ A.tori)
      (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (V : Finset (RGTorusEdgeOrbit T)) :
      rgMarkedOverlapSum A β ξ T hT (marked β T hT) root m V = thin β ξ T hT root m V + fat β ξ T hT root m V ∧
      0 ≤ thin β ξ T hT root m V ∧ 0 ≤ fat β ξ T hT root m V ∧
      thin β ξ T hT root m V ≤ Real.exp (-A.c₀ * β ^ (3 / 10 : ℝ) * (V.card : ℝ)) ∧
      fat β ξ T hT root m V ≤ Real.exp (ε β * (V.card : ℝ)) ∧
      ((root ∉ rgTorusEdgeFamilySupport V ∨ (V.card : ℝ) < max (m : ℝ) (A.fatSize β)) →
        thin β ξ T hT root m V = 0 ∧ fat β ξ T hT root m V = 0) := by
    obtain ⟨hB, hL, hR, _, _, henv⟩ := hcoef β hb
    let hT' := ht ▸ hT
    have hP := hmsosRgShapePeriods_spec T hT'
    have h := (hmin β (above β hb)).1 hB hP.1.1 hP.1.2 hL hR T hP.2
      (hmsosRgShapePeriods_lattice T hT') root m V
    rw [rgMarkedOverlapSum_eq_nested, hc, hsize]
    have hct : ct β ξ T hT = interfaceRgLiftFirstFamilyTorusEnvelope U K hK true β hL hR T hT' :=
      funext fun P => (henv ξ T hT P).1
    have hcf : cf β ξ T hT = interfaceRgLiftFirstFamilyTorusEnvelope U K hK false β hL hR T hT' :=
      funext fun P => (henv ξ T hT P).2
    simp only [thin, fat, hct, hcf]
    unfold interfaceRgLiftFirstFamilyTorusEnvelope
    obtain ⟨he, ht, hf, htd, hfb, hz⟩ := h
    refine ⟨?_, ht, hf, ?_, hfb.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (huε β) (Nat.cast_nonneg _))), hz⟩
    · simpa only [marked, ct, cf, hct, hcf, interfaceRgLiftFirstFamilyTorusEnvelope] using he
    · rw [show -(1 / 64 : ℝ) * β ^ (3 / 10 : ℝ) = -(β ^ (3 / 10 : ℝ) / 64) by ring]
      exact htd
  have hgeom (β : ℝ) (hb : β ∈ A.betaRange) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ A.tori)
      (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (P : RGTorusPattern T)
      (hp : fat β ξ T hT root m P.val ≠ 0) :
      rgIsFatTorusPattern T P ⟨ε β, hεpos β hb⟩ ⟨historyRadius β / 2, hrpos β hb⟩ := by
    obtain ⟨_, hL, hR, _, _, henv⟩ := hcoef β hb
    let hT' := ht ▸ hT
    have hP := hmsosRgShapePeriods_spec T hT'
    obtain ⟨he, hr, hg⟩ := (hmin β (above β hb)).2.2.1
    have hct := funext fun P => (henv ξ T hT P).1
    have hcf := funext fun P => (henv ξ T hT P).2
    unfold fat ct cf at hp
    rw [hct, hcf] at hp
    exact rgIsFatTorusPattern_mono_epsilon T P ⟨g β, he⟩ _ _ (hgε β)
      (hg hP.1.1 hL hR T hP.2 (hmsosRgShapePeriods_lattice T hT') root m P hp)
  have hcount (β : ℝ) (hb : β ∈ A.betaRange) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ A.tori)
      (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m s : ℕ) :
      ((rgTorusRootedPatterns T root s (fun P => fat β ξ T hT root m P.val ≠ 0)).ncard : ℝ) ≤
        Real.exp ((ε β + A.shapeConstant / ((T.scale : ℕ) : ℝ)) * (s : ℝ)) := by
    obtain ⟨_, hL, hR, _, _, henv⟩ := hcoef β hb
    let hT' := ht ▸ hT
    have hP := hmsosRgShapePeriods_spec T hT'
    have h := (hmin β (above β hb)).2.1 hP.1.1 hP.1.2 hL hR T hP.2
      (hmsosRgShapePeriods_lattice T hT') root m s
    have hct := funext fun P => (henv ξ T hT P).1
    have hcf := funext fun P => (henv ξ T hT P).2
    unfold fat ct cf
    rw [hct, hcf]
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((hvε β).trans (le_add_of_nonneg_right (div_nonneg A.shapeConstant_pos.le (by positivity))))
      (Nat.cast_nonneg _)))
  have hmarkCount (β : ℝ) (hb : β ∈ A.betaRange) (T : RGTorusShape) (hT : T ∈ A.tori)
      (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) :
      ((rgTorusRootedPatterns T root m (fun P => P ∈ marked β T hT)).ncard : ℝ) ≤
        Real.exp ((ε β + A.shapeConstant / ((T.scale : ℕ) : ℝ)) * (m : ℝ)) := by
    let hT' := ht ▸ hT
    have h := (hmin β (above β hb)).2.2.2 (hmsosRgShapePeriods_spec T hT').1.2
      T (hmsosRgShapePeriods_lattice T hT') root m
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((hwε β).trans (le_add_of_nonneg_right (div_nonneg A.shapeConstant_pos.le (by positivity))))
      (Nat.cast_nonneg _)))
  have hmarkCov (β : ℝ) (T : RGTorusShape) (hT : T ∈ A.tori) (P Q : RGTorusPattern T)
      (h : rgTorusTranslationRelated T P Q) : P ∈ marked β T hT ↔ Q ∈ marked β T hT :=
    interfaceRgMarkedFamily_translation_covariant U β T _ P Q h
  let E : RGMarkedEnvelopeBounds A :=
    { marked := fun β _ => marked β
      marked_translation_covariant := fun β _ => hmarkCov β
      marked_size := fun β _ _ _ => hmarkSize β
      epsilonMarked := ε
      epsilonMarked_pos := hεpos
      epsilonMarked_tendsto_zero := hε
      markedRadius := fun β => historyRadius β / 2
      markedRadius_pos := hrpos
      markedRadius_tendsto_top := hrLim
      thinEnvelope := thin
      fatEnvelope := fat
      envelope_nonneg := fun β hb ξ _ T hT root m _ V _ =>
        ⟨(hparts β hb ξ T hT root m V).2.1, (hparts β hb ξ T hT root m V).2.2.1⟩
      envelope_bound := fun β hb ξ _ T hT root m _ V _ => (hparts β hb ξ T hT root m V).1.le
      thin_bound := fun β hb ξ _ T hT root m _ V _ => (hparts β hb ξ T hT root m V).2.2.2.1
      fat_bound := fun β hb ξ _ T hT root m _ V _ => (hparts β hb ξ T hT root m V).2.2.2.2.1
      envelopes_vanish := fun β hb ξ _ T hT root m _ V _ => (hparts β hb ξ T hT root m V).2.2.2.2.2
      thin_support_count := fun β _ ξ _ T hT root m _ s => by
        rw [hC]
        let hΛ := hmsosRgShapePeriods_lattice T (ht ▸ hT)
        have h := hmsosRgRootedPatternCount T _ _ _ hΛ root s (fun P => thin β ξ T hT root m P.val ≠ 0)
        have h' : 729 ^ s ≤ 20736 ^ s := Nat.pow_le_pow_left (by norm_num) _
        exact_mod_cast h.trans h'
      fat_support_shape := fun β hb ξ _ T hT root m _ P => hgeom β hb ξ T hT root m P
      fat_support_count := fun β hb ξ _ T hT root m _ s => hcount β hb ξ T hT root m s }
  let W : RGMarkedWitnessBounds A :=
    { marked := fun β _ => marked β
      markedThin := fun _ _ _ _ _ => False
      markedFat := fun β _ T hT P => P ∈ marked β T hT
      marked_classified := fun _ _ _ _ _ hp => Or.inr hp
      marked_translation_covariant := fun β _ => hmarkCov β
      marked_classes_translation_covariant := fun β _ T hT P Q h => ⟨Iff.rfl, hmarkCov β T hT P Q h⟩
      epsilonMarked := ε
      epsilonMarked_pos := hεpos
      epsilonMarked_tendsto_zero := hε
      markedRadius := fun β => historyRadius β / 2
      markedRadius_pos := hrpos
      markedRadius_tendsto_top := hrLim
      overlapThinEnvelope := thin
      overlapFatEnvelope := fat
      overlap_envelope_nonneg := fun β hb ξ _ T hT root m V _ =>
        ⟨(hparts β hb ξ T hT root m V).2.1, (hparts β hb ξ T hT root m V).2.2.1⟩
      overlap_bound := fun β hb ξ _ T hT root m V _ => (hparts β hb ξ T hT root m V).1.le
      overlap_thin_bound := fun β hb ξ _ T hT root m V _ => (hparts β hb ξ T hT root m V).2.2.2.1
      overlap_fat_bound := fun β hb ξ _ T hT root m V _ => (hparts β hb ξ T hT root m V).2.2.2.2.1
      overlap_envelopes_vanish := fun β hb ξ _ T hT root m V _ => (hparts β hb ξ T hT root m V).2.2.2.2.2
      overlap_thin_root_count := fun β _ _ _ T _ root m => by
        rw [hC]
        simp [rgTorusRootedPatterns, zero_le]
      overlap_fat_size := fun β _ _ _ => hmarkSize β
      overlap_fat_shape := fun β hb _ _ T hT P hP _ => by
        obtain ⟨_, hL, hR, _, _, _⟩ := hcoef β hb
        let hT' := ht ▸ hT
        have hd := hmsosRgShapePeriods_spec T hT'
        exact rgIsFatTorusPattern_mono_epsilon T P ⟨_, hwpos β hb⟩ _ _ (hwe β hb)
          (interfaceRgMarkedFamily_isFat U (A.beta_positive β hb) hR T hd.2
            (hmsosRgShapePeriods_lattice T hT') P hP _ _ rfl rfl)
      overlap_fat_root_count := fun β hb _ _ T hT root m => by
        simpa only [and_self] using hmarkCount β hb T hT root m }
  exact ⟨⟨A, hK', hd, ht, ⟨β₀, hβeq.symm ▸ Subset.rfl⟩, hsize,
    fun β hb => by
      obtain ⟨hB, hL, hR, _, hq, _⟩ := hcoef β hb
      exact ⟨hB, hL, hR, hq⟩,
    E, (fun _ _ _ _ => rfl), W, fun _ _ _ _ => rfl⟩⟩

end
end TiltedIsing.Impl.RG
