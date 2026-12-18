-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusFullCounts
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import TiltedIsing.Impl.RG.HmsosRgInputThinCount

/-! # Admissibility of the actual lift-first interface coefficient family -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

private theorem interfaceLiftFirst_scales_eventually (C₀ : ℕ) :
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β ∧
      2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊ ∧ 2 ≤ historyRadius β := by
  have hL : Tendsto historyLength atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    historyBudget_tendsto_atTop.eventually_ge_atTop (C₀ : ℝ), hL.eventually_ge_atTop 2,
    hR.eventually_ge_atTop 2] with β hb hB hL hR
  have hL' : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊ := by
    unfold historyLength at hL
    exact_mod_cast hL
  exact ⟨hb, mul_le_mul_of_nonneg_left hB (by norm_num), hL', hR⟩

/-- The revised torus readout in the presentation selected from the compact
shape collection, at the source temperature and enlargement scales. -/
def interfaceRgLiftFirstFamilyTorusValue {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) : ℝ :=
  interfaceRgTorusCoefficientLiftFirst U K hK (hmsosRgShapePeriods_spec T hT).1.1
    β β hB _ hL _ hR T (hmsosRgShapePeriods_lattice T hT) P

/-- The exact thin or fat envelope in the same selected presentation. -/
def interfaceRgLiftFirstFamilyTorusEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (thin : Bool) (β : ℝ)
    (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) : ℝ :=
  (interfaceRgTorusFullEnvelopeLiftFirst U K hK (hmsosRgShapePeriods_spec T hT).1.1
    thin β β _ hL _ hR T (hmsosRgShapePeriods_lattice T hT) P).toReal

-- Statement (Definition 4.3 [`def:rg-admissible`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
-- On each compact positive slope set, the actual source coefficients with
-- the doubled budget define a uniform admissible family at large β.
theorem interfaceRgLiftFirstAdmissible_exists_above {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (βmin : ℝ) :
    ∃ A : RGAdmissible (ℝ × ℝ),
      A.parameterRange = K ∧ A.diagonalTori = hmsosRgDiagonalTori K ∧
      ∃ hT : A.tori = hmsosRgTori K,
      (∃ β₀ : ℝ, βmin ≤ β₀ ∧ A.betaRange = Set.Ici β₀) ∧
      A.fatSize = interfaceHistoryBudget ∧ A.c₀ = 1 / 64 ∧ A.C₀ = 20736 ∧
      ∀ β ∈ A.betaRange, ∃ (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
        (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β),
        (∀ θ P, A.planarCoefficient β θ P =
          interfaceRgPlanarCoefficientLiftFirst U β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β) P) ∧
        (∀ θ T (h : T ∈ A.tori) P, A.torusCoefficient β θ T h P =
          interfaceRgLiftFirstFamilyTorusValue U K hK β hB hL hR T (hT ▸ h) P) ∧
        (∀ θ T (h : T ∈ A.tori) P,
          A.torusThinEnvelope β θ T h P =
            interfaceRgLiftFirstFamilyTorusEnvelope U K hK true β hL hR T (hT ▸ h) P ∧
          A.torusFatEnvelope β θ T h P =
            interfaceRgLiftFirstFamilyTorusEnvelope U K hK false β hL hR T (hT ▸ h) P) := by
  obtain ⟨C, hC, hshape⟩ := hmsosRgTori_bounded K hK
  obtain ⟨c, hc, lift, hbulk⟩ := interfaceRgLiftFirst_common_bulk K hK
  obtain ⟨βp, hpos⟩ := interfaceRgTorusCompletionLiftFirst_pos_and_eq_primitive U K hK (n := 1) 0
  obtain ⟨p, hp, hpBound⟩ := interfaceRgPlanarEnvelopeLiftFirst_real_bounds U
  obtain ⟨q, hq, hqBound⟩ := interfaceRgTorusFullEnvelopeLiftFirst_real_bounds U K hK
  obtain ⟨g, hg, hgBound⟩ := interfaceRgPlanarFatEnvelopeLiftFirst_geometry U
  obtain ⟨j, hj, hjBound⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_geometry U K hK
  obtain ⟨e, he, heBound⟩ := interfaceRgPlanarFatEnvelopeLiftFirst_rootedCount U
  obtain ⟨f, hf, hfBound⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_rootedCount U K hK
  let ε (β : ℝ) := max (max (p β) (q β)) (max (max (g β) (j β)) (max (e β) (f β)))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, max_self] using (hp.max hq).max ((hg.max hj).max (he.max hf))
  have H := (interfaceLiftFirst_scales_eventually C₀).and
    ((eventually_ge_atTop βp).and (hpBound.and (hqBound.and
      (hgBound.and (hjBound.and (heBound.and hfBound))))))
  obtain ⟨βbase, hb⟩ := eventually_atTop.1 H
  let β₀ := max βbase βmin
  have hβ₀ (β : ℝ) (hβ : β₀ ≤ β) := hb β ((le_max_left _ _).trans hβ)
  let pCoef (β : ℝ) := interfaceRgPlanarCoefficientLiftFirst U β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β)
  let pEnv (thin : Bool) (β : ℝ) (P : RGPlanarPattern) :=
    (interfaceRgPlanarEnvelopeLiftFirst U thin β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β) P).toReal
  let qCoef (β : ℝ) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) :=
    if hb : β₀ ≤ β then
      let h := (hβ₀ β hb).1
      interfaceRgLiftFirstFamilyTorusValue U K hK β h.2.1 h.2.2.1 h.2.2.2 T hT P
    else 0
  let qEnv (thin : Bool) (β : ℝ) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) :=
    if hb : β₀ ≤ β then
      let h := (hβ₀ β hb).1
      interfaceRgLiftFirstFamilyTorusEnvelope U K hK thin β h.2.2.1 h.2.2.2 T hT P
    else 0
  have hεp (β : ℝ) : p β ≤ ε β := (le_max_left _ _).trans (le_max_left _ _)
  have hεq (β : ℝ) : q β ≤ ε β := (le_max_right _ _).trans (le_max_left _ _)
  have hεg (β : ℝ) : g β ≤ ε β :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hεj (β : ℝ) : j β ≤ ε β :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hεe (β : ℝ) : e β ≤ ε β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hεf (β : ℝ) : f β ≤ ε β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have exp_le {x y : ℝ} (h : x ≤ y) (m : ℕ) :
      Real.exp (x * (m : ℝ)) ≤ Real.exp (y * (m : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  have thin_exp (β : ℝ) (hb : 0 ≤ β) :
      -(β ^ (2 / 5 : ℝ) / 16) ≤ -(1 / 64 : ℝ) * β ^ (2 / 5 : ℝ) := by
    linarith [Real.rpow_nonneg hb (2 / 5 : ℝ)]
  have pBounds (β : ℝ) (hb : β₀ ≤ β) (P : RGPlanarPattern) :
      0 ≤ pEnv true β P ∧ 0 ≤ pEnv false β P ∧
      |pCoef β P| ≤ pEnv true β P + pEnv false β P ∧
      pEnv true β P ≤ Real.exp (-(1 / 64 : ℝ) * β ^ (2 / 5 : ℝ) * rgPlanarPatternSize P) ∧
      pEnv false β P ≤ Real.exp (ε β * rgPlanarPatternSize P) := by
    obtain ⟨sc, _, h, _⟩ := hβ₀ β hb
    obtain ⟨ha, hb, hd, ht, hf⟩ := h _ sc.2.2.1 _ sc.2.2.2 P
    exact ⟨ha, hb, hd, ht.trans (exp_le (thin_exp β sc.1.le) _), hf.trans (exp_le (hεp β) _)⟩
  have qBounds (β : ℝ) (hb : β₀ ≤ β) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) :
      0 ≤ qEnv true β T hT P ∧ 0 ≤ qEnv false β T hT P ∧
      |qCoef β T hT P| ≤ qEnv true β T hT P + qEnv false β T hT P ∧
      qEnv true β T hT P ≤ Real.exp (-(1 / 64 : ℝ) * β ^ (2 / 5 : ℝ) * rgTorusPatternSize P) ∧
      qEnv false β T hT P ≤ Real.exp (ε β * rgTorusPatternSize P) := by
    obtain ⟨sc, _, _, h, _⟩ := hβ₀ β hb
    have hT' := hmsosRgShapePeriods_spec T hT
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h sc.2.1 hT'.1.1 _ sc.2.2.1 _ sc.2.2.2
      T (hmsosRgShapePeriods_lattice T hT) P
    simp only [qEnv, qCoef, dite_eq_left hb, interfaceRgLiftFirstFamilyTorusValue,
      interfaceRgLiftFirstFamilyTorusEnvelope]
    exact ⟨h₁, h₂, h₃, h₄.trans (exp_le (thin_exp β sc.1.le) _), h₅.trans (exp_le (hεq β) _)⟩
  have pGeometry (β : ℝ) (hb : β₀ ≤ β) (P : RGPlanarPattern) (hP : pEnv false β P ≠ 0) :
      ∃ (hεβ : 0 < ε β) (hr : 0 < historyRadius β / 2),
      interfaceHistoryBudget β ≤ rgPlanarPatternSize P ∧
        IsFatSupportPattern ⟨ε β, hεβ⟩ ⟨historyRadius β / 2, hr⟩ P.val := by
    obtain ⟨hgβ, hr, h⟩ := (hβ₀ β hb).2.2.2.2.1
    obtain ⟨hs, hf⟩ := h P (fun hz => hP (by simp only [pEnv, hz, ENNReal.toReal_zero]))
    exact ⟨hgβ.trans_le (hεg β), hr, hs, hf.1, hf.2.mono_error (hεg β)⟩
  have qGeometry (β : ℝ) (hb : β₀ ≤ β) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
      (P : RGTorusPattern T) (hP : qEnv false β T hT P ≠ 0) :
      ∃ (hεβ : 0 < ε β) (hr : 0 < historyRadius β / 2),
      interfaceHistoryBudget β ≤ rgTorusPatternSize P ∧
        rgIsFatTorusPattern T P ⟨ε β, hεβ⟩ ⟨historyRadius β / 2, hr⟩ := by
    have sc := (hβ₀ β hb).1
    obtain ⟨hjβ, hr, h⟩ := (hβ₀ β hb).2.2.2.2.2.1
    have hT' := hmsosRgShapePeriods_spec T hT
    simp only [qEnv, dite_eq_left hb, interfaceRgLiftFirstFamilyTorusEnvelope] at hP
    obtain ⟨hs, hf⟩ := h hT'.1.1 sc.2.2.1 sc.2.2.2 T hT'.2 (hmsosRgShapePeriods_lattice T hT) P hP
    exact ⟨hjβ.trans_le (hεj β), hr, hs, rgIsFatTorusPattern_mono_epsilon T P _ _ _ (hεj β) hf⟩
  let A : RGAdmissible (ℝ × ℝ) := {
    parameterRange := K
    parameterRange_compact := hK.1
    betaRange := Ici β₀
    beta_positive := fun β hb => (hβ₀ β hb).1.1
    tori := hmsosRgTori K
    shapeConstant := C
    shapeConstant_pos := hC
    bounded_shape := hshape
    diagonalTori := hmsosRgDiagonalTori K
    contains_diagonal := hmsosRgTori_contains_diagonal K
    planarCoefficient := fun β _ => pCoef β
    torusCoefficient := fun β _ => qCoef β
    planar_translation_invariant := fun β _ _ _ P Q h =>
      interfaceRgPlanarCoefficientLiftFirst_translation U β β _ _ P Q h
    torus_translation_invariant := fun β hb _ _ T hT P Q h => by
      have sc := (hβ₀ β hb).1
      simp only [qCoef, dite_eq_left (show β₀ ≤ β from hb), interfaceRgLiftFirstFamilyTorusValue]
      exact interfaceRgTorusCoefficientLiftFirst_translation U K hK (hmsosRgShapePeriods_spec T hT).1.1
        β β sc.2.1 _ sc.2.2.1 _ sc.2.2.2 T (hmsosRgShapePeriods_lattice T hT) P Q h
    torusWeight_positive := fun β hb _ _ T hT M => by
      obtain ⟨sc, hβp, _⟩ := hβ₀ β hb
      simp only [qCoef, dite_eq_left (show β₀ ≤ β from hb), interfaceRgLiftFirstFamilyTorusValue]
      exact (hpos β hβp β sc.2.1 _ sc.2.2.1 _ sc.2.2.2 (hmsosRgShapePeriods_spec T hT).1.1
        T (hmsosRgShapePeriods_lattice T hT) M).1
    c₀ := 1 / 64
    C₀ := 20736
    c₀_pos := by norm_num
    C₀_pos := by norm_num
    epsilon := ε
    epsilon_pos := fun β hb => (hβ₀ β hb).2.2.2.2.1.choose.trans_le (hεg β)
    epsilon_tendsto_zero := hε
    fatRadius := historyRadius
    fatRadius_pos := fun β hb => by linarith [(hβ₀ β hb).1.2.2.2]
    fatRadius_tendsto_top := witnessPowerScale_atTop (by norm_num)
    fatSize := interfaceHistoryBudget
    fatSize_lower := fun β _ => by
      have h₁ : Real.sqrt β ≤ historyBudget β := Nat.le_ceil _
      have h₂ := historyBudget_le_interfaceHistoryBudget β
      linarith [Real.sqrt_nonneg β]
    planarThin := fun _ _ _ => True
    planarFat := fun β _ P => pEnv false β P ≠ 0
    planar_classified := fun _ _ _ _ _ => Or.inl trivial
    torusThin := fun _ _ _ _ _ => True
    torusFat := fun β _ T hT P => qEnv false β T hT P ≠ 0
    torus_classified := fun _ _ _ _ _ _ _ => Or.inl trivial
    planarThinEnvelope := fun β _ => pEnv true β
    planarFatEnvelope := fun β _ => pEnv false β
    torusThinEnvelope := fun β _ => qEnv true β
    torusFatEnvelope := fun β _ => qEnv false β
    planar_fat_envelope_support := fun _ _ _ _ _ h => h
    torus_fat_envelope_support := fun _ _ _ _ _ _ _ h => h
    planar_envelopes_nonneg := fun β hb _ _ P => ⟨(pBounds β hb P).1, (pBounds β hb P).2.1⟩
    planar_coefficient_envelope := fun β hb _ _ P => (pBounds β hb P).2.2.1
    planar_thin_envelope := fun β hb _ _ P => (pBounds β hb P).2.2.2.1
    planar_fat_envelope := fun β hb _ _ P => (pBounds β hb P).2.2.2.2
    planar_thin_root_count := fun _ _ _ _ root m => by
      exact_mod_cast hmsosRgPlanar_all_count root m (fun _ => True)
    planar_fat_size := fun β hb _ _ P hf => (pGeometry β hb P hf).choose_spec.choose_spec.1
    planar_fat_shape := fun β hb _ _ P hf => (pGeometry β hb P hf).choose_spec.choose_spec.2
    planar_fat_root_count := fun β hb _ _ root m => by
      obtain ⟨hfin, h⟩ := (hβ₀ β hb).2.2.2.2.2.2.1 root m
      have hsub : rgPlanarRootedPatterns root m (fun P => pEnv false β P ≠ 0) ⊆
          rgPlanarRootedPatterns root m (fun P =>
            interfaceRgPlanarEnvelopeLiftFirst U false β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β) P ≠ 0) := by
        intro P hP
        exact ⟨hP.1, (fun hz => hP.2.1 (by simp only [pEnv, hz, ENNReal.toReal_zero])), hP.2.2⟩
      exact ((Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans h).trans (exp_le (hεe β) _)
    torus_envelopes_nonneg := fun β hb _ _ T hT P => ⟨(qBounds β hb T hT P).1, (qBounds β hb T hT P).2.1⟩
    torus_coefficient_envelope := fun β hb _ _ T hT P => (qBounds β hb T hT P).2.2.1
    torus_thin_envelope := fun β hb _ _ T hT P => (qBounds β hb T hT P).2.2.2.1
    torus_fat_envelope := fun β hb _ _ T hT P => (qBounds β hb T hT P).2.2.2.2
    torus_thin_root_count := fun _ _ _ _ T hT root m => by
      have h := hmsosRgRootedPatternCount T _ _ _ (hmsosRgShapePeriods_lattice T hT) root m (fun _ => True)
      have hn : 729 ^ m ≤ 20736 ^ m := Nat.pow_le_pow_left (by norm_num) _
      exact_mod_cast h.trans hn
    torus_fat_size := fun β hb _ _ T hT P hf => (qGeometry β hb T hT P hf).choose_spec.choose_spec.1
    torus_fat_shape := fun β hb _ _ T hT P hf => (qGeometry β hb T hT P hf).choose_spec.choose_spec.2
    torus_fat_root_count := fun β hb _ _ T hT root m => by
      have sc := (hβ₀ β hb).1
      have hP := hmsosRgShapePeriods_spec T hT
      have h := (hβ₀ β hb).2.2.2.2.2.2.2 hP.1.1 hP.1.2 sc.2.2.1 sc.2.2.2
        T hP.2 (hmsosRgShapePeriods_lattice T hT) root m
      simp only [qEnv, dite_eq_left (show β₀ ≤ β from hb), interfaceRgLiftFirstFamilyTorusEnvelope]
      exact h.trans (exp_le ((hεf β).trans (le_add_of_nonneg_right (by positivity))) _)
    cstar := c
    cstar_pos := hc
    planarLift := lift
    planarLift_projects := fun T hT P hs => (hbulk T hT P hs).1
    planarLift_size := fun T hT P hs => (hbulk T hT P hs).2.1
    common_bulk_coefficients := fun β hb _ _ T hT P hs => by
      have sc := (hβ₀ β hb).1
      simp only [qCoef, dite_eq_left (show β₀ ≤ β from hb), interfaceRgLiftFirstFamilyTorusValue]
      exact (hbulk T hT P hs).2.2 U β β sc.2.1 _ sc.2.2.1 _ sc.2.2.2
  }
  refine ⟨A, rfl, rfl, rfl, ⟨β₀, le_max_right _ _, rfl⟩, rfl, rfl, rfl, ?_⟩
  intro β hb
  have sc := (hβ₀ β hb).1
  refine ⟨sc.2.1, sc.2.2.1, sc.2.2.2, fun _ _ => rfl, ?_, ?_⟩
  · intro θ T hT P
    exact dite_eq_left (show β₀ ≤ β from hb)
  · intro θ T hT P
    exact ⟨dite_eq_left (show β₀ ≤ β from hb), dite_eq_left (show β₀ ≤ β from hb)⟩

/-- The uniform admissible family at all sufficiently large temperatures. -/
theorem interfaceRgLiftFirstAdmissible_exists {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ A : RGAdmissible (ℝ × ℝ),
      A.parameterRange = K ∧ A.diagonalTori = hmsosRgDiagonalTori K ∧
      ∃ hT : A.tori = hmsosRgTori K,
      (∃ β₀ : ℝ, Set.Ici β₀ ⊆ A.betaRange) ∧ A.fatSize = interfaceHistoryBudget ∧
      ∀ β ∈ A.betaRange, ∃ (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
        (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β),
        (∀ θ P, A.planarCoefficient β θ P =
          interfaceRgPlanarCoefficientLiftFirst U β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β) P) ∧
        (∀ θ T (h : T ∈ A.tori) P, A.torusCoefficient β θ T h P =
          interfaceRgLiftFirstFamilyTorusValue U K hK β hB hL hR T (hT ▸ h) P) ∧
        (∀ θ T (h : T ∈ A.tori) P,
          A.torusThinEnvelope β θ T h P =
            interfaceRgLiftFirstFamilyTorusEnvelope U K hK true β hL hR T (hT ▸ h) P ∧
          A.torusFatEnvelope β θ T h P =
            interfaceRgLiftFirstFamilyTorusEnvelope U K hK false β hL hR T (hT ▸ h) P) := by
  obtain ⟨A, hK', hd, ht, ⟨β₀, _, hb⟩, hB, _, _, h⟩ :=
    interfaceRgLiftFirstAdmissible_exists_above U K hK 0
  exact ⟨A, hK', hd, ht, ⟨β₀, by rw [hb]⟩, hB, h⟩

end
end TiltedIsing.Impl.RG
