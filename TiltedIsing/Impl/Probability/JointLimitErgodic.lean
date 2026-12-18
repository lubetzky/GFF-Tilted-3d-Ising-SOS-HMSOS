-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimit
public import Mathlib.MeasureTheory.SetAlgebra

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Ergodicity of the mixing joint limit

Mixing of bounded finite-window observables implies the zero-one law for every invariant
measurable event. The passage from cylinders to measurable events uses the finite-window
cylinder algebra generating the product sigma algebra.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
universe u v w z ug
namespace TiltedIsing.Impl

section CylinderEvents

variable {ι : Type v} {κ : Type w} {V W : Type z}
  [Countable ι] [Countable κ] [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

local notation "Ω" => ((κ → W) × (ι → V))

/-- Events determined by finitely many base and surface coordinates. -/
def jointLimitCylinderEvents : Set (Set Ω) :=
  {E | ∃ (A : Finset κ) (C : Finset ι)
      (S : Set ((A → W) × (C → V))),
      E = {p | jointLimitProjection A C p ∈ S}}

theorem jointLimitCylinderEvents_isSetAlgebra :
    IsSetAlgebra (jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨∅, ∅, ∅, by ext p; simp [jointLimitProjection]⟩
  · intro E hE
    obtain ⟨A, C, S, rfl⟩ := hE
    refine ⟨A, C, Sᶜ, ?_⟩
    ext p
    simp
  · intro E F hE hF
    obtain ⟨A₁, C₁, S₁, rfl⟩ := hE
    obtain ⟨A₂, C₂, S₂, rfl⟩ := hF
    let A := A₁ ∪ A₂
    let C := C₁ ∪ C₂
    let r₁ : ((A → W) × (C → V)) → ((A₁ → W) × (C₁ → V)) := fun p =>
      ((fun i => p.1 ⟨i, Finset.mem_union_left A₂ i.property⟩),
       (fun i => p.2 ⟨i, Finset.mem_union_left C₂ i.property⟩))
    let r₂ : ((A → W) × (C → V)) → ((A₂ → W) × (C₂ → V)) := fun p =>
      ((fun i => p.1 ⟨i, Finset.mem_union_right A₁ i.property⟩),
       (fun i => p.2 ⟨i, Finset.mem_union_right C₁ i.property⟩))
    refine ⟨A, C, r₁ ⁻¹' S₁ ∪ r₂ ⁻¹' S₂, ?_⟩
    ext p
    have hr₁ : r₁ (jointLimitProjection A C p) = jointLimitProjection A₁ C₁ p := by
      apply Prod.ext
      · funext i
        rfl
      · funext i
        rfl
    have hr₂ : r₂ (jointLimitProjection A C p) = jointLimitProjection A₂ C₂ p := by
      apply Prod.ext
      · funext i
        rfl
      · funext i
        rfl
    change (jointLimitProjection A₁ C₁ p ∈ S₁ ∨
      jointLimitProjection A₂ C₂ p ∈ S₂) ↔
      (r₁ (jointLimitProjection A C p) ∈ S₁ ∨
        r₂ (jointLimitProjection A C p) ∈ S₂)
    rw [hr₁, hr₂]

theorem jointLimitCylinderEvents_generate :
    MeasurableSpace.generateFrom
        (jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W)) =
      (inferInstance : MeasurableSpace Ω) := by
  classical
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro E hE
    obtain ⟨A, C, S, rfl⟩ := hE
    exact MeasurableSet.of_discrete.preimage (jointLimitProjection_measurable A C)
  · change (MeasurableSpace.pi : MeasurableSpace (κ → W)).comap Prod.fst ⊔
      (MeasurableSpace.pi : MeasurableSpace (ι → V)).comap Prod.snd ≤
        MeasurableSpace.generateFrom
          (jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W))
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply sup_le
    · apply iSup_le
      intro i
      rw [MeasurableSpace.comap_comp]
      rw [MeasurableSpace.comap_eq_generateFrom]
      apply MeasurableSpace.generateFrom_le
      intro E hE
      obtain ⟨T, hT, rfl⟩ := hE
      have hmem : {p : Ω | p.1 i ∈ T} ∈
          jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W) := by
        refine ⟨{i}, ∅, {q | q.1 ⟨i, Finset.mem_singleton_self i⟩ ∈ T}, ?_⟩
        ext p
        simp [jointLimitProjection]
      exact MeasurableSpace.measurableSet_generateFrom hmem
    · apply iSup_le
      intro i
      rw [MeasurableSpace.comap_comp]
      rw [MeasurableSpace.comap_eq_generateFrom]
      apply MeasurableSpace.generateFrom_le
      intro E hE
      obtain ⟨T, hT, rfl⟩ := hE
      have hmem : {p : Ω | p.2 i ∈ T} ∈
          jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W) := by
        refine ⟨∅, {i}, {q | q.2 ⟨i, Finset.mem_singleton_self i⟩ ∈ T}, ?_⟩
        ext p
        simp [jointLimitProjection]
      exact MeasurableSpace.measurableSet_generateFrom hmem

private theorem jointLimitCylinderEvents_measurable {E : Set Ω}
    (hE : E ∈ jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W)) :
    MeasurableSet E := by
  have hgen := jointLimitCylinderEvents_generate (ι := ι) (κ := κ) (V := V) (W := W)
  have hgenE : MeasurableSet[MeasurableSpace.generateFrom
      (jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W))] E :=
    MeasurableSpace.measurableSet_generateFrom hE
  rw [hgen] at hgenE
  exact hgenE

/-- The indicator of an arbitrary finite-window event, viewed as a bounded joint cylinder. -/
def jointLimitEventIndicator (A : Finset κ) (C : Finset ι)
    (S : Set ((A → W) × (C → V))) : JointLimitJointCylinder ι κ V W := by
  classical
  exact {
    surfaceWindow := A
    baseWindow := C
    value := fun x => if x ∈ S then 1 else 0
    bound := 1
    bound_nonneg := by norm_num
    bounded := by intro x; split_ifs <;> norm_num }

@[simp] theorem jointLimitEventIndicator_eval (A : Finset κ) (C : Finset ι)
    (S : Set ((A → W) × (C → V))) (p : Ω) :
    (jointLimitEventIndicator A C S).eval p =
      Set.indicator {p | jointLimitProjection A C p ∈ S} (fun _ => (1 : ℝ)) p := by
  classical
  change (if jointLimitProjection A C p ∈ S then 1 else 0) =
    (if p ∈ {p | jointLimitProjection A C p ∈ S} then 1 else 0)
  rfl

private theorem jointLimitCovariance_cylinderEvents
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A C : Set Ω) (hA : MeasurableSet A) (hC : MeasurableSet C)
    (f g : Ω → ℝ)
    (hf : ∀ p, f p = Set.indicator A (fun _ => (1 : ℝ)) p)
    (hg : ∀ p, g p = Set.indicator C (fun _ => (1 : ℝ)) p) :
    jointLimitCovariance Q f g = Q.real (A ∩ C) - Q.real A * Q.real C := by
  have hprod (p : Ω) : f p * g p =
      Set.indicator (A ∩ C) (fun _ => (1 : ℝ)) p := by
    rw [hf, hg]
    by_cases hpA : p ∈ A <;> by_cases hpC : p ∈ C <;>
      simp [Set.indicator, hpA, hpC]
  have hmeanA : (∫ p, f p ∂Q) = Q.real A := by
    calc
      (∫ p, f p ∂Q) = ∫ p, Set.indicator A (fun _ => (1 : ℝ)) p ∂Q :=
        integral_congr_ae (Filter.Eventually.of_forall hf)
      _ = Q.real A := integral_indicator_one hA
  have hmeanC : (∫ p, g p ∂Q) = Q.real C := by
    calc
      (∫ p, g p ∂Q) = ∫ p, Set.indicator C (fun _ => (1 : ℝ)) p ∂Q :=
        integral_congr_ae (Filter.Eventually.of_forall hg)
      _ = Q.real C := integral_indicator_one hC
  have hprodInt : (∫ p, f p * g p ∂Q) = Q.real (A ∩ C) := by
    calc
      (∫ p, f p * g p ∂Q) =
          ∫ p, Set.indicator (A ∩ C) (fun _ => (1 : ℝ)) p ∂Q :=
        integral_congr_ae (Filter.Eventually.of_forall hprod)
      _ = Q.real (A ∩ C) := integral_indicator_one (hA.inter hC)
  unfold jointLimitCovariance
  rw [hprodInt, hmeanA, hmeanC]

end CylinderEvents

section Ergodicity

variable {G : Type u} {ι : Type v} {κ : Type w} {V W : Type z}
  [Group G] [Countable G] [Infinite G] [MulAction G ι] [MulAction G κ]
  [Countable ι] [Countable κ] [Countable V] [Countable W]
  [MeasurableSpace V] [MeasurableSpace W]
  [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]

local notation "Ω" => ((κ → W) × (ι → V))

private theorem abs_measureReal_sub_le_symmDiff
    (Q : Measure Ω) [IsProbabilityMeasure Q] {A C : Set Ω}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    abs (Q.real A - Q.real C) ≤ Q.real (symmDiff A C) := by
  have h₁ := measureReal_inter_add_sdiff (μ := Q) (s := A) hC
  have h₂ := measureReal_inter_add_sdiff (μ := Q) (s := C) hA
  have hsym := measureReal_symmDiff_eq (μ := Q) hA hC
  have ha : 0 ≤ Q.real (A \ C) := measureReal_nonneg
  have hc : 0 ≤ Q.real (C \ A) := measureReal_nonneg
  rw [hsym, ← h₁, ← h₂]
  have hinter : Q.real (A ∩ C) = Q.real (C ∩ A) := by rw [Set.inter_comm]
  rw [hinter, abs_le]
  constructor <;> nlinarith

private theorem jointLimitTranslation_measurable_local (g : G) :
    Measurable (jointLimitTranslation (G := G) (ι := ι) (κ := κ)
      (V := V) (W := W) g) := by
  change Measurable (jointLimitReindex (fun i : κ => g⁻¹ • i) (fun i : ι => g⁻¹ • i))
  exact @jointLimitReindex_measurable ι κ V W _ _
    (fun i : κ => g⁻¹ • i) (fun i : ι => g⁻¹ • i)

private theorem jointLimitCylinderEvents_approx
    (Q : Measure Ω) [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C ∈ jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W),
      Q.real (symmDiff A C) < ε := by
  have hdense : Q.MeasureDense
      (jointLimitCylinderEvents (ι := ι) (κ := κ) (V := V) (W := W)) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite Q
      jointLimitCylinderEvents_isSetAlgebra jointLimitCylinderEvents_generate.symm
  obtain ⟨C, hC, happrox⟩ := hdense.approx A hA (by finiteness) ε hε
  have hfinite : Q (symmDiff A C) ≠ ∞ := by finiteness
  refine ⟨C, hC, ?_⟩
  rw [Measure.real]
  calc
    (Q (symmDiff A C)).toReal < (ENNReal.ofReal ε).toReal :=
      (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).2 happrox
    _ = ε := ENNReal.toReal_ofReal hε.le

/-- Mixing of bounded cylinder functions gives the 0–1 law for every measurable event
invariant under all translations. The only approximation used is the measure density of finite
coordinate cylinders in the product sigma algebra. This is the explicit 0–1 form of ergodicity.
Source: the concluding clause of Lemma 6.7 [`lem:joint-limit`]. -/
theorem jointLimitErgodic
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hstat : ∀ g : G, Q.map (jointLimitTranslation g) = Q)
    (hmix : JointLimitMixing (G := G) Q) :
    ∀ A : Set Ω, MeasurableSet A →
      (∀ g : G, (jointLimitTranslation g) ⁻¹' A = A) →
      Q.real A = 0 ∨ Q.real A = 1 := by
  intro A hA hAinv
  let p := Q.real A
  have hprob₁ : 0 ≤ p := measureReal_nonneg
  have hprob₂ : p ≤ 1 := by
    dsimp [p]
    calc
      Q.real A ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ A)
      _ = 1 := probReal_univ
  have hL : p - p * p = 0 := by
    by_contra hne
    have hLpos : 0 < abs (p - p*p) := abs_pos.mpr hne
    let δ := abs (p - p*p) / 16
    have hδ : 0 < δ := div_pos hLpos (by norm_num)
    obtain ⟨C, hCmem, hCerr⟩ := jointLimitCylinderEvents_approx Q hA δ hδ
    obtain ⟨A₀, C₀, S, hCeq⟩ := hCmem
    have hCmem' : C ∈ jointLimitCylinderEvents (ι := ι) (κ := κ)
        (V := V) (W := W) := ⟨A₀, C₀, S, hCeq⟩
    have hCmeas₀ : MeasurableSet {x : Ω | jointLimitProjection A₀ C₀ x ∈ S} := by
      rw [← hCeq]
      exact jointLimitCylinderEvents_measurable hCmem'
    rw [hCeq] at hCerr
    let Cc : Set Ω := {x | jointLimitProjection A₀ C₀ x ∈ S}
    have hC : MeasurableSet Cc := by simpa [Cc] using hCmeas₀
    have hCerr' : Q.real (symmDiff A Cc) < δ := by simpa [Cc] using hCerr
    let F := jointLimitEventIndicator A₀ C₀ S
    have hFeval (x : Ω) : F.eval x = Set.indicator Cc (fun _ => (1 : ℝ)) x := by
      simp [F, Cc, jointLimitEventIndicator_eval]
    have hmixC := hmix F F
    have hTmeas (g : G) : Measurable
        (jointLimitTranslation (G := G) (ι := ι) (κ := κ)
          (V := V) (W := W) g) :=
      jointLimitTranslation_measurable_local g
    have hCpre (g : G) : MeasurableSet
        ((jointLimitTranslation (G := G) (ι := ι) (κ := κ)
          (V := V) (W := W) g) ⁻¹' Cc) :=
      hC.preimage (hTmeas g)
    have hcov (g : G) :
        jointLimitCovariance Q F.eval (F.eval ∘ jointLimitTranslation g) =
          Q.real (Cc ∩ (jointLimitTranslation g) ⁻¹' Cc) -
            Q.real Cc * Q.real ((jointLimitTranslation g) ⁻¹' Cc) := by
      apply jointLimitCovariance_cylinderEvents Q Cc ((jointLimitTranslation g) ⁻¹' Cc)
        hC (hCpre g) F.eval (F.eval ∘ jointLimitTranslation g) hFeval
      intro x
      change F.eval (jointLimitTranslation g x) = _
      rw [hFeval]
      rfl
    have hsmall (g : G) :
        abs ((p - p*p) - jointLimitCovariance Q F.eval (F.eval ∘ jointLimitTranslation g)) ≤ 4*δ := by
      let T := jointLimitTranslation (G := G) (ι := ι) (κ := κ)
        (V := V) (W := W) g
      let Cg := T ⁻¹' Cc
      have hAinv' : T ⁻¹' A = A := hAinv g
      have hCg : MeasurableSet Cg := hCpre g
      have hsympre : T ⁻¹' (symmDiff A Cc) = symmDiff A Cg := by
        rw [Set.preimage_symmDiff, hAinv']
      have hpres : Q.real (symmDiff A Cg) = Q.real (symmDiff A Cc) := by
        calc
          Q.real (symmDiff A Cg) = Q.real (T ⁻¹' (symmDiff A Cc)) := by rw [hsympre]
          _ = (Q.map T).real (symmDiff A Cc) := by
            symm
            exact map_measureReal_apply (hTmeas g) (hA.symmDiff hC)
          _ = Q.real (symmDiff A Cc) := by rw [hstat g]
      have hdiff₁ : abs (p - Q.real Cc) ≤ δ := by
        simpa [p] using (abs_measureReal_sub_le_symmDiff Q hA hC).trans
          (le_of_lt hCerr')
      have hdiff₂ : abs (p - Q.real Cg) ≤ δ := by
        have hCgerr : Q.real (symmDiff A Cg) < δ := by
          rw [hpres]
          exact hCerr'
        simpa [p, Cg] using (abs_measureReal_sub_le_symmDiff Q hA hCg).trans
          (le_of_lt hCgerr)
      have hAsub : symmDiff A (Cc ∩ Cg) ⊆
          symmDiff A Cc ∪ symmDiff A Cg := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at *
        tauto
      have hIntSym : Q.real (symmDiff A (Cc ∩ Cg)) ≤ 2*δ := by
        calc
          Q.real (symmDiff A (Cc ∩ Cg)) ≤
              Q.real (symmDiff A Cc ∪ symmDiff A Cg) :=
            measureReal_mono hAsub
          _ ≤ Q.real (symmDiff A Cc) + Q.real (symmDiff A Cg) := measureReal_union_le _ _
          _ ≤ δ + δ := add_le_add (le_of_lt hCerr') (by rw [hpres]; exact le_of_lt hCerr')
          _ = 2*δ := by ring
      have hIntClose : abs (p - Q.real (Cc ∩ Cg)) ≤ 2*δ := by
        simpa [p] using
          (abs_measureReal_sub_le_symmDiff Q hA (hC.inter hCg)).trans hIntSym
      have hq₁ : 0 ≤ Q.real Cc ∧ Q.real Cc ≤ 1 := by
        constructor
        · exact measureReal_nonneg
        · calc
            Q.real Cc ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ Cc)
            _ = 1 := probReal_univ
      have hq₂ : 0 ≤ Q.real Cg ∧ Q.real Cg ≤ 1 := by
        constructor
        · exact measureReal_nonneg
        · calc
            Q.real Cg ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ Cg)
            _ = 1 := probReal_univ
      have hprodClose : abs (p*p - Q.real Cc * Q.real Cg) ≤ 2*δ := by
        calc
          abs (p*p - Q.real Cc * Q.real Cg) =
              abs (p*(p-Q.real Cg) + Q.real Cg*(p-Q.real Cc)) := by congr 1 <;> ring
          _ ≤ abs (p*(p-Q.real Cg)) + abs (Q.real Cg*(p-Q.real Cc)) := abs_add_le _ _
          _ = abs p * abs (p-Q.real Cg) + abs (Q.real Cg) * abs (p-Q.real Cc) := by
            rw [abs_mul, abs_mul]
          _ ≤ 1*δ + 1*δ := by
            apply add_le_add
            · exact mul_le_mul (by simpa [abs_of_nonneg hprob₁] using hprob₂) hdiff₂
                (abs_nonneg _) (by norm_num)
            · exact mul_le_mul (by simpa [abs_of_nonneg hq₂.1] using hq₂.2) hdiff₁
                (abs_nonneg _) (by norm_num)
          _ = 2*δ := by ring
      have hprodClose' : abs (Q.real Cc * Q.real Cg - p*p) ≤ 2*δ := by
        simpa [abs_sub_comm] using hprodClose
      rw [hcov]
      have hsplit : (p-p*p) -
          (Q.real (Cc ∩ Cg) - Q.real Cc * Q.real Cg) =
          (p - Q.real (Cc ∩ Cg)) - (p*p-Q.real Cc*Q.real Cg) := by ring
      rw [hsplit]
      calc
        abs ((p - Q.real (Cc ∩ Cg)) - (p*p-Q.real Cc*Q.real Cg)) ≤
            abs ((p - Q.real (Cc ∩ Cg)) - 0) +
              abs (0 - (p*p-Q.real Cc*Q.real Cg)) :=
          abs_sub_le (p - Q.real (Cc ∩ Cg)) 0 (p*p - Q.real Cc*Q.real Cg)
        _ ≤ 2*δ + 2*δ := by simpa using add_le_add hIntClose hprodClose'
        _ = 4*δ := by ring
    have hnear := Metric.tendsto_nhds.mp hmixC (abs (p - p*p) / 4) (by positivity)
    obtain ⟨g, hg⟩ := hnear.exists
    have habs : abs (jointLimitCovariance Q F.eval (F.eval ∘ jointLimitTranslation g)) <
        abs (p - p*p) / 4 := by simpa [Real.dist_eq, sub_zero] using hg
    have hbound := hsmall g
    have htriangle : abs (p-p*p) ≤
        abs (p-p*p-jointLimitCovariance Q F.eval (F.eval ∘ jointLimitTranslation g)) +
          abs (jointLimitCovariance Q F.eval (F.eval ∘ jointLimitTranslation g)) := by
      calc
        abs (p-p*p) = abs ((p-p*p-jointLimitCovariance Q F.eval
            (F.eval ∘ jointLimitTranslation g)) +
            jointLimitCovariance Q F.eval (F.eval ∘ jointLimitTranslation g)) := by
          congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
    dsimp [δ] at hbound
    linarith
  have hfactor : p * (1-p) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with hp | hp
  · left
    exact hp
  · right
    linarith

/-- The joint limit inherits stationarity and mixing, then the mixing-to-ergodicity argument
gives the source's final 0–1 conclusion. -/
theorem jointLimitMixingErgodic
    (D : JointLimitHypotheses ι κ V W)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hQ : jointLimitLocally D.P Q)
    (hstat : ∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n)
    (hbase : JointLimitBaseMixing (G := G) D.baseLimit)
    (hcond : JointLimitConditionalMixing (G := G) D) :
    ∀ A : Set Ω, MeasurableSet A →
      (∀ g : G, (jointLimitTranslation g) ⁻¹' A = A) →
      Q.real A = 0 ∨ Q.real A = 1 := by
  have hQstat := (jointLimit_windowwise.{u} (ι := ι) (κ := κ) (V := V) (W := W) D).2.2
    Q inferInstance hQ G hstat
  exact jointLimitErgodic Q hQstat (jointLimit_mixingTransfer D Q hQ hstat hbase hcond)

/-- The exact conjunction proved by the `jointLimit` theorem. This type alias lets the
aggregate theorem package that result together with the additional ergodicity clause. -/
def JointLimitConclusion (D : JointLimitHypotheses ι κ V W) : Prop :=
    (∀ (A : Finset κ) (C : Finset ι) (r : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
        jointLimitTV (jointLimitWindowLaw (D.P p.1) A C)
          (jointLimitWindowLaw (D.P p.2) A C) ≤ 2*D.delta A r+ε) ∧
    (∃! Q : Measure ((κ → W) × (ι → V)),
      IsProbabilityMeasure Q ∧ jointLimitLocally D.P Q) ∧
    (∀ Q : Measure ((κ → W) × (ι → V)), IsProbabilityMeasure Q → jointLimitLocally D.P Q →
      (∀ (A : Finset κ) (C : Finset ι),
        Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C)
          (jointLimitWindowLaw Q A C)) atTop (𝓝 0) ∧
        ∀ ε > 0, ∃ F : Finset ((A → W) × (C → V)), ∀ n,
          1-ε ≤ (jointLimitWindowLaw (D.P n) A C).real (F : Set ((A → W) × (C → V)))) ∧
      (∀ (G : Type ug) [Group G] [MulAction G ι] [MulAction G κ],
        (∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation (V := V) (W := W) g) = D.P n) →
          ∀ g : G, Q.map (jointLimitTranslation g) = Q) ∧
      (∀ (G : Type ug) [Group G] [Countable G] [Infinite G] [MulAction G ι] [MulAction G κ],
        (∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation (V := V) (W := W) g) = D.P n) →
        JointLimitBaseMixing (G := G) D.baseLimit → JointLimitConditionalMixing (G := G) D →
          JointLimitMixing (G := G) Q))

/-- Full joint-limit package: the local-limit, stationarity and mixing conclusions,
with the additional ergodicity conclusion for its unique joint law. -/
theorem jointLimit_full
    (D : JointLimitHypotheses ι κ V W) :
    JointLimitConclusion.{v, w, z, ug} D ∧
      (∀ (G : Type u) [Group G] [Countable G] [Infinite G]
        [MulAction G ι] [MulAction G κ],
        ∀ (Q : Measure ((κ → W) × (ι → V))), IsProbabilityMeasure Q →
          jointLimitLocally D.P Q →
          (∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n) →
          JointLimitBaseMixing (G := G) D.baseLimit →
          JointLimitConditionalMixing (G := G) D →
          ∀ A : Set ((κ → W) × (ι → V)), MeasurableSet A →
            (∀ g : G, (jointLimitTranslation g) ⁻¹' A = A) →
            Q.real A = 0 ∨ Q.real A = 1) := by
  refine ⟨?_, ?_⟩
  · exact jointLimit.{ug, z, v, w} D
  intro G hG hGC hInf hActI hActK Q hQprob hQ hstat hbase hcond
  exact jointLimitMixingErgodic D Q hQ hstat hbase hcond

end Ergodicity
end TiltedIsing.Impl
end
