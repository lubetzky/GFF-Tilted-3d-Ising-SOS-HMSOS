-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberSwitching
public import TiltedIsing.Impl.Ising.ContourSwitchLaws
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicMixedBudget

/-! # Exact marked-polymer laws for the periodic fiber

The complete marked defects, including their full spin-change states, are in bijection with
the monotone one-step fiber. Restricting every marked footprint to a radius ball is exactly the
radius-truncated fiber carrier. The factorization of weights therefore identifies the normalized
hard-core marked laws with the corresponding fiber laws (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
attribute [local instance] Classical.propDecidable

/-- Marked polymers with one prescribed support, including the full fiber mark and its
HMSOS monotonicity test. -/
abbrev HmsosPeriodicMarkedDefectsOnSupport {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :=
  {d : HmsosPeriodicMarkedDefect φ // d.support = D}

/-- Summing the exact weights of all full marks on a connected support recovers the source
support activity. This is the support marginal of the marked polymer activity, using the
per-support mark bijection from `lem:polymer-factorization`. -/
theorem hmsosPeriodicMarkedDefectActivity_sum_eq_supportActivity {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hconn : PeriodicSupportConnected D) :
    (∑' d : HmsosPeriodicMarkedDefectsOnSupport φ D,
      hmsosPeriodicMarkedDefectActivity φ β d.1) =
      periodicHmsosDefectActivity φ β D := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let h := φ.quotientHeight
  let M : Set (PeriodicFiberQuotientDefect Q h D) :=
    {s | HMSOSLocalMonotonicity s.1.1}
  let e : HmsosPeriodicMarkedDefectsOnSupport φ D ≃ M := {
    toFun d := ⟨⟨d.1.state.1, by
      simpa [d.2] using d.1.state.2⟩, d.1.coordinateMonotone⟩
    invFun s := ⟨{
      support := D
      state := s.1
      supportConnected := ⟨hconn.1, hconn.quotientGraph⟩
      coordinateMonotone := s.2
    }, rfl⟩
    left_inv d := by
      apply Subtype.ext
      rcases d with ⟨⟨support, state, supportConnected, coordinateMonotone⟩, hsupport⟩
      cases hsupport
      rfl
    right_inv s := by
      apply Subtype.ext
      rfl
  }
  have hmarked :
      (∑' d : HmsosPeriodicMarkedDefectsOnSupport φ D,
        hmsosPeriodicMarkedDefectActivity φ β d.1) =
      ∑' s : M, ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h s.1.1) := by
    calc
      _ = ∑' d : HmsosPeriodicMarkedDefectsOnSupport φ D,
          ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h (e d).1.1) := by
        apply tsum_congr
        intro d
        rfl
      _ = _ := e.tsum_eq
        (fun s : M => ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h s.1.1))
  have hsource :
      periodicHmsosDefectActivity φ β D =
      ∑' s : M, ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h s.1.1) := by
    unfold periodicHmsosDefectActivity
    change (∑' σ : PeriodicFiberQuotientDefect Q h D,
      if HMSOSLocalMonotonicity σ.1.1 then
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ.1) else 0) = _
    let f : PeriodicFiberQuotientDefect Q h D → ENNReal := fun s => ENNReal.ofReal
      (quotientFiberBoltzmannWeight β Q h s.1)
    calc
      _ = ∑' σ : PeriodicFiberQuotientDefect Q h D, M.indicator f σ := by
        apply tsum_congr
        intro σ
        by_cases hm : HMSOSLocalMonotonicity σ.1.1 <;> simp [M, f, hm]
      _ = ∑' s : M, f s.1 := (tsum_subtype M f).symm
  exact hmarked.trans hsource.symm

/-- The exact inverse pair between finite compatible marked families and complete monotone
periodic fiber states (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosPeriodicMarkedCompleteEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) ≃
      HmsosPeriodicCompleteFiberState φ where
  toFun := hmsosPeriodicMarkedFamily_toState
  invFun := hmsosPeriodicCompleteState_toMarkedFamily
  left_inv := hmsosPeriodicMarkedFamily_toState_toMarkedFamily
  right_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    exact hmsosPeriodicMarkedFamily_toState_toMarkedFamily_config σ

/-- A marked family is radius-truncated precisely when every full marked defect has its
footprint in the ball. -/
theorem hmsosPeriodicMarkedFamily_radiusCutoff_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    (∀ d ∈ F.1, hmsosPeriodicMarkedDefectInsideBall φ o r d) ↔
      HmsosRadiusTruncatedState φ o r (hmsosPeriodicMarkedFamily_toState F).1 := by
  classical
  let σ := hmsosPeriodicMarkedFamily_toState F
  constructor
  · intro hF
    refine ⟨σ.2, ?_⟩
    intro D hD
    let d := hmsosPeriodicCompleteState_componentAtom σ D hD
    have hdDecomp : d ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1 := by
      change d ∈ Finset.univ.image (fun E : {E // E ∈ quotientSupportComponentFamily
        (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ.1)} =>
            hmsosPeriodicCompleteState_componentAtom σ E.1 E.2)
      exact Finset.mem_image.mpr ⟨⟨D, hD⟩, Finset.mem_univ _, rfl⟩
    have hdF : d ∈ F.1 := by
      rw [hmsosPeriodicMarkedFamily_toState_toMarkedFamily F] at hdDecomp
      exact hdDecomp
    have hdSupport : d.support = D := rfl
    rw [← hdSupport]
    exact hF d hdF
  · intro hσ d hd
    have hdDecomp : d ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1 := by
      dsimp [σ]
      rw [hmsosPeriodicMarkedFamily_toState_toMarkedFamily F]
      exact hd
    rcases Finset.mem_image.mp hdDecomp with ⟨E, hE, hAtom⟩
    have hD : (hmsosPeriodicCompleteState_componentAtom σ E.1 E.2).support = E.1 := rfl
    have hD' : (hmsosPeriodicCompleteState_componentAtom σ E.1 E.2).support =
        (E.1 : Finset (TransverseTorus n Θ₁ Θ₂)) := by
      exact congrArg (fun T : Finset (TransverseQuotientSites
        (periodicFootprintQuotient n Θ₁ Θ₂)) =>
          (T : Finset (TransverseTorus n Θ₁ Θ₂))) hD
    have hdSupport : d.support = (E.1 : Finset (TransverseTorus n Θ₁ Θ₂)) := by
      exact (congrArg HmsosPeriodicMarkedDefect.support hAtom.symm).trans hD'
    change hmsosFootprintContainedInBall φ d.support o r
    rw [hdSupport]
    convert hσ.2 E.1 E.2 using 1 <;> rfl

/-- The exact radius-truncated marked-family carrier. -/
abbrev HmsosPeriodicMarkedAllowedFamily {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :=
  {F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) //
    ∀ d ∈ F.1, hmsosPeriodicMarkedDefectInsideBall φ o r d}

/-- The complete radius-truncated fiber and marked-family carriers are equivalent. -/
noncomputable def hmsosPeriodicMarkedTruncatedEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :
    HmsosPeriodicMarkedAllowedFamily φ o r ≃ HmsosRadiusTruncatedStateSpace φ o r where
  toFun F := by
    let σ := hmsosPeriodicMarkedFamily_toState F.1
    exact ⟨σ.1, (hmsosPeriodicMarkedFamily_radiusCutoff_iff φ o r F.1).mp F.2⟩
  invFun s := by
    let σ : HmsosPeriodicCompleteFiberState φ := ⟨s.1, s.2.1⟩
    refine ⟨hmsosPeriodicCompleteState_toMarkedFamily σ, ?_⟩
    have hrec : hmsosPeriodicMarkedFamily_toState
        (hmsosPeriodicCompleteState_toMarkedFamily σ) = σ := by
      apply Subtype.ext
      apply Subtype.ext
      exact hmsosPeriodicMarkedFamily_toState_toMarkedFamily_config σ
    have hcut : HmsosRadiusTruncatedState φ o r
        (hmsosPeriodicMarkedFamily_toState
          (hmsosPeriodicCompleteState_toMarkedFamily σ)).1 := by
      rw [hrec]
      simpa [σ] using s.2
    exact (hmsosPeriodicMarkedFamily_radiusCutoff_iff φ o r
      (hmsosPeriodicCompleteState_toMarkedFamily σ)).mpr hcut
  left_inv F := by
    apply Subtype.ext
    exact hmsosPeriodicMarkedFamily_toState_toMarkedFamily F.1
  right_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact hmsosPeriodicMarkedFamily_toState_toMarkedFamily_config
      ⟨s.1, s.2.1⟩

/-- The marked activity product is the Boltzmann weight of the reconstructed state. -/
theorem hmsosPeriodicMarkedFamily_weightFactorizationNNReal {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ))) :
    (familyWeight (hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) F : ENNReal) =
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight
        (hmsosPeriodicMarkedFamily_toState F).1) := by
  rw [hmsosPeriodicMarkedFamily_weightFactorization]
  unfold familyWeight markedGasFamilyWeight
  apply Finset.prod_congr rfl
  intro d hd
  rw [hmsosPeriodicMarkedDefectActivityNNReal_coe]

/-- Marked families whose atoms all lie in a specified type set. -/
abbrev HmsosPeriodicMarkedAllowedTypes {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (L : Set (HmsosPeriodicMarkedDefect φ)) :=
  {F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) //
    ∀ d ∈ F.1, d ∈ L}

/-- The source allowed-family carrier is the same finite marked family with its atom restriction
made explicit. -/
noncomputable def hmsosPeriodicMarkedAllowedGasEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (L : Set (HmsosPeriodicMarkedDefect φ)) :
    GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) L ≃
      HmsosPeriodicMarkedAllowedTypes φ L where
  toFun F := ⟨F.1, by
    intro d hd
    exact F.2 (by simpa using hd)⟩
  invFun F := ⟨F.1, by
    intro d hd
    exact F.2 d (by simpa using hd)⟩
  left_inv F := by
    apply Subtype.ext
    rfl
  right_inv F := by
    cases F
    rfl

/-- The source's allowed-family carrier for the radius-cutoff defect gas, reindexed directly to
the radius-truncated fiber states. -/
noncomputable def hmsosPeriodicMarkedTruncatedGasEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :
    GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ)
        (hmsosPeriodicMarkedDefectAllowed φ o r) ≃
      HmsosRadiusTruncatedStateSpace φ o r := by
  let e₁ := hmsosPeriodicMarkedAllowedGasEquiv φ
    (hmsosPeriodicMarkedDefectAllowed φ o r)
  let e₂ := hmsosPeriodicMarkedTruncatedEquiv φ o r
  exact e₁.trans e₂

/-- The complete source allowed-family carrier, including its hard-core compatibility proof,
reindexed directly to the complete monotone fiber states. -/
noncomputable def hmsosPeriodicMarkedAllowedTypesUnivEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    HmsosPeriodicMarkedAllowedTypes φ Set.univ ≃
      MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) where
  toFun F := F.val
  invFun F := ⟨F, by intro d hd; trivial⟩
  left_inv F := by apply Subtype.ext; rfl
  right_inv F := rfl

noncomputable def hmsosPeriodicMarkedCompleteGasEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ ≃
      HmsosPeriodicCompleteFiberState φ := by
  let e₁ := hmsosPeriodicMarkedAllowedGasEquiv φ Set.univ
  let e₀ := hmsosPeriodicMarkedAllowedTypesUnivEquiv φ
  let e₂ := hmsosPeriodicMarkedCompleteEquiv φ
  have e01 : HmsosPeriodicMarkedAllowedTypes φ Set.univ ≃
      MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) := e₀
  let e' := e₁.trans e01
  exact e'.trans e₂

/-- Reindexing the source partition over an allowed carrier gives the normalized marked-family
partition with the same NNReal activities. -/
theorem hmsosPeriodicMarkedPartition_eq_allowedTypes {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : HmsosPeriodicMarkedDefect φ → NNReal)
    (L : Set (HmsosPeriodicMarkedDefect φ)) :
    TiltedIsing.Impl.Ising.ContourGas.partition
      (G := hmsosPeriodicMarkedDefectCarrier φ) z L =
      ∑' F : HmsosPeriodicMarkedAllowedTypes φ L,
        markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
          (fun d => (z d : ENNReal)) F.1 := by
  classical
  let e := hmsosPeriodicMarkedAllowedGasEquiv φ L
  change (∑' F : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) L,
      familyWeight (hmsosPeriodicMarkedDefectCarrier φ) z F.1) = _
  calc
    _ = ∑' F : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) L,
        markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
          (fun d => (z d : ENNReal)) (e F).1 := by
            apply tsum_congr
            intro F
            rfl
    _ = ∑' F : HmsosPeriodicMarkedAllowedTypes φ L,
        markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
          (fun d => (z d : ENNReal)) F.1 :=
            e.tsum_eq (fun F => markedGasFamilyWeight
              (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
              (fun d => (z d : ENNReal)) F.1)

/-- The actual Boltzmann weight on a complete marked-fiber state. -/
noncomputable def hmsosPeriodicCompleteStateWeight {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (s : HmsosPeriodicCompleteFiberState φ) : ENNReal :=
  ENNReal.ofReal (quotientFiberBoltzmannWeight β
    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.1)

/-- Exact complete marked-polymer factorization of the partition function. The last sum is the
fiber normalizer, and `periodicFiber_retainedGas` further reindexes it by support families and
their retained marks (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPeriodicMarkedCompletePartition_eq_fiber {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    TiltedIsing.Impl.Ising.ContourGas.partition
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ =
    ∑' s : HmsosPeriodicCompleteFiberState φ,
      hmsosPeriodicCompleteStateWeight β φ s := by
  classical
  let z := hmsosPeriodicMarkedDefectActivityNNReal φ β
  let e₀ : HmsosPeriodicMarkedAllowedTypes φ Set.univ ≃
      MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) := {
    toFun F := F.1
    invFun F := ⟨F, by intro d hd; trivial⟩
    left_inv F := by
      apply Subtype.ext
      rfl
    right_inv F := rfl
  }
  let e := hmsosPeriodicMarkedCompleteEquiv φ
  calc
    _ = ∑' F : HmsosPeriodicMarkedAllowedTypes φ Set.univ,
          markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
            (fun d => (z d : ENNReal)) F.1 :=
          hmsosPeriodicMarkedPartition_eq_allowedTypes φ z Set.univ
    _ = ∑' F : HmsosPeriodicMarkedAllowedTypes φ Set.univ,
          markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
            (fun d => (z d : ENNReal)) (e₀ F) := by
          apply tsum_congr
          intro F
          rfl
    _ = ∑' F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)),
          markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
            (fun d => (z d : ENNReal)) F :=
          e₀.tsum_eq (fun F => markedGasFamilyWeight
            (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
            (fun d => (z d : ENNReal)) F)
    _ = ∑' F : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)),
          hmsosPeriodicCompleteStateWeight β φ (e F) := by
          apply tsum_congr
          intro F
          calc
            markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
                (fun d => (z d : ENNReal)) F =
              markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
                (hmsosPeriodicMarkedDefectActivity φ β) F := by
                  unfold markedGasFamilyWeight
                  apply Finset.prod_congr rfl
                  intro d hd
                  exact hmsosPeriodicMarkedDefectActivityNNReal_coe φ β d
            _ = hmsosPeriodicCompleteStateWeight β φ (e F) := by
                  simpa [e, hmsosPeriodicMarkedCompleteEquiv,
                    hmsosPeriodicCompleteStateWeight] using
                    (hmsosPeriodicMarkedFamily_weightFactorization β φ F).symm
    _ = ∑' s : HmsosPeriodicCompleteFiberState φ,
          hmsosPeriodicCompleteStateWeight β φ s :=
          e.tsum_eq (hmsosPeriodicCompleteStateWeight β φ)

/-- The complete periodic marked hard-core gas has finite normalizer at every temperature where
the periodic fiber weight is summable. -/
theorem hmsosPeriodicMarkedCompleteLaw_of_summable {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ := by
  classical
  refine ⟨?_⟩
  rw [hmsosPeriodicMarkedCompletePartition_eq_fiber β φ]
  have hraw (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight) : 0 ≤ quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ :=
    (quotientFiberBoltzmannWeight_pos β (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ).le
  let f : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight → NNReal :=
    fun σ => ⟨quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ, hraw σ⟩
  have hreal : Summable (fun σ => (f σ : ℝ)) := by
    apply (show (fun σ => (f σ : ℝ)) =
      quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight from ?_) ▸ hβ
    funext σ
    rfl
  have hfullTop : (∑' σ, (f σ : ENNReal)) ≠ ⊤ :=
    (ENNReal.tsum_coe_ne_top_iff_summable_coe).2 hreal
  have hsub : (∑' s : HmsosPeriodicCompleteFiberState φ,
      hmsosPeriodicCompleteStateWeight β φ s) ≤ ∑' σ, (f σ : ENNReal) := by
    let S : Set (QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight) := {σ | HMSOSLocalMonotonicity σ.1}
    change (∑' s : S,
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.1)) ≤ _
    rw [tsum_subtype S (fun σ => ENNReal.ofReal
      (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ))]
    apply ENNReal.tsum_le_tsum
    intro σ
    by_cases hm : HMSOSLocalMonotonicity σ.1
    · change (if HMSOSLocalMonotonicity σ.1 then ENNReal.ofReal
          (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight σ) else 0) ≤ (f σ : ENNReal)
      rw [if_pos hm, ENNReal.ofReal_eq_coe_nnreal (hraw σ)]
      exact le_rfl
    · change (if HMSOSLocalMonotonicity σ.1 then ENNReal.ofReal
          (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight σ) else 0) ≤ (f σ : ENNReal)
      rw [if_neg hm]
      simp [f]
  exact ne_top_of_le_ne_top hfullTop hsub

/-- The complete monotone-fiber normalizer is the retained-fiber normalizer. Applying
`periodicFiber_retainedGas` to the latter gives its support-family expansion with the full
retained marks (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPeriodicMarkedCompleteNormalizer_eq_retainedFiber {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    (∑' s : HmsosPeriodicCompleteFiberState φ,
      hmsosPeriodicCompleteStateWeight β φ s) =
      ∑' σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight,
        periodicFiberRetainedWeight (fun _ _ => True) β
          (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ.1 := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let S : Set (QuotientOneStepFiber Q φ.quotientHeight) :=
    {σ | HMSOSLocalMonotonicity σ.1}
  change (∑' σ : S, ENNReal.ofReal (quotientFiberBoltzmannWeight β
      Q φ.quotientHeight σ.1)) = _
  rw [tsum_subtype S (fun σ => ENNReal.ofReal (quotientFiberBoltzmannWeight β
    Q φ.quotientHeight σ))]
  apply tsum_congr
  intro σ
  by_cases hm : HMSOSLocalMonotonicity σ.1
  · change (if HMSOSLocalMonotonicity σ.1 then ENNReal.ofReal
        (quotientFiberBoltzmannWeight β Q φ.quotientHeight σ) else 0) =
      periodicFiberRetainedWeight (fun _ _ => True) β Q φ.quotientHeight σ.1
    rw [if_pos hm]
    exact (hmsosPeriodicRetainedWeight_eq_fiberWeight β φ σ hm).symm
  · change (if HMSOSLocalMonotonicity σ.1 then ENNReal.ofReal
        (quotientFiberBoltzmannWeight β Q φ.quotientHeight σ) else 0) =
      periodicFiberRetainedWeight (fun _ _ => True) β Q φ.quotientHeight σ.1
    rw [if_neg hm]
    have hnot : ¬ PeriodicFiberRetained (fun _ _ => True) σ.1 := by
      intro hretained
      exact hm ⟨hretained.1, hretained.2.1⟩
    simp [periodicFiberRetainedWeight, hnot]

/-- The retained-fiber identity in the previous theorem has the support-family normalizer
expansion from the insertion-factorization theorem. This is the normalizer form used by the
source's polymer factorization. -/
theorem hmsosPeriodicMarkedCompleteNormalizer_eq_supportFamilyExpansion {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    (∑' s : HmsosPeriodicCompleteFiberState φ,
      hmsosPeriodicCompleteStateWeight β φ s) =
      ∑' F : {F : Finset (Finset (TransverseQuotientSites
          (periodicFootprintQuotient n Θ₁ Θ₂))) //
          F ∈ quotientFiberHardCoreFamilies (periodicFootprintQuotient n Θ₁ Θ₂)},
        ∏ i : Fin (Fintype.card {D // D ∈ F.1}),
          ∑' σ : PeriodicFiberQuotientDefect
              (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight
              (quotientSupportFamilyEnum (periodicFootprintQuotient n Θ₁ Θ₂) F.1 i),
            periodicFiberRetainedWeight (fun _ _ => True) β
              (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ.1.1 := by
  rw [hmsosPeriodicMarkedCompleteNormalizer_eq_retainedFiber]
  exact periodicFiber_retainedGas (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight (fun _ _ => True)
    (by
      exact ⟨(hmsosPeriodicReferenceMonotone φ).1,
        (hmsosPeriodicReferenceMonotone φ).2, fun _ => trivial⟩) β

/-- Reindexing the radius-cutoff marked families gives the exact truncated fiber partition
function. -/
theorem hmsosPeriodicMarkedTruncatedPartition_eq_fiber {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :
    TiltedIsing.Impl.Ising.ContourGas.partition
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β)
      (hmsosPeriodicMarkedDefectAllowed φ o r) =
      ∑' s : HmsosRadiusTruncatedStateSpace φ o r,
        hmsosRadiusTruncatedStateWeight β φ o r s := by
  classical
  let L := hmsosPeriodicMarkedDefectAllowed φ o r
  let e₀ : HmsosPeriodicMarkedAllowedTypes φ L ≃
      HmsosPeriodicMarkedAllowedFamily φ o r := {
    toFun F := ⟨F.1, fun d hd => F.2 d (by simpa [L, hmsosPeriodicMarkedDefectAllowed] using hd)⟩
    invFun F := ⟨F.1, fun d hd => F.2 d (by simpa [L, hmsosPeriodicMarkedDefectAllowed] using hd)⟩
    left_inv F := by apply Subtype.ext; rfl
    right_inv F := by apply Subtype.ext; rfl
  }
  let e := hmsosPeriodicMarkedTruncatedEquiv φ o r
  calc
    _ = ∑' F : HmsosPeriodicMarkedAllowedTypes φ L,
          markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
            (fun d => (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) F.1 :=
          hmsosPeriodicMarkedPartition_eq_allowedTypes φ
            (hmsosPeriodicMarkedDefectActivityNNReal φ β) L
    _ = ∑' F : HmsosPeriodicMarkedAllowedTypes φ L,
          hmsosRadiusTruncatedStateWeight β φ o r (e (e₀ F)) := by
          apply tsum_congr
          intro F
          have hprod : markedGasFamilyWeight
              (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
              (fun d => (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal))
              (e₀ F).val =
              familyWeight (hmsosPeriodicMarkedDefectCarrier φ)
                (hmsosPeriodicMarkedDefectActivityNNReal φ β) (e₀ F).val := by
            unfold markedGasFamilyWeight TiltedIsing.Impl.Ising.ContourGas.familyWeight
            rfl
          have hstate : (e (e₀ F)).val =
              (hmsosPeriodicMarkedFamily_toState (e₀ F).val).val := rfl
          change markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
              (fun d => (hmsosPeriodicMarkedDefectActivityNNReal φ β d : ENNReal)) F.val = _
          rw [show F.val = (e₀ F).val from rfl, hprod,
            hmsosRadiusTruncatedStateWeight, hstate]
          exact hmsosPeriodicMarkedFamily_weightFactorizationNNReal β φ (e₀ F).val
    _ = ∑' s : HmsosRadiusTruncatedStateSpace φ o r,
          hmsosRadiusTruncatedStateWeight β φ o r s :=
          (e₀.trans e).tsum_eq (hmsosRadiusTruncatedStateWeight β φ o r)

/-- The actual footprint-truncated marked hard-core gas has finite normalizer whenever the
complete periodic fiber has summable Boltzmann weight. -/
theorem hmsosPeriodicMarkedTruncatedLaw_of_summable {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β)
      (hmsosPeriodicMarkedDefectAllowed φ o r) := by
  refine ⟨?_⟩
  rw [hmsosPeriodicMarkedTruncatedPartition_eq_fiber β φ o r]
  exact (hmsosRadiusTruncatedStateWeight_normalizer_good β φ o r hβ).2

/-- The finite-family map to the radius-truncated fiber is an exact measure identification:
its activity product is the fiber Boltzmann weight and both normalized laws use the same
partition function. -/
theorem hmsosPeriodicMarkedTruncatedLaw_map_eq_fiber {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    let hgas := hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r hβ
    (TiltedIsing.Impl.Ising.ContourGas.lawPMF hgas).map
        (hmsosPeriodicMarkedTruncatedGasEquiv φ o r) =
      hmsosRadiusTruncatedStatePMF_of_summable β φ o r hβ := by
  classical
  dsimp only
  let L := hmsosPeriodicMarkedDefectAllowed φ o r
  let e₁ : GasAllowedFamily
      (G := hmsosPeriodicMarkedDefectCarrier φ) L ≃
        HmsosPeriodicMarkedAllowedFamily φ o r := {
    toFun F := ⟨F.1, fun d hd => F.2 (by simpa [L, hmsosPeriodicMarkedDefectAllowed] using hd)⟩
    invFun F := ⟨F.1, fun d hd => F.2 d (by simpa [L, hmsosPeriodicMarkedDefectAllowed] using hd)⟩
    left_inv F := by apply Subtype.ext; apply Subtype.ext; rfl
    right_inv F := by apply Subtype.ext; rfl
  }
  let e₂ := hmsosPeriodicMarkedTruncatedEquiv φ o r
  let e := e₁.trans e₂
  let w₁ := fun F : GasAllowedFamily
      (G := hmsosPeriodicMarkedDefectCarrier φ) L =>
        familyWeight (hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) F.1
  let w₂ := hmsosRadiusTruncatedStateWeight β φ o r
  have hweight (F : GasAllowedFamily
      (G := hmsosPeriodicMarkedDefectCarrier φ) L) : w₁ F = w₂ (e F) := by
    change familyWeight (hmsosPeriodicMarkedDefectCarrier φ)
        (hmsosPeriodicMarkedDefectActivityNNReal φ β) F.val =
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight (e F).val)
    have hstate : (e F).val =
        (hmsosPeriodicMarkedFamily_toState (e₁ F).val).val := rfl
    rw [show F.val = (e₁ F).val from rfl, hstate]
    exact hmsosPeriodicMarkedFamily_weightFactorizationNNReal β φ (e₁ F).val
  have hsum₁ := hmsosPeriodicMarkedTruncatedPartition_eq_fiber β φ o r
  have hsum₂ := hmsosRadiusTruncatedStateWeight_normalizer_good β φ o r hβ
  have hpos₁ : (∑' F, w₁ F) ≠ 0 := by
    rw [show (∑' F, w₁ F) = TiltedIsing.Impl.Ising.ContourGas.partition
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L from rfl]
    exact TiltedIsing.Impl.Ising.ContourGas.partition_ne_zero _ _
  have htop₁ : (∑' F, w₁ F) ≠ ⊤ := by
    rw [show (∑' F, w₁ F) = TiltedIsing.Impl.Ising.ContourGas.partition
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L from rfl]
    exact (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r hβ).partition_ne_top
  have hpos₂ : (∑' s, w₂ s) ≠ 0 := by simpa [w₂] using hsum₂.1
  have htop₂ : (∑' s, w₂ s) ≠ ⊤ := by simpa [w₂] using hsum₂.2
  have hnorm := normalizedMarkedLaw_map_eq_of_equiv w₁ w₂ e
    (fun F => e F) (fun s => s) hweight (fun _ => rfl)
    hpos₁ htop₁ hpos₂ htop₂
  have hnorm' : (PMF.normalize w₁ hpos₁ htop₁).map (fun F => e F) =
      PMF.normalize w₂ hpos₂ htop₂ := by
    calc
      _ = (PMF.normalize w₂ hpos₂ htop₂).map (fun s => s) := hnorm
      _ = PMF.normalize w₂ hpos₂ htop₂ := by
        change (PMF.normalize w₂ hpos₂ htop₂).map id = _
        exact PMF.map_id _
  have hfun : (fun F => e F) = hmsosPeriodicMarkedTruncatedGasEquiv φ o r := by
    funext F
    rfl
  rw [hfun] at hnorm'
  simpa [TiltedIsing.Impl.Ising.ContourGas.lawPMF, w₁, w₂,
    hmsosRadiusTruncatedStatePMF_of_summable] using hnorm'

/-- The normalized law on the complete monotone periodic fiber. -/
noncomputable def hmsosPeriodicCompleteFiberPMF_of_summable {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    PMF (HmsosPeriodicCompleteFiberState φ) := by
  have hgas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ
  have hpart := hmsosPeriodicMarkedCompletePartition_eq_fiber β φ
  have hpos : (∑' s : HmsosPeriodicCompleteFiberState φ,
      hmsosPeriodicCompleteStateWeight β φ s) ≠ 0 := by
    rw [← hpart]
    exact TiltedIsing.Impl.Ising.ContourGas.partition_ne_zero _ _
  have htop : (∑' s : HmsosPeriodicCompleteFiberState φ,
      hmsosPeriodicCompleteStateWeight β φ s) ≠ ⊤ := by
    rw [← hpart]
    exact hgas.partition_ne_top
  exact PMF.normalize (hmsosPeriodicCompleteStateWeight β φ) hpos htop

/-- Exact complete-fiber measure identification: the source marked hard-core gas, after mapping
each compatible marked family to its reconstructed spin state, is the normalized periodic fiber
law. The partition identity is the marked form of `lem:polymer-factorization`; its equivalent
retained support-family normalizer is `periodicFiber_retainedGas`. -/
theorem hmsosPeriodicMarkedCompleteLaw_map_eq_fiber {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    let hgas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ
    (TiltedIsing.Impl.Ising.ContourGas.lawPMF hgas).map
        (hmsosPeriodicMarkedCompleteGasEquiv φ) =
      hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ := by
  classical
  dsimp only
  let hgas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ
  let e₁ := hmsosPeriodicMarkedAllowedGasEquiv φ Set.univ
  let e₀ := hmsosPeriodicMarkedAllowedTypesUnivEquiv φ
  let e₂ := hmsosPeriodicMarkedCompleteEquiv φ
  let e' := e₁.trans e₀
  let e := e'.trans e₂
  let w₁ := fun F : GasAllowedFamily
      (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ =>
        familyWeight (hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) F.val
  let w₂ := hmsosPeriodicCompleteStateWeight β φ
  have hweight (F : GasAllowedFamily
      (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ) : w₁ F = w₂ (e F) := by
    change familyWeight (hmsosPeriodicMarkedDefectCarrier φ)
        (hmsosPeriodicMarkedDefectActivityNNReal φ β) F.val = _
    let m : MarkedGasFamily (hmsosPeriodicMarkedDefectsCompatible (φ := φ)) :=
      e₀ (e₁ F)
    have hset : F.val.val = m.val := rfl
    have hsourceProd : familyWeight (hmsosPeriodicMarkedDefectCarrier φ)
        (hmsosPeriodicMarkedDefectActivityNNReal φ β) F.val =
      markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
        (hmsosPeriodicMarkedDefectActivity φ β) m := by
      unfold TiltedIsing.Impl.Ising.ContourGas.familyWeight markedGasFamilyWeight
      rw [hset]
      apply Finset.prod_congr rfl
      intro d hd
      exact hmsosPeriodicMarkedDefectActivityNNReal_coe φ β d
    have hstate : (e F).val =
        (hmsosPeriodicMarkedFamily_toState m).val := rfl
    calc
      _ = markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
          (hmsosPeriodicMarkedDefectActivity φ β) m := hsourceProd
      _ = hmsosPeriodicCompleteStateWeight β φ (e F) := by
          change markedGasFamilyWeight (hmsosPeriodicMarkedDefectsCompatible (φ := φ))
              (hmsosPeriodicMarkedDefectActivity φ β) m =
            ENNReal.ofReal (quotientFiberBoltzmannWeight β
              (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight (e F).val)
          calc
            _ = ENNReal.ofReal (quotientFiberBoltzmannWeight β
                (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight
                (hmsosPeriodicMarkedFamily_toState m).val) :=
                  (hmsosPeriodicMarkedFamily_weightFactorization β φ m).symm
            _ = ENNReal.ofReal (quotientFiberBoltzmannWeight β
                (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight (e F).val) :=
                  congrArg (fun σ : QuotientOneStepFiber
                    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight =>
                    ENNReal.ofReal (quotientFiberBoltzmannWeight β
                      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ)
                    ) hstate.symm
  have hpos₁ : (∑' F, w₁ F) ≠ 0 := by
    change TiltedIsing.Impl.Ising.ContourGas.partition
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ ≠ 0
    exact TiltedIsing.Impl.Ising.ContourGas.partition_ne_zero _ _
  have htop₁ : (∑' F, w₁ F) ≠ ⊤ := by
    change TiltedIsing.Impl.Ising.ContourGas.partition
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ ≠ ⊤
    exact hgas.partition_ne_top
  have hpart := hmsosPeriodicMarkedCompletePartition_eq_fiber β φ
  have hpos₂ : (∑' s, w₂ s) ≠ 0 := by
    rw [← hpart]
    exact TiltedIsing.Impl.Ising.ContourGas.partition_ne_zero _ _
  have htop₂ : (∑' s, w₂ s) ≠ ⊤ := by
    rw [← hpart]
    exact hgas.partition_ne_top
  have hnorm := normalizedMarkedLaw_map_eq_of_equiv w₁ w₂ e
    (fun F => e F) (fun s => s) hweight (fun _ => rfl)
    hpos₁ htop₁ hpos₂ htop₂
  have hnorm' : (PMF.normalize w₁ hpos₁ htop₁).map (fun F => e F) =
      PMF.normalize w₂ hpos₂ htop₂ := by
    calc
      _ = (PMF.normalize w₂ hpos₂ htop₂).map (fun s => s) := hnorm
      _ = PMF.normalize w₂ hpos₂ htop₂ := by
        change (PMF.normalize w₂ hpos₂ htop₂).map id = _
        exact PMF.map_id _
  have hfun : (fun F => e F) = hmsosPeriodicMarkedCompleteGasEquiv φ := by
    funext F
    rfl
  rw [hfun] at hnorm'
  simpa [TiltedIsing.Impl.Ising.ContourGas.lawPMF, w₁, w₂,
    hmsosPeriodicCompleteFiberPMF_of_summable] using hnorm'

/-- Concrete marked-polymer instance of the carrier-independent two-copy switching bound. Both
laws are the actual complete and footprint-truncated periodic fiber laws by the exact normalized
identifications above (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosPeriodicMarkedFiberTV_le_joinMass_of_summable {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosAllowedFamilyTV
      (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
      (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hβ⟩)
      (hmsosPeriodicMarkedDefectView φ A) ≤
    hmsosAllowedFamilyJoinMass
      (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
      (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hβ⟩)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) := by
  exact hmsosPeriodicMarkedFiberTV_le_joinMass φ β o r
    (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
    (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hβ⟩) A

/-- After observing the source defect list, the marked radius-truncated polymer law is exactly
the kernel `K_{A,r}` from the carrier setup. -/
theorem hmsosPeriodicMarkedTruncatedLaw_map_eq_kernel {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    let hgas := hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r hβ
    (TiltedIsing.Impl.Ising.ContourGas.lawPMF hgas).map
      (fun F => hmsosDefectList φ A
        (hmsosPeriodicMarkedTruncatedGasEquiv φ o r F).val) =
      hmsosConditionalLocalityKernel_of_summable β φ A o r hβ := by
  classical
  have hmap := hmsosPeriodicMarkedTruncatedLaw_map_eq_fiber β φ o r hβ
  have hobs := congrArg (fun P : PMF (HmsosRadiusTruncatedStateSpace φ o r) =>
    P.map (fun s => hmsosDefectList φ A s.val)) hmap
  simpa [hmsosConditionalLocalityKernel_of_summable, PMF.map_comp,
    Function.comp_def] using hobs

/-- The same exact identification for the complete periodic-fiber defect-list law. -/
theorem hmsosPeriodicMarkedCompleteLaw_map_eq_completeKernel {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    let hgas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ
    (TiltedIsing.Impl.Ising.ContourGas.lawPMF hgas).map
      (fun F => hmsosDefectList φ A
        (hmsosPeriodicMarkedCompleteGasEquiv φ F).val) =
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hβ).map
        (fun s => hmsosDefectList φ A s.val) := by
  classical
  have hmap := hmsosPeriodicMarkedCompleteLaw_map_eq_fiber β φ hβ
  have hobs := congrArg (fun P : PMF (HmsosPeriodicCompleteFiberState φ) =>
    P.map (fun s => hmsosDefectList φ A s.val)) hmap
  simpa [PMF.map_comp, Function.comp_def] using hobs

end TiltedIsing.Impl.Hmsos

end
