-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityIntrinsicActivity
public import TiltedIsing.Impl.Lozenge.GeometryMixedLocalityActivity

/-! # The two HMSOS tests on the actual quotient fiber correspondence

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]; the proof of Lemma 4.10 [`lem:periodic-locality`]. The quotient configuration equivalences
must also preserve the two transverse coordinate monotonicities. The
unrestricted quotient estimate is only a bound for this constrained activity.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem set_nbhd1_of_eq_or_star (D : Set Square) {x y : Square}
    (hx : x ∈ D) (hxy : y = x ∨ SqStarAdj y x) : y ∈ nbhd1 D := by
  change sInf ((fun v => (sqStarDist y v : WithTop ℕ)) '' D) ≤ 1
  apply (sInf_le (Set.mem_image_of_mem _ hx)).trans
  have hd : sqStarDist y x ≤ 1 := by
    rw [sqStarDist_eq_supDist]
    rcases hxy with rfl | hxy
    · simp
    · rw [hxy.2]
  exact_mod_cast hd

/-- Exterior replacement preserves each local coordinate monotonicity. -/
theorem periodicReplaceExterior_antitone (h g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (hsupport : PlaneDiffSupport σ h = D)
    (heq : ∀ x ∈ nbhd1 D, h x = g x)
    (i : Fin 3) (hmono : AntitoneIn i σ) (hbase : AntitoneIn i (sosSpin g)) :
    AntitoneIn i (periodicReplaceExterior g D σ) := by
  intro c
  have hp := squareOfCube_step c i
  have hpr : squareOfCube c = squareOfCube (stepCube c i) ∨
      SqStarAdj (squareOfCube c) (squareOfCube (stepCube c i)) := by
    rcases hp with hp | hp
    · exact Or.inl hp.symm
    · exact Or.inr ((show sqStarGraph.Adj _ _ from hp).symm)
  have hl := periodicReplaceExterior_agrees h g D σ hsupport heq
  by_cases hc : squareOfCube c ∈ D
  · rw [← hl c (periodicSupport_mem_nbhd1 D hc),
      ← hl (stepCube c i) (set_nbhd1_of_eq_or_star D hc hp)]
    exact hmono c
  · by_cases hd : squareOfCube (stepCube c i) ∈ D
    · rw [← hl c (set_nbhd1_of_eq_or_star D hd hpr),
        ← hl (stepCube c i) (periodicSupport_mem_nbhd1 D hd)]
      exact hmono c
    · simpa [periodicReplaceExterior, hc, hd] using hbase c

/-- Both HMSOS tests are preserved in both directions of exterior replacement. -/
theorem periodicReplaceExterior_hmsos_iff (h g : Square → ℤ) (D : Set Square)
    (σ : Cube → Bool) (hsupport : PlaneDiffSupport σ h = D)
    (heq : ∀ x ∈ nbhd1 D, h x = g x)
    (hh : HMSOSLocalMonotonicity (sosSpin h))
    (hg : HMSOSLocalMonotonicity (sosSpin g)) :
    HMSOSLocalMonotonicity (periodicReplaceExterior g D σ) ↔ HMSOSLocalMonotonicity σ := by
  have hsτ := periodicReplaceExterior_support h g D σ hsupport
    (fun x hx => heq x (periodicSupport_mem_nbhd1 D hx))
  constructor
  · intro hτ
    have hback : HMSOSLocalMonotonicity
        (periodicReplaceExterior h D (periodicReplaceExterior g D σ)) :=
      ⟨periodicReplaceExterior_antitone g h D _ hsτ (fun x hx => (heq x hx).symm) 0 hτ.1 hh.1,
        periodicReplaceExterior_antitone g h D _ hsτ (fun x hx => (heq x hx).symm) 1 hτ.2 hh.2⟩
    rwa [periodicReplaceExterior_inverse h g D σ hsupport] at hback
  · intro hσ
    exact ⟨periodicReplaceExterior_antitone h g D σ hsupport heq 0 hσ.1 hg.1,
      periodicReplaceExterior_antitone h g D σ hsupport heq 1 hσ.2 hg.2⟩

private theorem diagonalShiftSpin_hmsos (k : ℤ) (σ : Cube → Bool)
    (hσ : HMSOSLocalMonotonicity σ) : HMSOSLocalMonotonicity (diagonalShiftSpin k σ) := by
  have hstep (c : Cube) (i : Fin 3) :
      stepCube c i + (k, k, k) = stepCube (c + (k, k, k)) i := by
    fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.add_def] <;> ring
  constructor
  · intro c
    simpa only [diagonalShiftSpin, hstep] using hσ.1 (c + (k, k, k))
  · intro c
    simpa only [diagonalShiftSpin, hstep] using hσ.2 (c + (k, k, k))

/-- A common diagonal translation preserves the two HMSOS tests exactly. -/
theorem diagonalShiftSpin_hmsos_iff (k : ℤ) (σ : Cube → Bool) :
    HMSOSLocalMonotonicity (diagonalShiftSpin k σ) ↔ HMSOSLocalMonotonicity σ := by
  constructor
  · intro hσ
    have hback := diagonalShiftSpin_hmsos (-k) _ hσ
    rwa [diagonalShiftSpin_inverse] at hback
  · exact diagonalShiftSpin_hmsos k σ

/-- The generic constrained activity is the actual quotient-fiber sum with
the source's two transverse HMSOS tests (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]; the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
def quotientHmsosDefectActivity (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) : ENNReal :=
  ∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
    if HMSOSLocalMonotonicity σ.val.val then
      ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ.val) else 0

/-- Local exterior replacement preserves the actual HMSOS activity, including
its additional transverse monotonicities. -/
theorem quotientHmsosDefectActivity_eq_of_localHeight (β : ℝ) (Q : FiniteTransverseQuotient)
    (h g : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (heq : ∀ x ∈ nbhd1 (quotientSupportLift Q D), h.1 x = g.1 x)
    (hh : HMSOSLocalMonotonicity (sosSpin h.val))
    (hg : HMSOSLocalMonotonicity (sosSpin g.val)) :
    quotientHmsosDefectActivity β Q h D = quotientHmsosDefectActivity β Q g D := by
  let e := quotientFiberExteriorEquiv Q h g D heq
  unfold quotientHmsosDefectActivity
  calc
    _ = ∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
        if HMSOSLocalMonotonicity (e σ).val.val then
          ENNReal.ofReal (quotientFiberBoltzmannWeight β Q g (e σ).val) else 0 := by
      apply tsum_congr
      intro σ
      have hs := (quotientFiberDefectSupport_lift_set Q h σ.val).trans
        (congrArg (quotientSupportLift Q) σ.property)
      have hm : HMSOSLocalMonotonicity σ.val.val ↔ HMSOSLocalMonotonicity (e σ).val.val :=
        (periodicReplaceExterior_hmsos_iff h.val g.val _ σ.val.val hs heq hh hg).symm
      apply if_congr hm
      · unfold quotientFiberBoltzmannWeight
        rw [show quotientFiberExcess Q g (e σ).val = quotientFiberExcess Q h σ.val from
          quotientFiberExteriorEquiv_excess Q h g D heq σ]
      · rfl
    _ = _ := e.tsum_eq (fun σ => if HMSOSLocalMonotonicity σ.val.val then
      ENNReal.ofReal (quotientFiberBoltzmannWeight β Q g σ.val) else 0)

/-- The common diagonal ambiguity preserves the constrained quotient activity. -/
theorem quotientHmsosDefectActivity_diagonalShift (β : ℝ) (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) :
    quotientHmsosDefectActivity β Q h D =
      quotientHmsosDefectActivity β Q (quotientDiagonalShiftHeight Q k h)
        (quotientDiagonalShiftSupport Q k D) := by
  let e := quotientFixedSupportDiagonalShiftEquiv Q k h D
  unfold quotientHmsosDefectActivity
  calc
    _ = ∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
        if HMSOSLocalMonotonicity (e σ).val.val then
          ENNReal.ofReal (quotientFiberBoltzmannWeight β Q
            (quotientDiagonalShiftHeight Q k h) (e σ).val) else 0 := by
      apply tsum_congr
      intro σ
      have hm : HMSOSLocalMonotonicity σ.val.val ↔ HMSOSLocalMonotonicity (e σ).val.val :=
        (diagonalShiftSpin_hmsos_iff k σ.val.val).symm
      apply if_congr hm
      · unfold quotientFiberBoltzmannWeight
        change ENNReal.ofReal (Real.exp (-β * (quotientFiberExcess Q h σ.val : ℝ))) =
          ENNReal.ofReal (Real.exp (-β * (quotientFiberExcess Q
            (quotientDiagonalShiftHeight Q k h) (quotientFiberDiagonalShift Q k h σ.val) : ℝ)))
        rw [quotientFiberDiagonalShift_excess]
      · rfl
    _ = _ := e.tsum_eq (fun σ => if HMSOSLocalMonotonicity σ.val.val then
      ENNReal.ofReal (quotientFiberBoltzmannWeight β Q (quotientDiagonalShiftHeight Q k h) σ.val) else 0)

end
end TiltedIsing.Impl.RG
