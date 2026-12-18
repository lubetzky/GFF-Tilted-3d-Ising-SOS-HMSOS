-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PeriodicFiberHmsosPartition
public import TiltedIsing.Impl.Sos.InnerGasEnergy

/-! # Energy bookkeeping for the outer periodic fiber

Eq. (3.5) [`eq:periodic-fiber-pressure`]: the quotient excess in the HMSOS series must be the
actual frozen Ising energy difference. Exchange the first two coordinates
and reuse the inner sorting-cell energy reindexing.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- Exchange the two horizontal coordinates to compare the outer and
inner sorting cells, Proposition 3.8 [`prop:periodic-fiber`]; §3.2 [`sec:sos`]. -/
def periodicFiberSwapXY (c : Cube) : Cube := (c.2.1, c.1, c.2.2)

private def periodicFiberSwapDir (j : Fin 3) : Fin 3 :=
  if j = 0 then 1 else if j = 1 then 0 else 2

private theorem swapXY_twice (c : Cube) : periodicFiberSwapXY (periodicFiberSwapXY c) = c := rfl
private theorem swapDir_twice (j : Fin 3) :
    periodicFiberSwapDir (periodicFiberSwapDir j) = j := by fin_cases j <;> rfl
private theorem swapXY_step (c : Cube) (j : Fin 3) :
    periodicFiberSwapXY (c + TiltedIsing.unitVec j) =
      periodicFiberSwapXY c + TiltedIsing.unitVec (periodicFiberSwapDir j) := by
  fin_cases j <;> rfl

/-- Swapping horizontal axes swaps the physical slopes and preserves the
slab carrier, §3.1.3 [`sec:periodic-hmsos`]. -/
theorem periodicFiber_swapXY_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (fun c => σ (periodicFiberSwapXY c)) ∈ TiltedIsing.tiltedConfigs n Θ₂ Θ₁ M := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact ⟨(hσ.1 (periodicFiberSwapXY c)).2, (hσ.1 (periodicFiberSwapXY c)).1⟩
  · intro c hc
    apply hσ.2.1 (periodicFiberSwapXY c)
    simpa [TiltedIsing.InBottomSlab, periodicFiberSwapXY, add_comm] using hc
  · intro c hc
    apply hσ.2.2 (periodicFiberSwapXY c)
    simpa [TiltedIsing.InTopSlab, periodicFiberSwapXY, add_comm] using hc

/-- Horizontal axis exchange preserves the frozen Ising energy, since it
permutes precisely its fundamental-cell bonds, Definition 1.1 [`def:3dIsing`]. -/
theorem periodicFiber_energy_swapXY (n : ℕ+) (σ : Cube → Bool) :
    TiltedIsing.isingEnergy n (fun c => σ (periodicFiberSwapXY c)) =
      TiltedIsing.isingEnergy n σ := by
  have he (τ : Cube → Bool) : TiltedIsing.isingEnergy n τ =
      Set.ncard {p : Cube × Fin 3 |
        (0 ≤ p.1.1 ∧ p.1.1 < (n : ℤ) ∧ 0 ≤ p.1.2.1 ∧ p.1.2.1 < (n : ℤ)) ∧
          τ p.1 ≠ τ (p.1 + TiltedIsing.unitVec p.2)} := by
    unfold TiltedIsing.isingEnergy
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, and_assoc]
    rfl
  rw [he, he]
  apply Set.ncard_congr (fun p _ => (periodicFiberSwapXY p.1, periodicFiberSwapDir p.2))
  · intro p hp
    refine ⟨⟨hp.1.2.2.1, hp.1.2.2.2, hp.1.1, hp.1.2.1⟩, ?_⟩
    simpa [swapXY_step] using hp.2
  · intro p q hp hq he
    have h := congrArg (fun r : Cube × Fin 3 =>
      (periodicFiberSwapXY r.1, periodicFiberSwapDir r.2)) he
    simpa [swapXY_twice, swapDir_twice] using h
  · intro p hp
    refine ⟨(periodicFiberSwapXY p.1, periodicFiberSwapDir p.2), ?_, ?_⟩
    · refine ⟨⟨hp.1.2.2.1, hp.1.2.2.2, hp.1.1, hp.1.2.1⟩, ?_⟩
      simpa [swapXY_step, swapXY_twice, swapDir_twice] using hp.2
    · simp [swapXY_twice, swapDir_twice]

/-- The two projected period subgroups agree after exchanging the
horizontal axes, Proposition 3.8 [`prop:periodic-fiber`]; §3.2 [`sec:sos`]. -/
theorem periodicFiber_outerPeriods_eq_inner (n Θ₁ Θ₂ : ℕ+) :
    transverseLattice n Θ₁ Θ₂ = innerTransverseLattice n Θ₂ Θ₁ := by
  ext p
  constructor
  · rintro ⟨⟨a,b⟩, h⟩
    refine ⟨(b,a), ?_⟩
    rw [innerPeriodMap_apply, ← h, transversePeriods_apply]
    ext <;> ring
  · rintro ⟨⟨a,b⟩, h⟩
    refine ⟨(b,a), ?_⟩
    rw [transversePeriods_apply, ← h, innerPeriodMap_apply]
    ext <;> ring

private theorem quotient_eq_of_periods_offsets (Q Q' : FiniteTransverseQuotient)
    (hp : Q.periods = Q'.periods)
    (ho : ∀ (p : Q.periods) (q : Q'.periods), p.1 = q.1 →
      Q.heightOffset p = Q'.heightOffset q) : Q = Q' := by
  cases Q with
  | mk P hP o =>
    cases Q' with
    | mk P' hP' o' =>
      dsimp at hp ho
      subst P'
      have he : o = o' := by
        ext p
        exact ho p p rfl
      subst o'
      rfl

/-- Sorting-cell carriers agree, including the physical height offsets,
under horizontal axis exchange, Proposition 3.8 [`prop:periodic-fiber`]; §3.2 [`sec:sos`]. -/
theorem periodicFiber_outerQuotient_eq_inner (n Θ₁ Θ₂ : ℕ+) :
    periodicHmsosFiberQuotient n Θ₁ Θ₂ = innerQuotientCarrier n Θ₂ Θ₁ := by
  apply quotient_eq_of_periods_offsets
  · exact periodicFiber_outerPeriods_eq_inner n Θ₁ Θ₂
  · intro p q hpq
    let ab := (t1TransversePeriodEquiv n Θ₁ Θ₂).symm p
    let cd := innerPeriodLabel n Θ₂ Θ₁ q
    have hab : transversePeriods n Θ₁ Θ₂ ab = p.1 := by
      exact congrArg Subtype.val ((t1TransversePeriodEquiv n Θ₁ Θ₂).apply_symm_apply p)
    have hcd : innerPeriodMap n Θ₂ Θ₁ cd = q.1 := innerPeriodLabel_spec n Θ₂ Θ₁ q
    have heq := hab.trans (hpq.trans hcd.symm)
    rw [transversePeriods_apply, innerPeriodMap_apply] at heq
    have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hθ : (Θ₁ : ℤ) ≠ 0 := by exact_mod_cast Θ₁.ne_zero
    have hbc : ab.2 = cd.1 := by
      apply mul_right_cancel₀ hn
      simpa [mul_comm] using congrArg Prod.fst heq
    have had : ab.1 = cd.2 := by
      apply mul_right_cancel₀ hθ
      have he := congrArg Prod.snd heq
      rw [hbc] at he
      nlinarith
    change ab.1 * (n : ℤ) = (n : ℤ) * cd.2
    rw [had, mul_comm]

/-- The frozen energy can be counted on the outer sorting cell,
Proposition 3.8 [`prop:periodic-fiber`]. -/
theorem periodicFiber_energy_eq_outerOrbit (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingEnergy n σ =
      innerGasOrbitEnergy n Θ₁ (axisRotatedConfig 0 σ) := by
  rw [← periodicFiber_energy_swapXY n σ]
  exact isingEnergy_eq_innerGasOrbitEnergy n Θ₂ Θ₁ M _
    (periodicFiber_swapXY_mem n Θ₁ Θ₂ M σ hσ)

/-- Quotient excess on the outer carrier is the difference of its
sorting-cell bond energies, eq. (3.5) [`eq:periodic-fiber-pressure`]. -/
theorem periodicFiber_excess_eq_outerOrbit (n Θ₁ Θ₂ : ℕ+)
    (h : QuotientPeriodicHeight (periodicHmsosFiberQuotient n Θ₁ Θ₂))
    (σ : Cube → Bool)
    (D : Set (TransverseQuotientSites (periodicHmsosFiberQuotient n Θ₁ Θ₂)))
    (hmod : IsQuotientModification (periodicHmsosFiberQuotient n Θ₁ Θ₂) σ h D) :
    quotientPreimageExcessOn (periodicHmsosFiberQuotient n Θ₁ Θ₂) σ D =
      innerGasOrbitEnergy n Θ₁ σ - innerGasOrbitEnergy n Θ₁ (sosSpin h.1) := by
  have H : ∀ Q : FiniteTransverseQuotient, Q = innerQuotientCarrier n Θ₂ Θ₁ →
      ∀ (g : QuotientPeriodicHeight Q) (τ : Cube → Bool)
        (S : Set (TransverseQuotientSites Q)), IsQuotientModification Q τ g S →
        quotientPreimageExcessOn Q τ S =
          innerGasOrbitEnergy n Θ₁ τ - innerGasOrbitEnergy n Θ₁ (sosSpin g.1) := by
    intro Q hQ
    subst Q
    exact innerGas_quotientPreimageExcessOn_eq_orbitEnergy_sub n Θ₂ Θ₁
  exact H _ (periodicFiber_outerQuotient_eq_inner n Θ₁ Θ₂) h σ D hmod

/-- The quotient excess of an actual outer-fiber state is its frozen
Ising energy drop across the first sorting move, eq. (3.5) [`eq:periodic-fiber-pressure`]. -/
theorem periodicFiber_excess_eq_isingEnergy (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (H : HmsosOuterFiber n Θ₁ Θ₂ M φ.1) :
    quotientFiberExcess _ _ (periodicFiber_toQuotient n Θ₁ Θ₂ M φ H) =
      TiltedIsing.isingEnergy n H.1.1 - TiltedIsing.isingEnergy n φ.1 := by
  let Q := periodicHmsosFiberQuotient n Θ₁ Θ₂
  let h := periodicHmsosFiberReferenceHeight n Θ₁ Θ₂ M φ
  let q := periodicFiber_toQuotient n Θ₁ Θ₂ M φ H
  let D := quotientFiberDefectSupport Q h q
  have hm : IsQuotientModification Q q.1 h D := by
    refine ⟨q.2.1, q.2.2.1, q.2.2.2, ?_⟩
    simpa [D, quotientFiberDefectSupportFinset] using quotientFiberDefectSupport_lift Q h q
  have he := periodicFiber_excess_eq_outerOrbit n Θ₁ Θ₂ h q.1 D hm
  change quotientFiberExcess Q h q = _
  change quotientPreimageExcessOn Q q.1 D = _
  rw [he]
  have href : sosSpin h.1 = axisRotatedConfig 0 φ.1 :=
    (periodicFiber_rotated_reference n Θ₁ Θ₂ M φ).symm
  rw [href, ← periodicFiber_energy_eq_outerOrbit n Θ₁ Θ₂ M _ φ.2.1]
  change innerGasOrbitEnergy n Θ₁ (axisRotatedConfig 0 H.1.1) - _ = _
  rw [← periodicFiber_energy_eq_outerOrbit n Θ₁ Θ₂ M _ H.1.2.1]

/-- The Boltzmann weight uses the original frozen finite-cell energy,
not merely an unrelated quotient energy, eq. (3.5) [`eq:periodic-fiber-pressure`]. -/
theorem periodicHmsosFiberBoltzmannWeight_eq_physical (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (H : HmsosOuterFiber n Θ₁ Θ₂ M φ.1) :
    periodicHmsosFiberBoltzmannWeight β n Θ₁ Θ₂ M φ H =
      Real.exp (-β * ((TiltedIsing.isingEnergy n H.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n φ.1 : ℝ))) := by
  have hle := isingEnergy_tetris_le n Θ₁ Θ₂ M H.1.1 H.1.2.1 0
  rw [H.2] at hle
  unfold periodicHmsosFiberBoltzmannWeight quotientFiberBoltzmannWeight
  rw [periodicFiber_excess_eq_isingEnergy, Nat.cast_sub hle]

/-- The original HMSOS partition series of eq. (3.5) [`eq:periodic-fiber-pressure`], on the
finite tilted outer fiber, with its physical Ising energy. -/
def periodicHmsosPhysicalPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) : ENNReal :=
  ∑' H : HmsosOuterFiber n Θ₁ Θ₂ M φ.1,
    ENNReal.ofReal (Real.exp (-β * ((TiltedIsing.isingEnergy n H.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n φ.1 : ℝ))))

/-- The physical and quotient-excess series agree term by term,
eq. (3.5) [`eq:periodic-fiber-pressure`]. -/
theorem periodicHmsosPhysicalPartition_eq (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    periodicHmsosPhysicalPartition β n Θ₁ Θ₂ M φ =
      periodicHmsosFiberPartition β n Θ₁ Θ₂ M φ := by
  unfold periodicHmsosPhysicalPartition periodicHmsosFiberPartition
  apply tsum_congr
  intro H
  rw [periodicHmsosFiberBoltzmannWeight_eq_physical]

/-- The actual HMSOS pressure estimate, with absolute constants before
all geometric data, eq. (3.5) [`eq:periodic-fiber-pressure`]. -/
theorem periodicHmsosPhysicalPartition_pressureBound :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) (β : ℝ), β₀ ≤ β →
      1 ≤ periodicHmsosPhysicalPartition β n Θ₁ Θ₂ M φ ∧
        periodicHmsosPhysicalPartition β n Θ₁ Θ₂ M φ ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
            (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) := by
  simpa only [periodicHmsosPhysicalPartition_eq] using periodicHmsosFiberPartition_pressureBound

end
end TiltedIsing.Impl.Sos

/-!
## Actual HMSOS pressure clause of `prop:periodic-fiber`

```lean
theorem periodicHmsosPhysicalPartition_pressureBound:
 ∃ C β₀ : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) (β : ℝ), β₀ ≤ β →
 1 ≤ periodicHmsosPhysicalPartition β n Θ₁ Θ₂ M φ ∧
 periodicHmsosPhysicalPartition β n Θ₁ Θ₂ M φ ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
 (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ)))
```

* Absolute constants and threshold: `∃ C β₀` precedes all period/reference data; `0 < C`.
* All positive periods, slab sizes and monotone references: `∀ (n Θ₁ Θ₂ : ℕ+) (M: ℕ) (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)`.
* Large inverse temperature: `β₀ ≤ β`.
* The actual HMSOS series: `periodicHmsosPhysicalPartition` sums over `HmsosOuterFiber`, with the frozen `isingEnergy` difference in each exponential.
* Lower bound: `1 ≤ periodicHmsosPhysicalPartition …`.
* Upper bound and source area: the final inequality, with `periodicFiberPressureArea n Θ₁ Θ₂ = n(n+Θ₁+Θ₂)`.
* Constants are the same ones as the unrestricted pressure bound; the proof uses an injection, not a new estimate.
* This is the pressure clause only; the constrained gas identity and aggregate node are separate obligations.

-/
